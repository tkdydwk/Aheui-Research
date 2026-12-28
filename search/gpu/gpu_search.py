"""GPU에서 배치 수만 개를 함께 고쳐 가며 짧은 코드를 찾는다
사용: python3 gpu_search.py [--hours 11.5] [--out result.txt] [--lanes 65536] [--seed 1] [--fake]
GPU마다 하나씩, 남는 CPU 코어마다 하나씩 돌린다. 백준 판(-O2) 확인은 CPU가 한다. --fake는 GPU 없이 시험할 때만 쓴다
"""
import argparse, ctypes, os, random, re, shutil, struct, subprocess, sys, threading, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
CHARTS = HERE.parent / "pack" / "charts"
# 출발점과, 거기서 나온 21자를 적어 둘 바이트 상한. 마지막 것은 이미 70바이트까지 아는 식구라 더 짧은 것만 적는다
SEEDS = [("start_zoo.txt", 99), ("start_low.txt", 99), ("start_21_boj.txt", 69)]
CHAIN, L_AT, FOUND = 200, 184, 20000
lock, found, stat = threading.Lock(), {}, {}


def letters(p): return len(re.findall("[가-힣]", p))


def squeeze(p):
    """빈칸만 있는 안쪽 줄을 빈 줄로 바꾼다"""
    r = p.split("\n")
    return "\n".join([r[0]] + [x if x.strip() else "" for x in r[1:-1]] + [r[-1]])


def programs(text): return [p.strip("\n") for p in text.split("\n\n") if p.strip()]


def host(*a): return subprocess.run([str(HERE / "host"), *map(str, a)], capture_output=True, text=True)


def keep(items, who):
    new = 0
    with lock:
        for p in items:
            q = squeeze(p)
            if q not in found: found[q] = (letters(q), len(q.encode()), who); new += 1
    return new


def shortest(L=21):
    with lock: return min((b for l, b, _ in found.values() if l <= L), default=999)


class Cupy:
    def __init__(self, dev):
        import cupy as cp
        self.cp, self.dev = cp, dev; cp.cuda.Device(dev).use()
        code = re.sub(r"[^\x00-\x7f]", " ", (HERE / "repair_core.h").read_text(encoding="utf-8"))
        self.mod = cp.RawModule(code=code, options=("-DGPU=1", "-std=c++17"))
        self.name = cp.cuda.runtime.getDeviceProperties(dev)["name"].decode(); self.fn = {}
    def put(self, b): return self.cp.asarray(np.frombuffer(b, np.uint8).copy())
    def zeros(self, n): return self.cp.zeros(n, self.cp.uint8)
    def get(self, a): return self.cp.asnumpy(a).tobytes()
    def fill0(self, a): a.fill(0)
    def call(self, name, n, *args):
        f = self.fn.get(name) or self.fn.setdefault(name, self.mod.get_function(name))
        f(((n + 127) // 128, 1, 1), (128, 1, 1), tuple(np.int32(x) if isinstance(x, int) else x for x in args))
    def wait(self): self.cp.cuda.get_current_stream().synchronize()


class Fake:
    """GPU 대신 CPU 반복문"""
    def __init__(self, dev):
        self.name = "CPU 흉내"; self.lib = ctypes.CDLL(str(HERE / "libcpu.so"))
    def put(self, b): return np.frombuffer(b, np.uint8).copy()
    def zeros(self, n): return np.zeros(n, np.uint8)
    def get(self, a): return a.tobytes()
    def fill0(self, a): a[:] = 0
    def call(self, name, n, *args): getattr(self.lib, name)(*[ctypes.c_int(x) if isinstance(x, int) else x.ctypes.data_as(ctypes.c_void_p) for x in args])
    def wait(self): pass


def run_gpu(dev, a, end):
    who = f"gpu{dev}"
    try:
        g = (Fake if a.fake else Cupy)(dev); z = g.zeros(16); g.call("k_sizes", 1, z); sizes = struct.unpack("4i", g.get(z))
        assert (sizes[0], sizes[2], sizes[3]) == (CHAIN, 52, 52), f"크기가 다르다 {sizes}"
        T, rng, n, turn = g.put((HERE / "tests.bin").read_bytes()), random.Random(a.seed * 77 + dev), a.lanes, 0
        while time.time() < end - 30:
            turn += 1; short = turn % 4 == 0 and shortest() < 999; cap = 99   # 네 번에 한 번은 찾은 21자의 빈칸을 줄인다
            if short:
                with lock: best = sorted(found.items(), key=lambda x: (x[1][0], x[1][1]))[:400]
                src = HERE / f"seed_{who}.txt"; src.write_text("\n\n".join("\n".join(r or " " for r in p.split("\n")) for p, _ in best) + "\n", encoding="utf-8")
                WL, WH, WE, lo, hi, ET = 3.5, 1.0, 2.0, 0.35, 2.0, 21
            else: name, cap = SEEDS[(turn + dev) % len(SEEDS)]; src = CHARTS / name; WL, WH, WE, lo, hi, ET = 4.5, 0.3 if cap > 70 else 0.8, 3.0, 0.45, rng.choice([1.8, 2.2, 2.6]), rng.choice([19, 20, 21])
            r = host("init", src, HERE / f"c_{who}.bin", n, rng.randrange(1, 10**9), WL, WH, WE, ET)
            if r.returncode: print(who, "출발점을 읽지 못했다", r.stdout, r.stderr[-300:], flush=True); break
            C = g.put((HERE / f"c_{who}.bin").read_bytes()); W = g.zeros(n * sizes[1]); F = g.zeros(FOUND * CHAIN); cnt, st = g.zeros(4), g.zeros(8)
            t0 = last = time.time(); stop = min(end, t0 + a.minutes * 60); rounds = acc = hits = 0; checked = False
            while time.time() < stop:
                P = g.put(struct.pack("6f7i", WL, WH, WE, lo, hi, 0.0, ET, 21, min(cap, max(66, shortest() + (3 if short else 6))), FOUND, rounds, 6, 12))
                g.call("k_mutate", n, C, W, T, P, n); g.call("k_alt", n, W, T, n)
                for k in range(a.inner):
                    g.call("k_fill", n, C, W, P, n); g.call("k_accept", n, C, W, T, P, n, F, cnt, st)
                g.call("k_swap", (n + 1) // 2, C, P, n, rounds % 2); g.wait(); rounds += 1
                if time.time() - last > 15 or time.time() >= stop:
                    dt = time.time() - last; last = time.time(); s = struct.unpack("2i", g.get(st)); k = min(FOUND, struct.unpack("i", g.get(cnt))[0]); acc += s[1]; new = 0
                    if k:
                        f = HERE / f"f_{who}.bin"; f.write_bytes(g.get(F)[:k * CHAIN]); new = keep(programs(host("text", f, 3, 21).stdout), who); hits += new
                    g.fill0(cnt); g.fill0(st); L = np.frombuffer(g.get(C), np.int8).reshape(n, CHAIN)[:, L_AT]
                    stat[who] = f"{g.name} {src.name} 초당 {s[1] / dt:,.0f}개 받아들임, 찾음 {hits}, 글자 수 " + " ".join(f"{v}:{c}" for v, c in zip(*np.unique(L, return_counts=True)))
                    stat[who + "_rate"] = s[1] / dt
                    if not checked:  # GPU가 만든 배치가 정말 옳은지 CPU로 한 번 다시 본다
                        checked = True; f = HERE / f"v_{who}.bin"; f.write_bytes(g.get(C)[:300 * CHAIN]); print(f"{who} {g.name}: 초당 {s[1] / dt:,.0f}개, 검산 {host('text', f, 0, 99).stderr.strip()}", flush=True)
    except Exception as e:
        import traceback; print(who, "멈췄다:", e, flush=True); traceback.print_exc()


def run_cpu(k, a, end):
    """같은 탐색을 CPU 코어 하나로"""
    rng, turn, who = random.Random(a.seed * 991 + k), 0, f"cpu{k}"
    while time.time() < end - 60:
        turn += 1; name, cap = SEEDS[(turn + k) % len(SEEDS)]; src = CHARTS / name; o = HERE / f"o_{who}.txt"; o.unlink(missing_ok=True); sec = int(min(a.minutes * 60, end - time.time() - 20))
        p = subprocess.run([str(HERE / "host"), "cpu", str(src), "512", str(sec), str(rng.randrange(1, 10**9)), "4.5", ".3" if cap > 70 else ".8", "3", ".5", "2.4", str(rng.choice([19, 20, 21])), "21", str(min(cap, max(66, shortest() + 6))), "6", "12", "40", str(o)], capture_output=True, text=True)
        m = re.search(r"accepted (\d+)", p.stdout)
        if m: stat[who + "_rate"] = int(m[1]) / max(1, sec); stat[who] = f"CPU {src.name} 초당 {stat[who + '_rate']:,.0f}개"
        if o.exists(): keep(programs(o.read_text(encoding="utf-8")), who)


def report(out, t0):
    with lock: items = sorted(found.items(), key=lambda x: (x[1][1], x[1][0], x[0]))
    few = sorted(items, key=lambda x: (x[1][0], x[1][1]))
    best = ", ".join(f"{L}자 최소 {min(v[1] for _, v in items if v[0] == L)}바이트" for L in sorted({v[0] for _, v in items}))
    gpu = sum(v for k, v in stat.items() if k.startswith("gpu") and k.endswith("_rate")); cpu = [v for k, v in stat.items() if k.startswith("cpu") and k.endswith("_rate")]
    head = f"{(time.time() - t0) / 3600:.2f}시간, 21자 이하 {len(items)}개. {best}" + (f" | GPU는 CPU 코어 {gpu / (sum(cpu) / len(cpu)):.0f}개 몫" if gpu and cpu else "")
    pick = dict(few[:300]); pick.update(items[:300]); out.write_text(head + "\n====\n" + "\n====\n".join(pick) + "\n", encoding="utf-8"); return head


def main():
    p = argparse.ArgumentParser(); p.add_argument("--hours", type=float, default=11.5); p.add_argument("--out", default="result.txt"); p.add_argument("--lanes", type=int, default=65536); p.add_argument("--inner", type=int, default=40)
    p.add_argument("--minutes", type=float, default=20); p.add_argument("--seed", type=int, default=int(time.time()) % 100000); p.add_argument("--fake", action="store_true"); p.add_argument("--cpus", type=int, default=-1); a = p.parse_args(); t0 = time.time(); end = t0 + a.hours * 3600
    subprocess.run(["g++", "-w", "-O3", "-march=native", "-std=c++20", "-o", HERE / "host", HERE / "host.cpp"], check=True); host("tests", HERE / "tests.bin"); gpus = 0
    if a.fake: subprocess.run(["g++", "-w", "-O3", "-march=native", "-std=c++20", "-shared", "-fPIC", "-o", HERE / "libcpu.so", HERE / "cpu_lib.cpp"], check=True); gpus = 1
    else:
        try:
            import cupy; gpus = cupy.cuda.runtime.getDeviceCount()
        except Exception as e:
            print("cupy를 쓸 수 없다:", e, flush=True)
            if shutil.which("nvidia-smi"):
                subprocess.run([sys.executable, "-m", "pip", "install", "-q", "cupy-cuda12x"]); import cupy; gpus = cupy.cuda.runtime.getDeviceCount()
    cpus = a.cpus if a.cpus >= 0 else max(1, (os.cpu_count() or 2) - gpus); print(f"GPU {gpus}개, CPU 탐색 {cpus}개, 시드 {a.seed}", flush=True)
    Th = [threading.Thread(target=run_gpu, args=(d, a, end), daemon=True) for d in range(gpus)] + [threading.Thread(target=run_cpu, args=(k, a, end), daemon=True) for k in range(cpus)]
    for t in Th: t.start()
    n = 0
    while any(t.is_alive() for t in Th):
        time.sleep(20); n += 1; h = report(Path(a.out), t0)
        if n in (3, 6) or n % 30 == 0: print(h, "\n  " + "\n  ".join(v for k, v in sorted(stat.items()) if not k.endswith("_rate")), flush=True)
    print(report(Path(a.out), t0), flush=True)


if __name__ == "__main__": main()
