"""GPU에서 배치 수만 개를 함께 고쳐 가며 짧은 코드를 찾는다
사용: python3 gpu_search.py [--hours 11.5] [--out result.txt] [--seeds 출발점.txt] [--lanes 65536] [--fake]
GPU는 배치를 고치고, 남는 CPU 코어는 흐름도에서 새 배치를 만들어 GPU에 댄다. 출발점과 보관함은 hop.h가 맡는다. --fake는 GPU 없이 시험할 때만 쓴다
"""
import argparse, ctypes, lzma, os, random, re, shutil, struct, subprocess, sys, threading, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
CH = HERE.parent / "pack" / "charts"; SEEDS, POOL = CH / "start_many.txt.xz", CH / "start_charts.pool.xz"
# 목표 두 가지: 바이트를 그대로 비용으로 삼기, 글자를 더 무겁게 치기. WL WH WE ET Tlo Thi
GOALS = [(3.0, 1.0, 1.5, 20, 0.3, 2.0), (4.2, 0.5, 2.5, 20, 0.4, 2.4)]
CHAIN, L_AT, FOUND, INNER = 204, 184, 20000, 40
stat = {}


class Hop:
    """보관함. C++ 라이브러리를 부른다"""
    def __init__(self, seeds, out, seed):
        L = self.L = ctypes.CDLL(str(HERE / "libhop.so")); L.hop_new.restype = ctypes.c_void_p
        L.hop_new.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_double, ctypes.c_uint]
        s = (ctypes.c_int * 4)(); L.hop_sizes(s); self.sizes = list(s); self.h = ctypes.c_void_p(L.hop_new(str(seeds).encode(), str(out).encode(), 74, 8, 8, 4.0, seed)); L.hop_feed.restype = ctypes.c_longlong; L.hop_feed.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_longlong]
    def tests(self): n = self.L.hop_tests(self.h, None); b = ctypes.create_string_buffer(n); self.L.hop_tests(self.h, b); return b.raw
    def open(self, a, n, g): return self.L.hop_open(self.h, a.ctypes.data_as(ctypes.c_void_p), n, ctypes.c_float(g[0]), ctypes.c_float(g[1]), ctypes.c_float(g[2]), int(g[3]))
    def round(self, a, n, i, f, k): self.L.hop_round(self.h, a.ctypes.data_as(ctypes.c_void_p), n, i, f.ctypes.data_as(ctypes.c_void_p), k)
    def verify(self, a, n): return self.L.hop_verify(self.h, a.ctypes.data_as(ctypes.c_void_p), n)
    def feed(self, file, at): return self.L.hop_feed(self.h, str(file).encode(), at)
    def dump(self, file): self.L.hop_dump(self.h, str(file).encode())
    def line(self): b = ctypes.create_string_buffer(20000); self.L.hop_line(self.h, b, 20000); return b.value.decode("utf-8", "replace")


class Cupy:
    def __init__(self, dev):
        import cupy as cp
        self.cp, self.dev = cp, dev; cp.cuda.Device(dev).use()
        code = re.sub(r"[^\x00-\x7f]", " ", (HERE / "repair_core.h").read_text(encoding="utf-8"))
        self.mod = cp.RawModule(code=code, options=("-DGPU=1", "-std=c++17"))
        self.name = cp.cuda.runtime.getDeviceProperties(dev)["name"].decode(); self.fn = {}
    def put(self, a): return self.cp.asarray(np.frombuffer(a, np.uint8).copy() if isinstance(a, bytes) else a)
    def zeros(self, n): return self.cp.zeros(n, self.cp.uint8)
    def get(self, a): return self.cp.asnumpy(a)
    def fill0(self, a): a.fill(0)
    def call(self, name, n, *args):
        f = self.fn.get(name) or self.fn.setdefault(name, self.mod.get_function(name))
        f(((n + 127) // 128, 1, 1), (128, 1, 1), tuple(np.int32(x) if isinstance(x, int) else x for x in args))


class Fake:
    """GPU 대신 CPU 반복문"""
    def __init__(self, dev):
        self.name = "CPU 흉내"; self.lib = ctypes.CDLL(str(HERE / "libcpu.so"))
    def put(self, a): return np.frombuffer(a, np.uint8).copy() if isinstance(a, bytes) else a.copy()
    def zeros(self, n): return np.zeros(n, np.uint8)
    def get(self, a): return a.copy()
    def fill0(self, a): a[:] = 0
    def call(self, name, n, *args): getattr(self.lib, name)(*[ctypes.c_int(x) if isinstance(x, int) else x.ctypes.data_as(ctypes.c_void_p) for x in args])


def run_gpu(dev, a, hop, end):
    who = f"gpu{dev}"
    try:
        g = (Fake if a.fake else Cupy)(dev); z = g.zeros(16); g.call("k_sizes", 1, z); s = list(struct.unpack("4i", g.get(z).tobytes()))
        assert s == hop.sizes and s[0] == CHAIN, f"크기가 다르다 {s} {hop.sizes}"
        n, goal = a.lanes // 128 * 128, GOALS[(dev + a.seed) % 2]; host = np.zeros(n * CHAIN, np.uint8); me = hop.open(host, n, goal)
        T, W, F, cnt, st = g.put(hop.tests()), g.zeros(n * s[1]), g.zeros(FOUND * CHAIN), g.zeros(4), g.zeros(8); C = g.put(host); t0 = last = time.time(); acc = r = 0
        while time.time() < end:
            WL, WH, WE, ET, lo, hi = goal; P = g.put(struct.pack("6f7i", WL, WH, WE, lo, hi, 0.0, ET, 21, 67, FOUND, r, 6, 12)); g.fill0(cnt); g.fill0(st)
            g.call("k_mutate", n, C, W, T, P, n); g.call("k_alt", n, W, T, n)
            for _ in range(INNER): g.call("k_fill", n, C, W, P, n); g.call("k_accept", n, C, W, T, P, n, F, cnt, st)
            g.call("k_swap", (n + 1) // 2, C, P, n, r % 2); r += 1
            host = np.ascontiguousarray(g.get(C)); k = min(FOUND, struct.unpack("i", g.get(cnt).tobytes())[0]); f = np.ascontiguousarray(g.get(F[:max(1, k) * CHAIN])); acc += struct.unpack("2i", g.get(st).tobytes())[1]
            if r == 1: print(f"{who} {g.name}: 첫 바퀴 {time.time() - t0:.1f}초, 백준 판 검산 {hop.verify(host, min(n, 1000))}/{min(n, 1000)}", flush=True)
            hop.round(host, n, me, f, k); C = g.put(host); last = time.time()
            stat[who + "_rate"] = acc / (last - t0); L, c = np.unique(host.view(np.int8).reshape(n, CHAIN)[:, L_AT], return_counts=True)
            stat[who] = f"{g.name} 목표 {WL}/{WH}, {r}바퀴, 바퀴마다 {(last - t0) / r:.1f}초, 초당 {acc / (last - t0):,.0f}개 받아들임, 글자 수 " + " ".join(f"{x}:{y}" for x, y in zip(L, c))
    except Exception as e:
        import traceback; print(who, "멈췄다:", e, flush=True); traceback.print_exc()


def run_cpu(k, a, hop, seeds, end):
    """CPU 코어 하나. GPU가 있으면 새 배치를 만들어 대고, 없으면 절반은 직접 고친다"""
    who, o, log, sec = f"cpu{k}", HERE / f"o_cpu{k}.txt", HERE / f"l_cpu{k}.txt", str(max(1, int(end - time.time()))); o.unlink(missing_ok=True); make = a.gpus > 0 or k % 2 == 1; at = n = 0
    if make: cmd = [HERE / "fresh", HERE / "charts.pool", sec, a.seed * 31 + k, o, 5, 60, 400, 23, 26]
    else: G = GOALS[k // 2 % 2]; cmd = [HERE / "host", "cpu", seeds, 512, sec, a.seed * 31 + k, *G, o] + ([HERE / "o_cpu1.txt"] if a.cpus != 1 else [])
    p = subprocess.Popen([str(x) for x in cmd], stdout=log.open("w"))
    while p.poll() is None:
        time.sleep(20)
        if o.exists(): at = hop.feed(o, at); n = o.read_text(encoding="utf-8", errors="replace").count("\n\n")
        stat[who] = f"CPU 코어 하나, " + (f"새 배치 {n:,}개 만듦" if make else (log.read_text(encoding="utf-8", errors="replace").strip().split("\n") or [""])[-1][:200])


def report(a, hop, t0):
    out = Path(a.out); arch = out.with_name("archive.txt"); hop.dump(arch); P = [p for p in arch.read_text(encoding="utf-8").split("\n\n") if p.strip("\n")]
    sq = lambda p: (lambda r: "\n".join([r[0]] + [x if x.strip() else "" for x in r[1:-1]] + [r[-1]]))(p.strip("\n").split("\n")); L = lambda p: len(re.findall("[가-힣]", p)); P = [sq(p) for p in P]
    few = sorted(P, key=lambda p: (L(p), len(p.encode())))[:100]; pick = list(dict.fromkeys(P[:300] + few)); best = min((len(p.encode()) for p in P), default=0)
    gpu = sum(v for k, v in list(stat.items()) if k.startswith("gpu") and k.endswith("_rate"))
    head = f"{(time.time() - t0) / 3600:.2f}시간, 가장 짧은 것 {best}바이트, 글자가 가장 적은 것 {min(map(L, P), default=0)}자. {hop.line()}" + (f" | GPU 합쳐서 초당 {gpu:,.0f}개 받아들임" if gpu else "")
    out.write_text(head + "\n====\n" + "\n====\n".join(pick) + "\n", encoding="utf-8"); return head


def main():
    p = argparse.ArgumentParser(); p.add_argument("--hours", type=float, default=11.5); p.add_argument("--out", default="result.txt"); p.add_argument("--seeds", default=""); p.add_argument("--lanes", type=int, default=65536)
    p.add_argument("--seed", type=int, default=int(time.time()) % 100000); p.add_argument("--fake", action="store_true"); p.add_argument("--cpus", type=int, default=-1); a = p.parse_args(); t0 = time.time(); end = t0 + a.hours * 3600
    cc = ["g++", "-w", "-O3", "-march=native", "-std=c++20"]; subprocess.run(cc + ["-o", HERE / "host", HERE / "host.cpp"], check=True); subprocess.run(cc + ["-o", HERE / "fresh", HERE / "fresh.cpp"], check=True); subprocess.run(cc + ["-shared", "-fPIC", "-o", HERE / "libhop.so", HERE / "hop_lib.cpp"], check=True); gpus = 0
    if a.fake: subprocess.run(cc + ["-shared", "-fPIC", "-o", HERE / "libcpu.so", HERE / "cpu_lib.cpp"], check=True); gpus = 1
    else:
        try:
            import cupy; gpus = cupy.cuda.runtime.getDeviceCount()
        except Exception as e:
            print("cupy를 쓸 수 없다:", e, flush=True)
            if shutil.which("nvidia-smi"):
                subprocess.run([sys.executable, "-m", "pip", "install", "-q", "cupy-cuda12x"]); import cupy; gpus = cupy.cuda.runtime.getDeviceCount()
    (HERE / "charts.pool").write_text(lzma.open(POOL, "rt", encoding="utf-8").read(), encoding="utf-8"); seeds = HERE / "seeds.txt"; raw = lzma.open(SEEDS, "rt", encoding="utf-8").read(); extra = Path(a.seeds).read_text(encoding="utf-8").replace("\n====\n", "\n\n") if a.seeds else ""; seeds.write_text(extra + "\n\n" + raw, encoding="utf-8")
    hop = Hop(seeds, HERE / "hits.txt", a.seed); a.gpus = gpus; cpus = a.cpus = a.cpus if a.cpus >= 0 else max(1, (os.cpu_count() or 2) - gpus + (gpus > 1)); print(f"GPU {gpus}개, CPU {cpus}개, 시드 {a.seed}. {hop.line()}", flush=True)
    Th = [threading.Thread(target=run_gpu, args=(d, a, hop, end), daemon=True) for d in range(gpus)] + [threading.Thread(target=run_cpu, args=(k, a, hop, seeds, end), daemon=True) for k in range(cpus)]
    for t in Th: t.start()
    n = 0; shown = 0
    while any(t.is_alive() for t in Th):
        time.sleep(20); n += 1
        if n in (3, 9) or n % 30 == 0: print(report(a, hop, t0), "\n  " + "\n  ".join(v for k, v in sorted(stat.items()) if not k.endswith("_rate")), flush=True)
    print(report(a, hop, t0), flush=True)


if __name__ == "__main__": main()
