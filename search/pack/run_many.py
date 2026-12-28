"""코어마다 탐색을 하나씩 돌린다: 사다리로 배치를 모으고(ladder_share), 그 배치를 고쳐 간다(repair)
사용: python3 run_many.py [--hours 11.5] [--jobs 코어수] [--out result.txt] [--minutes 15] [--seed 1]
결과는 1분마다 고쳐 쓴다. 백준 판(-O2)을 옮긴 기계로 시험을 통과한 코드만 적는다. 코드 사이는 ====로 나눈다
"""
import argparse, os, random, re, subprocess, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHAPES = "4:2:4 4:3:4 4:4:4 4:5:4 5:1:3 5:2:3 5:3:3 5:4:3 5:5:3 4:1:4:1 4:2:4:1".split()
POOLS = ["stack.pool"] * 3 + ["bubble.pool"]
lock, found, note, seeds = threading.Lock(), {}, {}, {p: set() for p in POOLS}


def letters(p): return len(re.findall("[가-힣]", p))


def squeeze(p):
    """빈칸만 있는 안쪽 줄을 빈 줄로 바꾼다"""
    r = p.split("\n")
    return "\n".join([r[0]] + [x if x.strip() else "" for x in r[1:-1]] + [r[-1]])


def read(path):
    if not path.exists(): return []
    return [p.strip("\n") for p in path.read_text(encoding="utf-8", errors="ignore").split("\n\n") if p.strip()]


def load_seeds():
    """미리 찾아 둔 22자 배치"""
    for pool in seeds: seeds[pool].update(read(HERE / "charts" / f"start_{pool[:-5]}.txt"))


def save(path, programs): path.write_text("\n\n".join(programs) + "\n", encoding="utf-8")


def run(cmd, env, log):
    with open(log, "w") as f: subprocess.run([str(c) for c in cmd], env={**os.environ, **env}, stdout=f, stderr=subprocess.STDOUT)


def keep(programs):
    with lock:
        for p in programs:
            if letters(p) <= 22: q = squeeze(p); found[q] = (letters(q), len(q.encode()))


def worker(k, work, end, unit, seed):
    rng, turn = random.Random(seed * 1000 + k), 0
    while time.time() < end - 60:
        turn += 1; s = rng.randrange(1, 10**6); d = work / f"{k}_{turn}"; d.mkdir(parents=True, exist_ok=True)
        left = lambda t: max(20, int(min(t, end - time.time())))
        pool = rng.choice(POOLS); note[k] = f"{turn}바퀴 사다리 {pool}"
        run([HERE / "ladder_share", HERE / "charts" / pool, 22, 3, left(unit), s, 0.4, d / "a.txt", 25, 300, 150, *SHAPES], {"MAXB": "88", "CAL": "3", "EMAX": rng.choice(["20", "21", "21", "22"])}, d / "a.log")
        mine = [p for p in read(d / "a.txt") if letters(p) <= 23]; keep(mine)
        with lock:  # 22자 배치는 모든 코어가 함께 쓴다
            seeds[pool].update(p for p in mine if letters(p) <= 22); start = sorted(seeds[pool])
        if len(start) > 160: start = rng.sample(start, 160)
        if len(start) < 20: start += rng.sample(mine, min(len(mine), 60))
        if not start: continue
        save(d / "s.txt", start); note[k] = f"{turn}바퀴 고치기 {pool} ({len(start)}개에서)"
        env = {"DMAX": "0", "KR": "9", "OB": "99", "WE": rng.choice(["3", "4"]), "ET": rng.choice(["20", "21"]), "WH": rng.choice(["0.3", "0.6"]), "THI": rng.choice(["1.6", "2"])}
        run([HERE / "repair", d / "s.txt", 3, left(unit * 2), s + 1, d / "b.txt", 90, 4.5, 0.4, 21], {**env, "DUMP": str(d / "b.pop")}, d / "b.log")
        with lock: seeds[pool].update(p for p in read(d / "b.pop") if letters(p) <= 22)
        got = [p for p in read(d / "b.txt") if letters(p) <= 21]; keep(got)
        if not got: continue
        got.sort(key=lambda p: (letters(p), len(squeeze(p).encode()))); save(d / "t.txt", got[:120]); note[k] = f"{turn}바퀴 빈칸 줄이기"
        run([HERE / "repair", d / "t.txt", 3, left(unit), s + 2, d / "c.txt", 90, 3.5, 0.35, 21], {**env, "WH": "1", "ET": "21"}, d / "c.log")
        keep(p for p in read(d / "c.txt") if letters(p) <= 21)


def report(out, t0):
    with lock: items = sorted(found.items(), key=lambda x: (x[1][1], x[1][0], x[0]))
    few = sorted(items, key=lambda x: (x[1][0], x[1][1], x[0]))
    best = lambda L: min((b for _, (l, b) in items if l == L), default=None)
    head = f"{(time.time() - t0) / 3600:.2f}시간, 코드 {len(items)}개, " + ", ".join(f"{L}자 최소 {best(L)}바이트" for L in (19, 20, 21, 22) if best(L))
    chosen = dict(few[:300]); chosen.update(items[:300])
    out.write_text(head + "\n====\n" + "\n====\n".join(chosen) + "\n", encoding="utf-8")
    return head


def main():
    a = argparse.ArgumentParser(); a.add_argument("--hours", type=float, default=11.5); a.add_argument("--jobs", type=int, default=os.cpu_count())
    a.add_argument("--out", default="result.txt"); a.add_argument("--minutes", type=float, default=15); a.add_argument("--seed", type=int, default=int(time.time()) % 100000)
    o = a.parse_args(); t0 = time.time(); end = t0 + o.hours * 3600; work = Path("work_many"); load_seeds()
    for f in ("ladder_share", "repair"):
        subprocess.run(["g++", "-O3", "-march=native", "-std=c++20", "-o", HERE / f, HERE / f"{f}.cpp"], check=True)
    print(f"코어 {o.jobs}개, {o.hours}시간, 시드 {o.seed}", flush=True)
    T = [threading.Thread(target=worker, args=(k, work, end, o.minutes * 60, o.seed), daemon=True) for k in range(o.jobs)]
    for t in T: t.start()
    n = 0
    while any(t.is_alive() for t in T):
        time.sleep(30); n += 1
        if n % 2 == 0: h = report(Path(o.out), t0)
        if n % 20 == 0: print(h, "|", "; ".join(note.values()), flush=True)
    print(report(Path(o.out), t0), flush=True)


if __name__ == "__main__": main()
