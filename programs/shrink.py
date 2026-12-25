"""흐름도 줄이기: 답이 맞는 흐름도를 조금씩 바꾸면서 노드가 적은 쪽으로 떠돈다 (본문 6.1)
사용: python3 shrink.py naive.chart 초 [씨앗]        코드.aheui도 넣을 수 있다
C++ 판과 하는 일은 같지만 200배쯤 느리다. 끝까지 줄이려면 C++ 판을 쓴다
"""
import random, sys, time
from aheui import NEED, Machine, decode
from flowchart import can_fail, cases, extract, merge, renumber, trim

OPS = "방 발 망 맣 빠 파 다 타 자 차 사 산 샇 싸 싼 쌓".split()


def passes(chart, data, answer, used, rng):
    """시험 하나를 통과하는가. 비어 있는 갈래(-1)를 만나면 갈 곳을 그 자리에서 아무렇게나 정한다"""
    m, i, n = Machine(data), 0, data.count("\n")
    for _ in range(24 * n * n + 60 * n + 60):
        op = chart[i][0]
        if op == "하":
            q = m.store[m.sel]
            return "".join(m.out) == answer and not (q and q[-1] & 255)
        if op == "방" and m.pos >= len(data): return False
        first, _, tail = decode(op)
        if op == "맣" and len(m.store[m.sel]) and m.store[m.sel][-1] != 10: return False
        ok = m.do(first, tail)
        if op in "망맣" and ok and not answer.startswith("".join(m.out)): return False    # 틀린 출력은 바로 버린다
        side = 1 if ok else 2
        used.add((i, side))
        if chart[i][side] < 0: chart[i][side] = rng.randrange(len(chart))
        i = chart[i][side]
    return False


def mutate(chart, rng):
    """갈래 돌리기, 명령 바꾸기, 노드 끼워 넣기, 노드 건너뛰기, 노드 복제하기 가운데 1~4번"""
    for _ in range(rng.randint(1, 4)):
        a, b = rng.choice(chart), rng.choice(chart)
        side, kind = rng.choice((1, 1, 2)), rng.randrange(6)
        if kind < 2: a[side] = rng.randrange(len(chart))
        elif kind == 2: a[0] = rng.choice(OPS) if a[0] != "하" else "하"
        elif kind == 3:
            chart.append([rng.choice(OPS), a[side], rng.choice((a[side], -1))]); a[side] = len(chart) - 1
        elif kind == 4: a[side] = b[rng.choice((1, 1, 2))]
        else: chart.append(list(b)); a[side] = len(chart) - 1


def load(file):
    if file.endswith(".aheui"): return extract(open(file, encoding="utf-8").read())
    rows = [line.split() for line in open(file, encoding="utf-8")]
    return [(op, *(-1 if x == "-" else int(x) for x in to)) for op, *to in rows]


def main(file, seconds, seed=1):
    rng, tests = random.Random(seed), cases(80)
    now = trim(load(file), cases())
    best, champion, smallest, tried, moved, start = len(now), now, {tuple(now)}, 0, 0, time.time()
    print(f"시작 {best}노드")
    while time.time() - start < seconds:
        tried += 1
        chart, used, k = [list(node) for node in now], set(), 0
        mutate(chart, rng)
        while k < len(tests) and passes(chart, *tests[k], used, rng): k += 1
        if k < len(tests):
            if k and not rng.randrange(8): tests[k], tests[k - 1] = tests[k - 1], tests[k]       # 잘 걸러 내는 시험을 앞으로
            continue
        after = merge(renumber([(op, yes if (i, 1) in used else -1, no if (i, 2) in used else -1)
                                for i, (op, yes, no) in enumerate(chart)]))
        if len(after) > len(now) and (len(after) > best + 2 or rng.randrange(20)): continue      # 늘어나는 쪽은 가끔만
        now = after; moved += 1
        if len(now) < best:
            best, champion, smallest = len(now), now, set()
            print(f"{time.time() - start:6.1f}초  {best}노드  (시도 {tried}번)", flush=True)
        if len(now) == best: smallest.add(tuple(now))
    print(f"시도 {tried}번, 옮겨 간 횟수 {moved}번, 가장 작은 {best}노드 흐름도 {len(smallest)}가지")
    for i, (op, yes, no) in enumerate(champion): print(f"{i:2} {op}  성공 {yes:2}  실패 {no:2}".replace("-1", " ·"))


if __name__ == "__main__":
    main(sys.argv[1], float(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1)
