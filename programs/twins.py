"""쌍둥이 실행 실험: 명령 하나를 빼면 서로 다른 입력을 구별하지 못한다는 것을 무작위 흐름도에서 본다 (본문 2.2)
사용: python3 twins.py [흐름도 수] [씨앗]
이 실험은 증명이 아니다. 증명은 AheuiSort.lean의 need_br, need_dup에 있다
"""
import random, sys
from aheui import Machine, decode

OPS = "방 방 발 망 망 맣 빠 파 다 타 자 차 사 산 싸 싼 하".split()     # 읽기와 쓰기를 더 자주 뽑는다


def run(chart, data, limit=300):
    """(지나간 노드들, 출력 조각들, 끝났는가)"""
    m, i, path = Machine(data), 0, []
    for _ in range(limit):
        op, yes, no = chart[i]; path.append(i)
        if op == "하": return path, m.out, True
        first, _, tail = decode(op)
        if op == "맣" and m.store[m.sel] and not 0 <= m.store[m.sel][-1] < 128: return path, m.out, False
        try: i = yes if m.do(first, tail) else no
        except ValueError: return path, m.out, False              # 수가 없는 곳에서 방을 했다
    return path, m.out, False


def random_chart(rng, ban):
    ops, n = [op for op in OPS if op not in (ban, "하")], rng.randint(6, 16)
    chart = []
    for i in range(n - 1):                                        # 앞으로 가는 갈래를 많이 두어야 잘 끝난다
        chart.append((rng.choice(ops), i + 1 if rng.randrange(9) else rng.randrange(n), rng.randrange(n)))
    return chart + [("하", -1, -1)]


def one_piece(outs):
    """세 출력이 조각 하나만 다르거나, 둘이 같은가. 다른 조각은 모두 줄바꿈이 없거나 모두 한 글자다"""
    if len({"".join(o) for o in outs}) < 3: return True
    if len({len(o) for o in outs}) > 1: return False
    odd = [pieces for pieces in zip(*outs) if len(set(pieces)) > 1]
    return len(odd) == 1 and (all("\n" not in p for p in odd[0]) or all(len(p) == 1 for p in odd[0]))


def experiment(count, seed, ban):
    rng, split, checked, broken = random.Random(seed), 0, 0, 0
    for _ in range(count):
        chart = random_chart(rng, ban)
        a, b = run(chart, "1\n5\n")[0], run(chart, "4\n1\n2\n3\n4\n")[0]
        split += any(x != y for x, y in zip(a, b))                # 두 입력이 다른 길로 갈라졌는가
        runs = [run(chart, f"2\n2\n{y}\n") for y in (1, 3, 4)]
        if all(done for *_, done in runs):
            checked += 1; broken += not one_piece([out for _, out, _ in runs])
    return split, checked, broken


if __name__ == "__main__":
    count, seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20000, int(sys.argv[2]) if len(sys.argv) > 2 else 1
    for ban in ("없음", "차", "빠"):
        split, checked, broken = experiment(count, seed, ban)
        print(f"뺀 명령 {ban}: [5]와 [1,2,3,4]가 갈라진 흐름도 {split}개, "
              f"[2,1] [2,3] [2,4]에서 모두 끝난 {checked}개 가운데 세 출력이 두 곳 이상 다른 것 {broken}개")
