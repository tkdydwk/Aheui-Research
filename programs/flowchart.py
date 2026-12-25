"""흐름도 도구: 아희 코드에서 흐름도를 뽑고, 흐름도를 격자 없이 바로 실행한다
사용: python3 flowchart.py 코드.aheui

흐름도는 노드의 목록이다. 노드 = (명령, 성공하면 갈 노드, 실패하면 갈 노드). 0번이 시작이고 -1은 쓰지 않는 갈래다.
명령은 가운뎃소리를 ㅏ로 바꾼 글자로 적는다: 뱅 -> 방, 쑨 -> 싼
"""
import random, sys
from aheui import CHO, DOWN, NEED, NOTHING, Machine, advance, decode, turn


def name(cell):
    op, _, tail = cell
    return chr(0xAC00 + 588 * CHO.index(op) + (tail if op in "ㅁㅂㅅㅆ" else 0))


def can_fail(op):
    return op != "하" and (decode(op)[0] in NEED or op == "차")


def renumber(chart):
    """0번에서 닿는 노드만 남기고, 닿는 차례로 번호를 다시 붙인다"""
    order, new = [0], {0: 0}
    for i in order:
        for j in chart[i][1:]:
            if j >= 0 and j not in new: new[j] = len(order); order.append(j)
    return [(chart[i][0], *(new[j] if j >= 0 else -1 for j in chart[i][1:])) for i in order]


def merge(chart):
    """하는 일이 똑같은 노드를 합친다: 명령이 같고 두 갈래도 같은 무리로 가면 한 무리다"""
    group = [op for op, _, _ in chart]
    while True:
        key = [(group[i], *(group[j] if j >= 0 else None for j in chart[i][1:])) for i in range(len(chart))]
        if len(set(key)) == len(set(group)): break
        group = key
    first = [group.index(g) for g in group]                       # 무리마다 맨 앞 노드가 대표가 된다
    return renumber([(op, *(first[j] if j >= 0 else -1 for j in to)) for op, *to in chart])


def extract(source):
    """아희 코드 -> 흐름도. 명령이 있는 칸에 어느 방향으로 들어왔는지가 한 상태다"""
    grid = [[decode(ch) for ch in line] for line in source.rstrip("\n").split("\n")]

    def cell(state):
        return grid[state[0]][state[1]] if state[1] < len(grid[state[0]]) else None

    def leave(state, ok):
        r, c, d, s = state
        if cell(state): d, s = turn(cell(state)[1], d, s)
        if not ok: d = (-d[0], -d[1])
        return (*advance(grid, r, c, d, s), d, s)

    def land(state):                                              # 명령이 있는 칸이 나올 때까지 지나간다
        for _ in range(100000):
            if cell(state) and cell(state)[0] not in NOTHING: return state
            state = leave(state, True)
        raise ValueError("명령이 없는 칸만 영원히 돈다")

    states, chart = [land((0, 0, DOWN, 1))], []
    for state in states:                                          # 도는 동안 목록이 늘어난다
        op, to = name(cell(state)), []
        for ok in (True, False):
            if op == "하" or not (ok or can_fail(op)): to.append(-1); continue
            nxt = land(leave(state, ok))
            if nxt not in states: states.append(nxt)
            to.append(states.index(nxt))
        chart.append((op, *to))
    return merge(chart)


def run_chart(chart, data, limit=10**6, used=None):
    """흐름도를 바로 실행한다. 정답 여부를 따질 수 있게 (출력, 종료 코드)를 돌려주고, 실패하면 None"""
    m, i = Machine(data), 0
    for _ in range(limit):
        op, yes, no = chart[i]
        if op == "하":
            q = m.store[m.sel]
            return "".join(m.out), q[-1] & 255 if q else 0
        first, _, tail = decode(op)
        if op == "방" and m.pos >= len(data): return None         # 읽을 수가 없으면 틀린 것으로 본다
        ok = m.do(first, tail)
        if used is not None: used.add((i, ok))
        i = yes if ok else no
        if i < 0: return None
    return None


def cases(count=60, seed=1):
    """시험 입력과 정답"""
    rng = random.Random(seed)
    lists = [[5], [0], [2, 1], [1, 2], [0, 1], [1, 0], [-1, 0, 1], [3, 1, 2], [2, 3, 1]]
    lists += [rng.sample(range(-9, 10), rng.randint(1, 9)) for _ in range(count)]
    return [("".join(f"{v}\n" for v in [len(x), *x]), "".join(f"{v}\n" for v in sorted(x))) for x in lists]


def solves(chart, tests, used=None):
    return all(run_chart(chart, data, 40 * len(data) ** 2 + 400, used) == (answer, 0) for data, answer in tests)


def trim(chart, tests):
    """시험에서 한 번도 쓰이지 않은 갈래를 -1로 바꾼다"""
    used = set()
    if not solves(chart, tests, used): raise ValueError("시험 입력을 정렬하지 못하는 흐름도다")
    return merge(renumber([(op, yes if (i, True) in used else -1, no if (i, False) in used else -1)
                           for i, (op, yes, no) in enumerate(chart)]))


if __name__ == "__main__":
    source = open(sys.argv[1], encoding="utf-8").read()
    chart = trim(extract(source), cases())
    arrows = sum(j >= 0 for _, *to in chart for j in to)
    print(f"글자 {sum(decode(ch) is not None for ch in source)}개, 노드 {len(chart)}개, 갈래 {arrows}개, "
          f"서로 다른 명령 {len({op for op, *_ in chart})}가지")
    for i, (op, yes, no) in enumerate(chart):
        print(f"{i:2} {op}  성공 {yes:2}  실패 {no:2}".replace("-1", " ·"))
