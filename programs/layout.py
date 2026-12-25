"""배치 찾기: 흐름도를 정해진 모양의 격자에 놓는 방법이 있는지 빠짐없이 살핀다
한 글자가 같은 명령의 여러 노드를 겸하기, 노드 복제, 길 안내용 글자(아), 쓰지 않는 글자(?)를 모두 허용한다
사용: python3 layout.py 코드.aheui 8,7,8        그 코드의 흐름도를 8글자, 7글자, 8글자짜리 세 줄에 놓는다
      python3 layout.py 코드.aheui all 1 22     한 줄 22글자, 곧 줄 수와 글자 수가 정해진 모든 모양을 살핀다
      python3 layout.py selftest 1 50           무작위 격자 50개에서 흐름도를 뽑아 같은 모양에서 다시 찾는지 시험한다
"""
import random, sys, time
from flowchart import cases, extract, trim

# 상태의 방향 e = 방향 * 2 + (걸음 - 1). 방향은 0 오른쪽, 1 아래, 2 왼쪽, 3 위이고 반대 방향은 e ^ 4다
VOWELS = [0, 2, 13, 17, 4, 6, 8, 12, 1, 18, 20, 19]        # ㅏ ㅑ ㅜ ㅠ ㅓ ㅕ ㅗ ㅛ ㅐ ㅡ ㅣ ㅢ
HLT, NOP, FREE = "하", "아", None


def leave(v, e):
    """e 방향으로 들어와 v번 가운뎃소리를 지나면 나가는 방향"""
    if v < 8: return v
    turned = {8: False, 9: bool(e & 2), 10: not e & 2, 11: True}[v]
    return e ^ 4 if turned else e


LEAVE = [[leave(v, e) for e in range(8)] for v in range(12)]


class State:
    """배치하다 만 격자. 글자 z마다 명령, 아직 가능한 가운뎃소리, 들어오는 방향마다 맡은 노드를 적는다"""
    __slots__ = "op vowels roles todo hosts placed left".split()

    def __init__(self, n):
        self.op = [FREE] * n                      # 글자의 명령
        self.vowels = [()] * n                    # 가능한 가운뎃소리 번호들
        self.roles = [[-1] * 8 for _ in range(n)] # roles[z][e] = e 방향으로 들어왔을 때 맡은 노드
        self.todo = [0] * n                       # 나가는 길을 아직 정하지 않은 방향의 비트
        self.hosts = [0] * n                      # 이 글자가 맡기로 한 노드들의 비트
        self.placed = 0                           # 자리를 얻은 노드들의 비트
        self.left = n                             # 아직 비어 있는 글자 수

    def copy(self):
        s = State.__new__(State)
        s.op, s.vowels, s.todo, s.hosts = self.op[:], self.vowels[:], self.todo[:], self.hosts[:]
        s.roles, s.placed, s.left = [r[:] for r in self.roles], self.placed, self.left
        return s


class Layout:
    def __init__(self, chart, rows):
        self.chart, self.rows, self.count, self.limit = chart, rows, 0, float("inf")   # 살핀 상태 수와 그 한도
        self.with_op = {}                                          # 명령 -> 그 명령을 쓰는 노드들의 비트
        for i, (op, _, _) in enumerate(chart): self.with_op[op] = self.with_op.get(op, 0) | 1 << i
        self.into = [[] for _ in chart]                            # 노드로 들어오는 (노드, 성공 여부)
        for i, (_, yes, no) in enumerate(chart):
            if yes >= 0: self.into[yes].append(i)
            if no >= 0: self.into[no].append(i)
        cells = [(r, c) for r, n in enumerate(rows) for c in range(n)]
        self.cells, number = cells, {cell: z for z, cell in enumerate(cells)}
        self.next = [[number.get(self.walk(r, c, e), -1) for e in range(8)] for r, c in cells]
        self.before = [[[y for y in range(len(cells)) if self.next[y][e] == z] for e in range(8)] for z in range(len(cells))]

    def walk(self, r, c, e):
        """글자가 있는 칸에 닿을 때까지 e 방향으로 간다"""
        rows, d, s = self.rows, e >> 1, (e & 1) + 1
        for _ in range(100):
            if d == 0: c = c + s if c + s <= max(rows) else 0
            elif d == 2: c = c - s if c >= s else max(0, rows[r] - 1)
            elif d == 1:
                r += s
                if r >= len(rows): r = next((i for i in range(len(rows)) if c < rows[i]), 0)
            else:
                r -= s
                if r < 0: r = next((i for i in reversed(range(len(rows))) if c < rows[i]), 0)
            if c < rows[r]: return r, c
        return None

    # ── 가지치기: 여기서 False면 이 길로는 절대 안 된다 ──
    def need(self, placed):
        """앞으로 꼭 더 있어야 하는 글자 수: 자리를 못 얻은 노드가 있는 명령의 가짓수"""
        return sum(bool(nodes & ~placed) for nodes in self.with_op.values())

    def need_open(self, s):
        """위와 같되, 명령만 정해지고 비어 있는 칸도 센다"""
        waiting, mixed = {}, 0
        for z, op in enumerate(s.op):
            if op is FREE and s.todo[z]:
                ops = {self.chart[p][0] for p in s.roles[z] if p >= 0}
                if len(ops) > 1: mixed += 1
                else: waiting[min(ops)] = waiting.get(min(ops), 0) + 1
        return mixed + sum(max(int(bool(nodes & ~s.placed)), waiting.get(op, 0)) for op, nodes in self.with_op.items())

    def accepts(self, s, z, e, p, spare):
        """글자 z가 e 방향에서 노드 p로 이어질 수 있는가. spare = 길 안내용 글자를 쓸 여유가 있는가"""
        if z < 0: return False
        if s.roles[z][e] >= 0: return s.roles[z][e] == p
        if s.op[z] is not FREE: return s.op[z] == NOP or s.op[z] == self.chart[p][0] and bool(s.hosts[z] >> p & 1)
        return spare or all(self.chart[q][0] == self.chart[p][0] for q in s.roles[z] if q >= 0)

    def exits(self, s, z, e, p, spare, passing=False):
        """글자 z에서 노드 p가 e 방향으로 나가도 되는가. 실패하는 갈래는 저절로 반대쪽 e ^ 4로 간다"""
        if passing: return self.accepts(s, self.next[z][e], e, p, spare)
        _, yes, no = self.chart[p]
        return (yes < 0 or self.accepts(s, self.next[z][e], e, yes, spare)) and \
               (no < 0 or self.accepts(s, self.next[z][e ^ 4], e ^ 4, no, spare))

    def reachable(self, s, z, e, p, v, spare):
        """방향을 정하지 않는 가운뎃소리 v를 쓸 때, 노드 p가 정말 e 방향에서 들어올 수 있는가"""
        if z == 0 and e == 2 and p == 0: return True
        out, (_, yes, no) = LEAVE[v][e], self.chart[p]
        ahead, behind = self.next[z][out], self.next[z][out ^ 4]
        for y in self.before[z][e]:
            if spare or s.op[y] == NOP: return True
            for q in self.into[p]:
                op = self.chart[q][0]
                if s.op[y] is not FREE and s.op[y] != op: continue
                if ahead == y and yes >= 0 and self.chart[yes][0] != op: continue
                if behind == y and no >= 0 and self.chart[no][0] != op: continue
                return True
        return False

    # ── 정해진 것에서 저절로 따라 나오는 것 채우기 ──
    def assign(self, s, z, e, p, from_nop):
        if z < 0: return False
        if s.roles[z][e] >= 0:
            if s.roles[z][e] != p: return False
            if from_nop and s.op[z] == NOP and not s.todo[z] >> e & 1:       # 길 안내만 하며 영원히 도는지 본다
                for _ in range(230):
                    if s.op[z] != NOP or s.todo[z] >> e & 1: return True
                    e = LEAVE[s.vowels[z][0]][e]; z = self.next[z][e]
                    if z < 0 or s.roles[z][e] < 0: return True
                return False
            return True
        if s.op[z] not in (FREE, NOP) and (s.op[z] != self.chart[p][0] or not s.hosts[z] >> p & 1): return False
        s.roles[z][e] = p; s.todo[z] |= 1 << e
        return True

    def spread(self, s):
        again = True
        while again:
            again = False
            for z in range(len(s.op)):
                if s.op[z] is FREE or not s.todo[z]: continue
                for e in range(8):
                    if not s.todo[z] >> e & 1: continue
                    outs = {LEAVE[v][e] for v in s.vowels[z]} if s.op[z] != HLT else {0}
                    if len(outs) > 1: continue
                    s.todo[z] &= ~(1 << e); again = True
                    if s.op[z] == HLT: continue
                    out, p = outs.pop(), s.roles[z][e]
                    if s.op[z] == NOP:
                        if not self.assign(s, self.next[z][out], out, p, True): return False
                    else:
                        _, yes, no = self.chart[p]
                        if yes >= 0 and not self.assign(s, self.next[z][out], out, yes, False): return False
                        if no >= 0 and not self.assign(s, self.next[z][out ^ 4], out ^ 4, no, False): return False
        return True

    # ── 갈래 나누기 ──
    def solve(self, s):
        self.count += 1
        if self.count > self.limit: return None
        if not self.spread(s) or s.left < self.need(s.placed) or s.left < self.need_open(s): return None
        spare = s.left - 1 >= self.need(s.placed)
        best, z = 1000, -1
        for y in range(len(s.op)):                                 # 고를 수 있는 길이 가장 적은 글자를 먼저 정한다
            if s.todo[y]:
                ways, bonus = self.ways(s, y, spare)
                if not ways: return None                           # 막다른 길인지는 보정하기 전의 수로 가린다
                if ways + bonus < best: best, z = ways + bonus, y
        if z < 0: return None if self.need(s.placed) else s        # 할 일이 없으면 다 놓은 것이다
        for t in self.choices(s, z, spare):
            found = self.solve(t) if isinstance(t, State) else self.share(*t)
            if found: return found
        return None

    def ways(self, s, z, spare):
        e0 = (s.todo[z] & -s.todo[z]).bit_length() - 1
        p0 = s.roles[z][e0]; op = self.chart[p0][0]
        if s.op[z] is not FREE:
            return sum(self.exits(s, z, out, p0, spare, s.op[z] == NOP) for out in {LEAVE[v][e0] for v in s.vowels[z]}), 0
        count, bonus = 8 if spare else 0, 0
        if all(self.chart[p][0] == op for p in s.roles[z] if p >= 0):
            count += 1 if op == HLT else sum(self.exits(s, z, out, p0, spare) for out in range(8))
            nodes = self.with_op[op]; fresh = nodes & ~s.placed
            if fresh & (fresh - 1): bonus = -2                    # 순서만 바꾼다
            elif nodes & (nodes - 1) and fresh: bonus = 2
        return count, bonus

    def choices(self, s, z, spare):
        e0 = (s.todo[z] & -s.todo[z]).bit_length() - 1
        p0 = s.roles[z][e0]; op = self.chart[p0][0]
        def fixed(op, hosts, placed, left, vowels):
            t = s.copy(); t.op[z], t.hosts[z], t.placed, t.left, t.vowels[z] = op, hosts, placed, left, vowels
            return t
        if s.op[z] is not FREE:                                    # 명령은 정해졌고 나가는 방향만 고른다
            for out in range(8):
                group = tuple(v for v in s.vowels[z] if LEAVE[v][e0] == out)
                if group and self.exits(s, z, out, p0, spare, s.op[z] == NOP):
                    yield fixed(s.op[z], s.hosts[z], s.placed, s.left, group)
            return
        mine = sum({1 << p for p in s.roles[z] if p >= 0})
        if all(self.chart[p][0] == op for p in s.roles[z] if p >= 0):
            nodes, placed = self.with_op[op], s.placed | mine
            if not mine & (mine - 1) and s.left - 1 >= self.need(placed):             # (가) 한 노드만 맡는다
                loose = spare or s.left - 2 >= self.need(placed)
                if op == HLT: yield fixed(op, mine, placed, s.left - 1, (0,))
                else:
                    for out in range(8):
                        if self.exits(s, z, out, p0, loose):
                            more = [v for v in range(8, 12) if LEAVE[v][e0] == out and self.reachable(s, z, e0, p0, v, spare)]
                            yield fixed(op, mine, placed, s.left - 1, (out, *more))
            subset = nodes if nodes & (nodes - 1) else 0                              # (나) 여러 노드를 겸한다
            while subset:
                placed = s.placed | subset
                if subset & mine == mine and subset & (subset - 1) and s.left - 1 >= self.need(placed):
                    loose = spare or s.left - 2 >= self.need(placed)
                    for v in range(8, 12):
                        if all(self.exits(s, z, LEAVE[v][e], p, loose) and self.reachable(s, z, e, p, v, loose)
                               for e, p in enumerate(s.roles[z]) if p >= 0):
                            yield fixed(op, subset, placed, s.left - 1, (v,)), z, v, subset & ~mine, loose
                subset = (subset - 1) & nodes
        if spare:                                                                     # (다) 길 안내만 한다
            for out in range(8):
                if self.exits(s, z, out, p0, True, True):
                    yield fixed(NOP, -1, s.placed, s.left - 1, tuple(v for v in range(12) if LEAVE[v][e0] == out))

    def share(self, s, z, v, rest, spare):
        """겸하기로 한 노드마다 들어오는 방향을 정한다"""
        if not rest: return self.solve(s)
        p = (rest & -rest).bit_length() - 1
        for e in range(8):
            if s.roles[z][e] < 0 and self.exits(s, z, LEAVE[v][e], p, spare) and self.reachable(s, z, e, p, v, spare):
                t = s.copy(); t.roles[z][e] = p; t.todo[z] |= 1 << e
                self.count += 1
                found = self.share(t, z, v, rest & (rest - 1), spare)
                if found: return found
        return None

    def find(self):
        """놓은 코드를 돌려준다. 없으면 None. 실행은 첫 글자에서 아래로 시작한다"""
        s = State(len(self.cells)); s.roles[0][2] = 0; s.todo[0] = 1 << 2
        s = self.solve(s)
        if not s: return None
        text = [["?"] * n for n in self.rows]
        for z, (r, c) in enumerate(self.cells):
            if s.op[z] is not FREE: text[r][c] = chr(ord(s.op[z]) + 28 * VOWELS[s.vowels[z][0]])
        return "\n".join(map("".join, text))


def shapes(lines, letters):
    """글자 수의 합이 letters인 모든 모양. 빈 줄도 친다"""
    if lines == 1: yield [letters]; return
    for first in range(letters + 1):
        for rest in shapes(lines - 1, letters - first): yield [first, *rest]


def selftest(seed, want):
    """글자마다 명령이 다른 격자를 만든다. 노드가 글자보다 많아서 글자를 겸하지 않으면 놓을 수 없다"""
    rng, done, shared, missed, wrong, over = random.Random(seed), 0, 0, 0, 0, 0
    while done < want:
        rows = [1] * rng.randint(1, 3)
        for _ in range(rng.randint(4, 8)): rows[rng.randrange(len(rows))] += 1
        ops = "방 발 망 맣 빠 파 다 타 자 차 사 산 샇 싸 싼 쌓".split(); rng.shuffle(ops)
        if rng.randrange(3) == 0: ops[rng.randrange(5)] = NOP
        vowel = lambda: VOWELS[rng.randrange(8) if rng.randrange(2) else rng.randrange(8, 12)]
        text = "\n".join("".join(chr(ord(ops.pop(0)) + 28 * vowel()) for _ in range(n)) for n in rows)
        try: chart = extract(text)
        except ValueError: continue
        if not 5 <= len(chart) <= 31: continue
        layout = Layout(chart, rows); layout.limit = 20000; code = layout.find()
        done += 1; shared += len(chart) > sum(rows)
        if code: wrong += extract(code.replace("?", NOP)) != chart
        elif layout.count > layout.limit: over += 1
        else: missed += 1
    print(f"격자 {done}개 (노드가 글자보다 많은 것 {shared}개): 놓침 {missed}, 다른 흐름도 {wrong}, 한도 초과 {over}")


if __name__ == "__main__":
    if sys.argv[1] == "selftest": sys.exit(selftest(int(sys.argv[2]), int(sys.argv[3])))
    chart = trim(extract(open(sys.argv[1], encoding="utf-8").read()), cases())
    todo = shapes(int(sys.argv[3]), int(sys.argv[4])) if sys.argv[2] == "all" else [[int(x) for x in sys.argv[2].split(",")]]
    total = tried = found = 0; start = time.time()
    for rows in todo:
        layout = Layout(chart, rows); code = layout.find()
        tried += 1; total += layout.count
        if code: found += 1; print(*rows, ": 있음"); print(code)
    print(f"모양 {tried}개, 놓을 수 있는 모양 {found}개, 살핀 상태 {total}개")
    print(f"{time.time() - start:.1f}초", file=sys.stderr)
