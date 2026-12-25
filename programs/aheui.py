"""아희 실행기 (정렬 코드에 필요한 명령 전부)
사용: python3 aheui.py 코드.aheui [--old] [--steps] < 입력
  --old   크기를 따로 세는 옛 판(rpaheui 1.2.2-24)의 버그를 흉내 낸다
  --steps 실행한 명령 수를 표준 오류로 알려 준다
"""
import sys

CHO = "ㄱㄲㄴㄷㄸㄹㅁㅂㅃㅅㅆㅇㅈㅉㅊㅋㅌㅍㅎ"
STROKES = [0, 2, 4, 4, 2, 5, 5, 3, 5, 7, 9, 9, 7, 9, 9, 8, 4, 4, 6, 2, 4, 1, 3, 4, 3, 4, 4, 3]
NEED = {"ㄴ": 2, "ㄷ": 2, "ㄸ": 2, "ㄹ": 2, "ㅌ": 2, "ㅈ": 2, "ㅍ": 2, "ㅁ": 1, "ㅃ": 1, "ㅆ": 1, "ㅊ": 1}
NOTHING = "ㄱㄲㅇㅉㅋ"                      # 아무 일도 하지 않는 첫소리
QUEUE, PIPE = 21, 27                         # 받침 ㅇ = 큐, ㅎ = 통로. 나머지는 스택
RIGHT, DOWN, LEFT, UP = (0, 1), (1, 0), (0, -1), (-1, 0)
MOVE = {0: (RIGHT, 1), 2: (RIGHT, 2), 4: (LEFT, 1), 6: (LEFT, 2),
        8: (UP, 1), 12: (UP, 2), 13: (DOWN, 1), 17: (DOWN, 2)}


class Machine:
    """저장 공간과 입출력. do(명령, 받침)은 명령 하나를 실행하고 성공했는지 돌려준다"""

    def __init__(self, data, old=False):
        self.data, self.pos, self.out, self.old = data, 0, [], old
        self.store = [[] for _ in range(28)]
        self.sel, self.size, self.last = 0, 0, 0   # 고른 저장 공간, 세어 둔 크기, 통로에 마지막으로 넣은 값

    def push(self, i, v):
        self.store[i].append(v)
        if i == PIPE: self.last = v

    def pop(self):
        q = self.store[self.sel]
        return q.pop(0) if self.sel == QUEUE else q.pop()

    def do(self, op, tail):
        q, need = self.store[self.sel], NEED.get(op, 0)
        if (self.size if self.old else len(q)) < need: return False    # 원소가 모자라면 실패
        if op in "ㄴㄷㄸㄹㅌㅈ":
            a = self.pop(); b = self.pop()
            self.push(self.sel, b + a if op == "ㄷ" else b * a if op == "ㄸ" else b - a if op == "ㅌ" else
                      int(b >= a) if op == "ㅈ" else b // a if op == "ㄴ" else b % a)
            self.size -= 1
        elif op == "ㅁ":
            v = self.pop(); self.size -= 1
            if tail == 21: self.out.append(str(v))                     # 망 : 수로 출력
            elif tail == 27: self.out.append(chr(v))                   # 맣 : 문자로 출력
        elif op == "ㅂ":
            self.push(self.sel, self.number() if tail == 21 else self.char() if tail == 27 else STROKES[tail])
            self.size += 1
        elif op == "ㅃ":
            if self.sel == QUEUE: q.insert(0, q[0])
            else: self.push(self.sel, self.last if self.sel == PIPE else q[-1])
            self.size += 1
        elif op == "ㅍ":
            i, j = (0, 1) if self.sel == QUEUE else (-1, -2)
            q[i], q[j] = q[j], q[i]
        elif op == "ㅅ":
            self.sel = tail; self.size = len(self.store[tail])         # 옛 판은 여기서만 크기를 다시 맞춘다
        elif op == "ㅆ":
            self.push(tail, self.pop()); self.size -= 1                # 제자리로 옮겨도 1을 뺀다: 옛 판의 버그
        elif op == "ㅊ":
            self.size -= 1
            return self.pop() != 0                                     # 0이면 실패
        return True

    def number(self):                                                  # 방 : 수와 그 뒤의 공백 하나를 읽는다
        e = self.pos + (self.data[self.pos:self.pos + 1] == "-")
        while self.data[e:e + 1].isdigit(): e += 1
        v = int(self.data[self.pos:e])
        self.pos = e + (self.data[e:e + 1] in (" ", "\t", "\n"))
        return v

    def char(self):                                                    # 밯 : 문자를 읽는다. 입력이 끝났으면 -1
        self.pos += 1
        return ord(self.data[self.pos - 1]) if self.pos <= len(self.data) else -1


def decode(ch):
    """글자 -> (첫소리, 가운뎃소리 번호, 끝소리 번호). 한글 음절이 아니면 None"""
    k = ord(ch) - 0xAC00
    return (CHO[k // 588], k // 28 % 21, k % 28) if 0 <= k < 11172 else None


def turn(vowel, d, s):
    """가운뎃소리가 정하는 다음 방향과 걸음"""
    if vowel in MOVE: return MOVE[vowel]
    back = (-d[0], -d[1])
    if vowel == 18: return (back if d[0] else d), s      # ㅡ : 세로로 오면 되돌아간다
    if vowel == 20: return (back if d[1] else d), s      # ㅣ : 가로로 오면 되돌아간다
    if vowel == 19: return back, s                       # ㅢ : 언제나 되돌아간다
    return d, s                                          # ㅐ 등 : 그대로 지나간다


def advance(grid, r, c, d, s):
    """한 번 움직인다. 격자 끝을 넘으면 반대편에서 이어진다"""
    if d == RIGHT:
        c += s
        if c > max(map(len, grid)): c = 0
    elif d == LEFT:
        c -= s
        if c < 0: c = max(0, len(grid[r]) - 1)
    elif d == DOWN:
        r += s
        if r >= len(grid):
            r = 0
            while c >= len(grid[r]): r += 1
    else:
        r -= s
        if r < 0:
            r = len(grid) - 1
            while c >= len(grid[r]): r -= 1
    return r, c


def run(source, data, old=False, limit=10**9, watch=None):
    """(출력, 종료 코드, 명령 수). 명령을 limit개 넘게 쓰면 TimeoutError"""
    grid = [[decode(ch) for ch in line] for line in source.rstrip("\n").split("\n")]
    m, r, c, d, s, steps = Machine(data, old), 0, 0, DOWN, 1, 0
    while True:
        cell = grid[r][c] if c < len(grid[r]) else None
        if cell:
            op, vowel, tail = cell
            d, s = turn(vowel, d, s)
            if op not in NOTHING:
                steps += 1
                if steps > limit: raise TimeoutError
                if op == "ㅎ":
                    q = m.store[m.sel]
                    return "".join(m.out), (q[0 if m.sel == QUEUE else -1] if q else 0) & 255, steps
                if watch: watch(m, op)
                if not m.do(op, tail): d = (-d[0], -d[1])              # 실패하면 반대로 간다
        r, c = advance(grid, r, c, d, s)


if __name__ == "__main__":
    name = [a for a in sys.argv[1:] if not a.startswith("--")][0]
    text, code, steps = run(open(name, encoding="utf-8").read(), sys.stdin.read(), "--old" in sys.argv)
    sys.stdout.write(text)
    if "--steps" in sys.argv: print(f"명령 {steps}개", file=sys.stderr)
    sys.exit(code)
