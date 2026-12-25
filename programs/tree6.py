"""여섯 가지 명령으로 충분하다: 유한한 표 {입력: 출력}을 그대로 계산하는 아희 코드를 만든다 (본문 2.3)
쓰는 명령은 밯 빠 타 차 맣 하 여섯 가지이고, 아와 우는 길 안내만 한다
사용: python3 tree6.py [수의 개수 한도] [절댓값 한도]     작은 정렬 문제의 코드를 tree6.aheui에 쓰고 모든 입력에서 확인한다
"""
import sys
from itertools import permutations
import aheui


def constant(v):
    """v를 넣는다. 입력이 끝나면 밯은 -1을 넣으므로 -1 - (-1) = 0, n - (-1) = n + 1이다"""
    return ["밯"] if v == -1 else ["밯", "밯", "타"] + ["밯", "타"] * v


def ask(rows, k):
    """스택 맨 위가 k번째 글자일 때 남은 후보 rows를 가려내는 나무 = (차례로 할 명령, 0이 아니면, 0이면)"""
    if len(rows) == 1:                                            # 입력을 알아냈다: 정답을 출력하고 끝낸다
        return [op for ch in rows[0][1] for op in constant(ord(ch)) + ["맣"]] + ["하"], None, None
    v = min(text[k] for text, _ in rows)
    same = [row for row in rows if row[0][k] == v]
    other = [row for row in rows if row[0][k] != v]
    down = (["차"], ask(same, k - 1), None) if v else (["차"], None, ask(same, k - 1))    # v를 버리고 다음 글자로
    if not other: return down
    return ["빠"] + constant(v) + ["타", "차"], ask(other, k), down   # 복제해서 v를 빼고 0인지 본다


def place(tree):
    """나무를 격자에 놓는다. 명령은 아래로 잇고, 차에서 0이 아니면 오른쪽, 0이면 왼쪽으로 간다.
    ({(줄, 칸): 글자}, 왼쪽 너비, 오른쪽 너비). 뿌리는 (0, 0)이고 위에서 들어온다"""
    ops, yes, no = tree
    cells = {(r, 0): chr(ord(op) + 13 * 28) for r, op in enumerate(ops)}           # ㅏ -> ㅜ
    if ops[-1] == "하": return cells, 0, 0
    row, left, right = len(ops) - 1, 0, 0
    cells[row, 0] = "차"
    for child, side in ((yes, 1), (no, -1)):
        if child is None: continue
        sub, l, r = place(child)
        shift = l + 1 if side > 0 else -(r + 1)
        cells[row, shift] = "우"
        for (y, x), ch in sub.items(): cells[row + 1 + y, shift + x] = ch
        if side > 0: right = shift + r
        else: left = l - shift
    return cells, left, right


def build(table):
    n = max(map(len, table))                                      # 밯을 n번 하면 입력을 다 읽고 뒤는 -1로 찬다
    rows = [(tuple(map(ord, text)) + (-1,) * (n - len(text)), out) for text, out in table.items()]
    ops, yes, no = ask(rows, n - 1)
    cells, left, _ = place((["밯"] * n + ops, yes, no))
    cells = {(y + 1, x + left): ch for (y, x), ch in cells.items()}
    cells[0, 0] = "아"; cells[0, left] = "우"
    lines = [[] for _ in range(max(y for y, _ in cells) + 1)]
    for (y, x), ch in sorted(cells.items()): lines[y] += [" "] * (x - len(lines[y])) + [ch]
    return "\n".join(map("".join, lines))


def sorting_table(count, big):
    text = lambda nums: "".join(f"{v}\n" for v in nums)
    return {text((n, *nums)): text(sorted(nums)) for n in range(1, count + 1) for nums in permutations(range(-big, big + 1), n)}


if __name__ == "__main__":
    table = sorting_table(int(sys.argv[1]) if len(sys.argv) > 1 else 2, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    code = build(table)
    open("tree6.aheui", "w", encoding="utf-8").write(code + "\n")
    for text, out in table.items(): assert aheui.run(code, text)[0] == out, text
    letters = [ch for ch in code if aheui.decode(ch)]
    kinds = sorted({chr(0xAC00 + (ord(ch) - 0xAC00) // 588 * 588 + (ord(ch) - 0xAC00) % 28) for ch in letters} - {"아"})
    print(f"입력 {len(table)}가지를 모두 맞혔다. 쓴 명령 {len(kinds)}가지: {' '.join(kinds)}. 한글 {len(letters)}자")
