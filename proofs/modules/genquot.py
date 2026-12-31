"""`나` 와 다른 `ㅅ` (Quot.lean) 의 표 `TabQ.lean` 을 만든다.
첫 입력은 3⏎2⏎6⏎0⏎, 둘째는 3⏎6⏎2⏎0⏎. 스택에서 2/6 이 든 칸 위에 놓일 수 있는 (읽은 글자 수, 첫 실행의 값, 둘째 실행의 값) 을 모두 모은다.
표가 틀려도 Lean 의 검사(`tb_ok`)에서 걸린다."""
import sys
from collections import deque
A, B, N = 50, 54, 8
ch = {3: 10, 5: 10, 6: 48, 7: 10}
F, used, q = {}, {}, deque()
def add(v, u):
    if u not in F[v]: F[v].add(u); q.append((v, u))
def init(v):
    if v in F: return
    F[v] = set(); used.setdefault(v, set()); add(v, v); add(v, (N, -1, -1))
    for t in range(v[0], N):
        if t in ch: add(v, (t + 1, ch[t], ch[t]))
def comb(v, w, u):
    assert (u[1] == 0) == (u[2] == 0)
    if u[1]: add(v, (u[0], w[1] // u[1], w[2] // u[2]))
for t in range(3, N + 1): init((t, A, B))
while q:
    v, x = q.popleft(); init(x); used[x].add(v)
    for u in list(F[x]): comb(v, x, u)
    for p in list(used[v]): comb(p, v, x)
f = lambda k: '(%d,%d,%d)' % k
o = ['/-! `genquot.py` 가 만든 표. (읽은 글자 수, 첫 실행의 값, 둘째 실행의 값) 바로 위에 놓일 수 있는 것들. -/', 'namespace Aheui.Quot', 'abbrev Ky := Nat × Int × Int']
ks = sorted(F); names = []
for i in range(0, len(ks), 5):
    names.append('t%d' % (i // 5))
    o.append('def %s : List (Ky × List Ky) := [\n%s]' % (names[-1], ',\n'.join('  (%s, [%s])' % (f(k), ', '.join(f(x) for x in sorted(F[k]))) for k in ks[i:i+5])))
o.append('def tb : List (Ky × List Ky) := ' + ' ++ '.join(names))
open(sys.argv[1], 'w').write('\n'.join(o) + '\nend Aheui.Quot\n')
