"""`나` 와 통로를 고르는 `ㅅ` (Pas.lean) 의 표 `TabP.lean` 을 만든다.
수는 7 8 9 2 4 6 0 의 차례이고, 2 뒤의 글자를 1 2 3 .. 으로 센다. 시각은 통로에 마지막으로 넣은 글자의 번호이고, `ㅃ` 은 그 글자를 넣는다.
표 tA 는 2 와 4 를 바꾼 두 입력, tB 는 4 와 6 을 바꾼 두 입력에 쓴다. 표가 틀려도 Lean 의 검사(`tA_ok`, `tB_ok`)에서 걸린다."""
import sys
from collections import deque
def solve(cur):
    F, used, q = {}, {}, deque()
    def add(v, u):
        if u not in F[v]: F[v].add(u); q.append((v, u))
    def init(v):
        if v in F: return
        F[v] = set(); used.setdefault(v, set())
        for l in cur:
            if l >= v[0]: add(v, (l,) + cur[l])
    def comb(v, w, u):
        assert (u[1] == 0) == (u[2] == 0)
        if u[1]: add(v, (u[0], w[1] // u[1], w[2] // u[2]))
    l0 = min(cur); init((l0,) + cur[l0])
    while q:
        v, x = q.popleft(); init(x); used[x].add(v)
        for u in list(F[x]): comb(v, x, u)
        for p in list(used[v]): comb(p, v, x)
    return F
end = {6: (10, 10), 7: (48, 48), 8: (10, 10), 9: (-1, -1)}
T = {'tA': solve({1: (50, 52), 2: (10, 10), 4: (10, 10), 5: (54, 54), **end}), 'tB': solve({3: (52, 54), 4: (10, 10), **end})}
f = lambda k: '(%d,%d,%d)' % k
o = ['import TabQ', '/-! `genpas.py` 가 만든 표. (통로에 마지막으로 넣은 글자의 번호, 첫 실행의 값, 둘째 실행의 값) 바로 위에 놓일 수 있는 것들. -/', 'namespace Aheui.Quot']
for t, F in T.items():
    ks = sorted(F); names = []
    for i in range(0, len(ks), 3):
        names.append('%s%d' % (t, i // 3))
        o.append('def %s : List (Ky × List Ky) := [\n%s]' % (names[-1], ',\n'.join('  (%s, [%s])' % (f(k), ', '.join(f(x) for x in sorted(F[k]))) for k in ks[i:i+3])))
    o.append('def %s : List (Ky × List Ky) := ' % t + ' ++ '.join(names))
open(sys.argv[1], 'w').write('\n'.join(o) + '\nend Aheui.Quot\n')
