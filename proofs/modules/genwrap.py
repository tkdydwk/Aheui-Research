#!/usr/bin/env python3
"""0 이 나오는 되풀이의 표를 만든다. 쓰는 법: genwrap.py 폴더
`words/un_1.txt`, `un_0.txt` 는 증명서를 찾지 못한 되풀이의 목록이다. 순환이 글자를 읽지 않고 언젠가 0 을 보는 것만 `WrapTab.lean` 에 적는다."""
import sys, os
here = os.path.dirname(os.path.abspath(__file__)); out = sys.argv[1]
def w(n, s):
    p = os.path.join(out, n + '.lean')
    if not os.path.exists(p) or open(p, encoding='utf8').read() != s: open(p, 'w', encoding='utf8').write(s)
C = {'B': 1, 'R': 2, 'A': 3, 'D': 4}; M = 1 << 64
def cde(s):
    h = 0
    for c in s: h = 8 * h + C[c]
    return h
def step(c, q, z):
    if c == 'B': return (None if q and q[0] == 0 else (q[1:], z))
    if c == 'R': return (None if not z else (q + z[:1], z[1:]))
    if c == 'A': return ((q[2:] + [(q[0] + q[1]) % M], z) if len(q) > 1 else (q, z))
    return (q[:1] + q, z)
def run(s, q, z):
    for c in s:
        r = step(c, q, z)
        if r is None: return None
        q, z = r
    return q, z
def tab(r, c):
    rows = []
    for l in open(os.path.join(here, 'words', f'un_{r}.txt')):
        if '|' not in l: continue
        u, v = l.strip().split('|')
        if 'R' in v: continue
        s = run(u, [], c)
        if s is None: continue
        for k in range(400):
            t = run(v, *s)
            if t is None: break
            if len(t[0]) > 200: k = -1; break
            s = t
        else: k = -1
        if k < 0: continue
        rows.append((cde(u + v), cde(u), k, ','.join(map(str, s[0])) or '-', ','.join(map(str, s[1])) or '-'))
    return sorted(rows)
s = 'import PairW\nimport InpTab\nimport RowTab\nimport TreeTab\nnamespace Aheui\nnoncomputable section\n'
for r, c in ((1, [10]), (0, [57, 10])):
    t = tab(r, c)
    s += f'set_option maxRecDepth 100000 in\ndef ztree{r} : Tz := tz_tab% "' + ';'.join(f'{u} {w_} {k} {q} {z}' for w_, u, k, q, z in t) + '"\n'
    n = 0
    for i in range(0, len(t), 100):
        s += f'set_option maxRecDepth 100000 in\ntheorem zok{r}_{n} : ((ztree{r}.list.drop {i}).take 100).all (zok {c} (inps.getD 0 [])) = true := by decide +kernel\n'; n += 1
    print(r, len(t), n)
s += '''/-- 숫자를 읽은 뒤에 나란히 돌릴 다섯 입력과, 그 뒤에 오는 글자 `200⏎202⏎204⏎` -/
def pt5 : List (List Nat) := [0, 14, 2, 13, 12].map fun i => inps.getD i []
def tl3 : List Nat := [50, 48, 48, 10, 50, 48, 50, 10, 50, 48, 52, 10]
set_option hygiene false in
open Lean Elab Term Meta in
elab "xt5%" : term => return toExpr ((List.map (fun x => x ++ tl3) pt5))
def xt5 : List (List Nat) := xt5%
theorem xt5_eq : xt5 = pt5.map fun x => x ++ tl3 := by decide +kernel
/-- 읽으면서 자라는 되풀이 -/
def prs : List (Nat × Nat) := PRS
/-- 되풀이마다 보는 것 -/
def tbW : TB := tbA (tbP tRow tN xt5 wtree ztree1 ztree0) (tbR tRow tN prs)
theorem side_row : SideOk tRow := by unfold SideOk; decide +kernel
end
end Aheui
'''
pr = sorted({(cde(u + v), cde(u)) for r in (1, 0) for l in open(os.path.join(here, 'words', f'un_{r}.txt')) if '|' in l for u, v in [l.strip().split('|')] if 'R' in v})
s = s.replace('PRS', '[' + ', '.join(f'({b}, {a})' for a, b in pr) + ']')
print(len(pr), 'pairs')
w('WrapTab', s)
# 0 이 나오지 않고 읽지도 않는 되풀이: 자라거나(grow) 세 배씩 커진다(odd)
inp = [[ord(c) for n in l.split() for c in n + '\n'] for l in open(os.path.join(here, 'words', 'inputs.txt'))]
def loc(v, q, m):
    F = q[:m]
    if len(F) < m: return False
    for c in v:
        if c == 'R': continue
        if c == 'A':
            if len(F) < 2: return False
            F = F[2:]
        elif not F: return False
        else: F = F[1:] if c == 'B' else F[:1] + F
    return F[:m] == q[:m]
def rest(r, c):
    done = {(a, b) for b, a, *_ in tab(r, c)}
    rows = []
    for l in open(os.path.join(here, 'words', f'un_{r}.txt')):
        if '|' not in l: continue
        u, v = l.strip().split('|'); key = (cde(u), cde(u + v))
        if 'R' in v or key in done: continue
        cr = None
        for j in range(4):
            s = run(u + v * j, [], c + inp[0])
            if s and run(v, *s):
                for m in (1, 2, 3):
                    if cr is None and loc(v, s[0], m): cr = f'.grow 0 {j} {m}'
        if cr is None:
            s = run(u + v, [], c + inp[0]); q = [x % 32 for x in s[0]]; t = q
            for j in range(1, 33):
                for ch in v:
                    if ch == 'B':
                        if t[0] == 0: t = None; break
                        t = t[1:]
                    elif ch == 'A': t = t[2:] + [(t[0] + t[1]) % 32] if len(t) > 1 else t
                    elif ch == 'D': t = t[:1] + t
                if t is None or len(t) > 40: break
                if t == q: cr = f'.odd 0 {j}'; break
        assert cr, (r, u, v)
        rows.append((key[1], key[0], cr))
    return sorted(rows)
s = 'import WrapTab\nimport Rest\nnamespace Aheui\nnoncomputable section\n'
for r, c in ((1, [10]), (0, [57, 10])):
    t = rest(r, c); print(r, len(t), 'rest')
    s += f'def rst{r} : List Row2 := [' + ', '.join(f'({u}, {w_}, {cr})' for w_, u, cr in t) + ']\n'
    s += f'set_option maxRecDepth 100000 in\ntheorem rst{r}_ok : rst{r}.all (Row2.ok inps {c}) = true := by decide +kernel\n'
w('RestTab', s + 'end\nend Aheui\n')
