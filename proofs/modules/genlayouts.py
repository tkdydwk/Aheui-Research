#!/usr/bin/env python3
"""배치를 훑는 계산을 나누어 확인하는 Lean 파일을 만든다. 쓰는 법: genlayouts.py 폴더
`layouts.txt` 의 줄마다 조각 하나이다: 걸음(0 한 칸, 1 두 칸), 밯 의 모음(0 정해짐, 1 통과, 2 반사), 자리의 수, 처음 몇 걸음에 갈 쪽의 집합."""
import sys, os
here = os.path.dirname(os.path.abspath(__file__)); out = sys.argv[1]
def w(n, s):
    p = os.path.join(out, n + '.lean')
    if not os.path.exists(p) or open(p, encoding='utf8').read() != s: open(p, 'w', encoding='utf8').write(s)
B = ['false', 'true']
ps = [l.split() for l in open(os.path.join(here, 'layouts.txt')) if l.strip()]
bins = []
for i, p in sorted(enumerate(ps), key=lambda x: -int(x[1][2])):
    n = int(p[2]) + 1500
    for b in bins:
        if b[1] + n <= 90000: b[0].append(i); b[1] += n; break
    else: bins.append([[i], n])
where = {}
for k, (ids, _) in enumerate(bins):
    s = 'import Round\nimport RowTab\nimport TreeTab\nnamespace Aheui\n'
    for i in sorted(ids):
        where[i] = k; p = ps[i]
        s += f'set_option maxRecDepth 100000 in\ntheorem lay{i} : strt tRow tN tH wtree.has {B[int(p[0])]} {p[1]} [{", ".join(p[3:])}] = true := by decide +kernel\n'
    w(f'Lay{k}', s + 'end Aheui\n')
s = ''.join(f'import Lay{k}\n' for k in range(len(bins))) + 'namespace Aheui\n'
for a in range(3):
    for st in range(2):
        ids = [i for i, p in enumerate(ps) if p[0] == str(st) and p[1] == str(a)]
        nm = f'lays{st}{a}'
        s += f'def {nm} : List (List Nat) := [{", ".join("[" + ", ".join(ps[i][3:]) + "]" for i in ids)}]\n'
        s += f'set_option maxRecDepth 100000 in\ntheorem {nm}_cvr : cvr 9 {nm} = true := by decide +kernel\n'
        s += f'set_option maxRecDepth 100000 in\ntheorem {nm}_ok : ∀ q ∈ {nm}, q.length ≤ 20 ∧ strt tRow tN tH wtree.has {B[st]} {a} q = true := by\n  unfold {nm}\n'
        s += '  repeat (first | (intro q hq; cases hq; done) | refine List.forall_mem_cons.2 ⟨?_, ?_⟩)\n'
        s += ''.join(f'  · exact ⟨by decide, lay{i}⟩\n' for i in ids)
s += 'end Aheui\n'
w('Lays', s)
print(len(ps), 'pieces', len(bins), 'files')
