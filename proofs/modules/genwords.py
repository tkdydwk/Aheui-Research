#!/usr/bin/env python3
"""되풀이마다의 증명서를 Lean 파일로 만든다. 쓰는 법: genwords.py 자료폴더 폴더
자료폴더에는 `cr_2.txt`, `cr_1.txt`, `cr_0.txt` 가 있다 (줄마다 `앞부분|순환 증명서`). 숫자는 읽기 시작한 자리이다."""
import sys, os
src, out = sys.argv[1], sys.argv[2]
C = {'B': 1, 'R': 2, 'A': 3, 'D': 4}
def cde(w):
    h = 0
    for c in w: h = 8 * h + C[c]
    return h
def w(n, s):
    p = os.path.join(out, n + '.lean')
    if not os.path.exists(p) or open(p, encoding='utf8').read() != s: open(p, 'w', encoding='utf8').write(s)
K = {'l': '0', 'd': '1', 'o': '2'}
CH = 500
keys = set(); parts = {}
inp = [[ord(c) for n in l.split() for c in n + '\n'] for l in open(os.path.join(src, 'inputs.txt'))]
for r in (2, 1, 0):
    rows = []
    for l in open(os.path.join(src, f'cr_{r}.txt')):
        t = l.split()
        if len(t) < 3: continue
        u, v = t[0].split('|'); a, b = cde(u), cde(u + v)
        rows.append((b, a, ' '.join([K[t[1]]] + (t[2:6] + t[7:] if t[1] == 'd' else t[2:])))); keys.add((b, a))
    for l in open(os.path.join(src, f'un_{r}.txt')):
        if '|' in l: u, v = l.strip().split('|'); keys.add((cde(u + v), cde(u)))
    rows.sort(); parts[r] = [rows[i:i+CH] for i in range(0, len(rows), CH)]
w('InpTab', 'import CertFn\nnamespace Aheui\n/-- 증명서에 쓰는 입력들 -/\ndef inps : List (List Nat) := ' + '[' + ', '.join(str(x) for x in inp) + ']\nend Aheui\n')
w('TreeTab', 'import CertFn\nnamespace Aheui\nset_option maxRecDepth 100000 in\nnoncomputable def wtree : Tr := tree_tab% "' + ';'.join(f'{a} {b}' for b, a in sorted(keys)) + '"\nend Aheui\n')
pre = {2: '[]', 1: '[10]', 0: '[57, 10]'}
for r in (2, 1, 0):
    for i, p in enumerate(parts[r]):
        w(f'Word{r}_{i}', f'''import InpTab
namespace Aheui
set_option maxRecDepth 100000 in
noncomputable def wd{r}_{i} : List Row1 := row_tab% "{';'.join(f'{a} {b} {c}' for b, a, c in p)}"
set_option maxRecDepth 100000 in
theorem wd{r}_{i}_ok : wd{r}_{i}.all (Row1.ok inps {pre[r]}) = true := by decide +kernel
end Aheui
''')
print({r: len(p) for r, p in parts.items()}, len(keys))
