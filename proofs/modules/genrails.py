#!/usr/bin/env python3
"""줄의 표(`RailTab.lean`)와, 그 표에 빠진 비트가 없다는 것을 나누어 확인하는 파일(`RailOk0`-`RailOk31`)을 만든다.
쓰는 법: genrails.py 폴더"""
import sys, os
out = sys.argv[1]
def w(n, s):
    p = os.path.join(out, n + '.lean')
    if not os.path.exists(p) or open(p, encoding='utf8').read() != s: open(p, 'w', encoding='utf8').write(s)
w('RailTab', '''import RailFn
namespace Aheui
def tT : List Nat := rail_tab% 0
def tN : List Nat := rail_tab% 1
def tH : List Nat := rail_tab% 2
end Aheui
''')
w('RowTab', '''import RailTab
open Lean Elab Term Meta in
elab "rows_tab%" : term => return toExpr ((List.range 20).map fun i => (Aheui.tT.drop (5*i)).take 5)
/-- `tT` 를 다섯 칸씩 끊은 것 -/
def Aheui.tRow : List (List Nat) := rows_tab%
''')
for k in range(32):
    w(f'RailOk{k}', f'''import RailTab
namespace Aheui
theorem rail_ok{k} : allOk tT tN tH ((rails.drop {400*k}).take 400) {64+400*k} = true := by decide +kernel
end Aheui
''')
