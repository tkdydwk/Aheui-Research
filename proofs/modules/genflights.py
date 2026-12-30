# genflights.py 폴더: 비행의 표 96개를 확인하는 Lean 파일을 만든다
#   Shape0..4       떠나는 칸마다 모양의 표 (shapesOk)
#   Fm_c            정해진 칸의 집합 m, 떠나는 칸 c 의 표가 빠짐없음 (Covers)
#   Flights         모두 묶은 정리 flights_cover
# 이 파일이 틀려도 증명은 틀리지 않는다. 표가 모자라면 커널이 거절한다.
import sys, os
d = sys.argv[1]
H = 'namespace Aheui\nset_option maxRecDepth 100000\n'
N, K = 300, 10          # 큰 표는 모양을 300 개씩 10 묶음으로 나눈다 (메모리 3GB 아래)
def put(name, s):       # 내용이 같으면 다시 쓰지 않는다
    p = os.path.join(d, name + '.lean')
    if not os.path.exists(p) or open(p, encoding='utf-8').read() != s: open(p, 'w', encoding='utf-8', newline='\n').write(s)
def need(m, c): return m >> c & 1 or (c == 1 and not m >> 1 & 1)

for c in range(5):
    put(f'Shape{c}', f'import TabGen\n{H}noncomputable def sh{c} : ShTab := shape_tab% {c}\n'
        f'theorem sh{c}_ok : shapesOk sh{c} {c} = true := by decide +kernel\nend Aheui\n')
pairs = [(m, c) for m in range(32) for c in range(5) if need(m, c)]
for m, c in pairs:
    f = f'fl{m}_{c}'
    s = f'import Shape{c}\n{H}noncomputable def {f} : Tab := fly_tab% {m} {c}\n'
    if bin(m).count('1') > 1:
        s += f'theorem {f}_ok : Covers {f} {m} {c} := covers_ok sh{c}_ok (by decide +kernel)\n'
    else:
        ws = ['false'] if m >> 4 & 1 else ['false', 'true']
        for a in range(K):
            for w in ws: s += f'theorem {f}_{a}_{w} : coversAt {f} sh{c} {m} {c} {N} {a} {w} = true := by decide +kernel\n'
        s += f'theorem {f}_ok : Covers {f} {m} {c} := covers_slabs (n := {N}) (k := {K}) (by decide) sh{c}_ok (by decide +kernel) (by decide +kernel) fun a h => match a, h with\n'
        for a in range(K): s += f'  | {a}, _ => ⟨{f}_{a}_false, ' + (f'fun _ => {f}_{a}_true⟩\n' if len(ws) > 1 else 'fun h => absurd h (by decide)⟩\n')
        s += f'  | a + {K}, h => absurd h (Nat.not_lt.2 (Nat.le_add_left ..))\n'
    put(f'F{m}_{c}', s + 'end Aheui\n')

s = ''.join(f'import F{m}_{c}\n' for m, c in pairs) + f'''/-! # 모든 비행의 표 (genflights.py 가 만든 파일) -/
{H}
/-- 방향이 정해진 칸의 집합이 m 일 때 칸 c 에서 떠나는 비행의 표 -/
noncomputable def flTab (m c : Nat) : Tab := nth noTab (nth [] [
''' + ',\n'.join('  [' + ', '.join(f'fl{m}_{c}' if need(m, c) else 'noTab' for c in range(5)) + ']' for m in range(32)) + '''] m) c
/-- 표가 필요한 경우: 정해진 칸에서 떠나거나, 정해지지 않은 밯(칸 1)에서 시작한다 -/
def need (m c : Nat) : Bool := m.testBit c || (Nat.beq c 1 && !m.testBit 1)
'''
for m in range(32):
    s += f'theorem fl{m}_all : ∀ c < 5, need {m} c = true → Covers (flTab {m} c) {m} c := fun c h n => match c, h, n with\n'
    for c in range(5): s += f'  | {c}, _, ' + (f'_ => fl{m}_{c}_ok\n' if need(m, c) else 'n => absurd n (by decide)\n')
    s += '  | _ + 5, h, _ => absurd h (Nat.not_lt.2 (Nat.le_add_left ..))\n'
s += '/-- **표 96개에는 모든 비행이 들어 있다.** -/\ntheorem flights_cover : ∀ m < 32, ∀ c < 5, need m c = true → Covers (flTab m c) m c := fun m h => match m, h with\n'
for m in range(32): s += f'  | {m}, _ => fl{m}_all\n'
s += '  | _ + 32, h => absurd h (Nat.not_lt.2 (Nat.le_add_left ..))\nend Aheui\n#print axioms Aheui.flights_cover\n'
put('Flights', s)
