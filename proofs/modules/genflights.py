# genflights.py 폴더: 비행의 표 96개를 확인하는 Lean 파일을 만든다
#   Shape0..4       떠나는 칸마다 모양의 표 (shapesOk)
#   Fm_c            정해진 칸의 집합 m, 떠나는 칸 c 의 표와, 그것을 확인하는 계산 (covers)
#   Flights         그래서 표마다 빠짐없다 (Covers)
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
def big(m): return bin(m).count('1') < 2
def ways(m): return ['false'] if m >> 4 & 1 else ['false', 'true']
pairs = [(m, c) for m in range(32) for c in range(5) if need(m, c)]
for m, c in pairs:
    f = f'fl{m}_{c}'
    s = f'import Shape{c}\n{H}noncomputable def {f} : Tab := fly_tab% {m} {c}\n'
    if big(m):
        s += f'theorem {f}_t : tidy {f} {m} = true := by decide +kernel\ntheorem {f}_k : Nat.ble (Nat.pow 2 (Nat.add 64 (Nat.mul {N} {K}))) sh{c}.full = false := by decide +kernel\n'
        for a in range(K):
            for w in ways(m): s += f'theorem {f}_{a}_{w} : coversAt {f} sh{c} {m} {c} {N} {a} {w} = true := by decide +kernel\n'
    else: s += f'theorem {f}_c : covers {f} sh{c} {m} {c} = true := by decide +kernel\n'
    put(f'F{m}_{c}', s + 'end Aheui\n')

s = 'import Table\n' + ''.join(f'import F{m}_{c}\n' for m, c in pairs) + f'/-! # 표 96개에는 모든 비행이 들어 있다 (genflights.py 가 만든 파일) -/\n{H}'
for m, c in pairs:
    f = f'fl{m}_{c}'
    if big(m):
        s += f'theorem {f}_ok : Covers {f} {m} {c} := covers_slabs (n := {N}) (k := {K}) (by decide) sh{c}_ok {f}_t {f}_k fun a h => match a, h with\n'
        for a in range(K): s += f'  | {a}, _ => ⟨{f}_{a}_false, ' + (f'fun _ => {f}_{a}_true⟩\n' if len(ways(m)) > 1 else 'fun h => absurd h (by decide)⟩\n')
        s += f'  | a + {K}, h => absurd h (Nat.not_lt.2 (Nat.le_add_left ..))\n'
    else: s += f'theorem {f}_ok : Covers {f} {m} {c} := covers_ok sh{c}_ok {f}_c\n'
put('Flights', s + 'end Aheui\n')
