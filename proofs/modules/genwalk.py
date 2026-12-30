# genwalk.py 폴더: 탐색을 조각마다 커널로 확인하는 Lean 파일을 만든다 (genflights.py 의 파일이 먼저 있어야 한다)
#   Wm_k      정해진 칸의 집합 m 의 k 번째 묶음 (start' … = true)
#   Walks     조각들이 모든 경우를 덮음을 확인하고 묶은 정리 walks_fin
# 조각은 walks.txt 에 한 줄씩 적혀 있다: m k 시작 경로(걸음마다 갈 수 있는 칸의 집합). 이것이 틀려도 증명은 틀리지 않는다: 모자라면 커널이 거절한다.
import sys, os
d = sys.argv[1]; here = os.path.dirname(os.path.abspath(__file__))
def put(name, s):       # 내용이 같으면 다시 쓰지 않는다
    p = os.path.join(d, name + '.lean')
    if not os.path.exists(p) or open(p, encoding='utf-8').read() != s: open(p, 'w', encoding='utf-8', newline='\n').write(s)
files, by = {}, {}
for l in open(os.path.join(here, 'walks.txt')):
    m, k, rd, *p = map(int, l.split())
    ps = by.setdefault((m, rd), []); name = f'w{m}_{rd}_{len(ps)}'
    ps.append((name, p)); files.setdefault((m, k), []).append((name, rd, p))
def firm(m): return [c for c in range(5) if m >> c & 1]
def tb(m): return '[' + ', '.join([f'fl{m}_{c}' if m >> c & 1 else 'noTab' for c in range(5)] + ['noTab' if m >> 1 & 1 else f'fl{m}_1']) + ']'
def use(m): return sorted(set(firm(m)) | ({1} if not m >> 1 & 1 else set()))
for (m, k), ws in files.items():
    put(f'W{m}_{k}', 'import Walk\n' + ''.join(f'import F{m}_{c}\n' for c in use(m)) + 'namespace Aheui\nset_option maxRecDepth 100000\n' +
        ''.join(f"theorem {n} : start' {m} {tb(m)} {rd} {p} = true := by decide +kernel\n" for n, rd, p in ws) + 'end Aheui\n')
s = 'import WalkOk\n' + ''.join(f'import W{m}_{k}\n' for m, k in files) + '''/-! # 탐색 전체 (genwalk.py 가 만든 파일) -/
namespace Aheui
set_option maxRecDepth 100000
'''
for m in range(32):
    s += f'theorem tb{m}_ok : ∀ e, Used {m} e → Covers (nth noTab {tb(m)} e) {m} (cellOf e) := fun e h => match e, h with\n'
    for e in range(6):
        ok = m >> e & 1 if e < 5 else not m >> 1 & 1
        s += f'  | {e}, ' + (f'_ => fl{m}_{e if e < 5 else 1}_ok\n' if ok else 'h => absurd h (by unfold Used; decide)\n')
    s += '  | _ + 6, h => absurd (used_lt h) (Nat.not_lt.2 (Nat.le_add_left ..))\n'
    for rd in (0, 1, 2, 4):
        ps = by[m, rd]
        s += (f'theorem fin{m}_{rd} {{W : World}} (h : W.Ok {m}) : W.Fin {m} inp0 ⟨pos0 {m}, [], {rd}⟩ :=\n  pieces_ok h rfl tb{m}_ok (ps := [{", ".join(str(p) for _, p in ps)}]) (by decide) (by decide +kernel) fun p hp => by\n'
              '    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n'
              f'    rcases hp with {" | ".join(["rfl"] * len(ps))}\n' + ''.join(f'    · exact {n}\n' for n, _ in ps))
s += '''/-- **어떤 배치든, 빈 큐로 밯 에서 시작하면 글자를 잃거나 큐가 비거나 자유 글자가 붙거나 길이 끊기거나 영원히 돈다.** 시작은 처음부터 읽은 글자 수가 0, 1, 2, 4 인 네 가지이다. -/
theorem walks_fin : ∀ m < 32, ∀ rd < 5, rd ≠ 3 → ∀ W : World, W.Ok m → W.Fin m inp0 ⟨pos0 m, [], rd⟩ := fun m hm rd hr h3 _ h => match m, hm, rd, hr, h3, h with
'''
for m in range(32):
    for rd in (0, 1, 2, 4): s += f'  | {m}, _, {rd}, _, _, h => fin{m}_{rd} h\n'
s += '  | _, _, 3, _, h, _ => absurd rfl h\n  | _ + 32, h, _, _, _, _ => absurd h (Nat.not_lt.2 (Nat.le_add_left ..))\n  | _, _, _ + 5, h, _, _ => absurd h (Nat.not_lt.2 (Nat.le_add_left ..))\nend Aheui\n#print axioms Aheui.walks_fin\n'
put('Walks', s)
