#!/usr/bin/env python3
"""나누어 확인한 표들을 한데 모으는 파일(`LastTab.lean`)을 만든다. 쓰는 법: genlast.py 폴더
폴더에는 genrails.py, genwords.py, genwrap.py, genlayouts.py 가 만든 파일들이 이미 있어야 한다."""
import sys, os, glob
here = os.path.dirname(os.path.abspath(__file__)); out = sys.argv[1]
nw = {r: len(glob.glob(os.path.join(out, f'Word{r}_*.lean'))) for r in (2, 1, 0)}
inp = [l.split() for l in open(os.path.join(here, 'words', 'inputs.txt')) if l.strip()]
s = 'import Cover\nimport Lays\nimport RestTab\n' + ''.join(f'import RailOk{k}\n' for k in range(32)) + ''.join(f'import Word{r}_{i}\n' for r in (2, 1, 0) for i in range(nw[r]))
s += '''/-! # 표를 한데 모으기 (genlast.py 가 만든 파일) -/
namespace Aheui
noncomputable section

theorem tab_ok : TabOk tRow tN tH := by
  refine tab_of (T0 := tT) (by decide +kernel) (by decide +kernel) fun k hk => ?_
  match k, hk with
'''
s += ''.join(f'  | {k}, _ => exact rail_ok{k}\n' for k in range(32)) + '  | n+32, h => omega\n'
s += '/-- 증명서에 쓰는 입력들을 수로 적은 것 -/\ndef inpZ : List (List Int) := [' + ', '.join('[' + ', '.join(l) + ']' for l in inp) + ']\n'
s += '''theorem inp_cod : inpZ.map cod = inps := by decide +kernel
theorem xt_eq : (pt5.map fun x => x ++ cod [200, 202, 204]) = xt5 := by decide +kernel
theorem lay_out (W : Wd) (p0 : Ps) (s : Bool) (a : Nat) (hW : W.Ok) (ha : a < 3) (hs : Stt W p0 s a) :
    Out W (fun u v p => QP tRow tN tH xt5 wtree [ztree1, ztree0] W p0 u v p ∧ QR tRow tN tH prs W p0 u v p) p0 := by
  have hQ : TbOk tRow tN tH W tbW (fun u v p => QP tRow tN tH xt5 wtree [ztree1, ztree0] W p0 u v p ∧ QR tRow tN tH prs W p0 u v p) p0 := tbA_ok (tbP_ok tab_ok (by decide +kernel)) (tbR_ok tab_ok (by decide +kernel))
  have go : ∀ {ps}, cvr 40 9 ps = true → (∀ q ∈ ps, q.length ≤ 20 ∧ strt tRow tN tH tbW s a q = true) → Out W _ p0 := fun h1 h2 =>
    strt_ok tab_ok hQ (by decide +kernel) (by decide +kernel) (by decide +kernel) hW ha hs h1 h2
  match s, a, ha with
'''
s += ''.join(f'  | {"true" if st else "false"}, {a}, _ => exact go lays{st}{a}_cvr lays{st}{a}_ok\n' for st in (0, 1) for a in range(3))
c = {2: '[]', 1: '[10]', 0: '[57, 10]'}
for r in (2, 1, 0):
    s += f'def wa{r} : List Row1 := ' + ' ++ ('.join(f'wd{r}_{i}' for i in range(nw[r])) + ')' * (nw[r] - 1) + '\n'
    s += f'theorem wa{r}_ok : wa{r}.all (Row1.ok inps {c[r]}) = true := by\n  unfold wa{r}; simp only [List.all_append, Bool.and_eq_true]\n  exact ' + ('⟨' + ', '.join(f'wd{r}_{i}_ok' for i in range(nw[r])) + '⟩' if nw[r] > 1 else f'wd{r}_0_ok') + '\n'
s += '''set_option maxRecDepth 100000 in
theorem cov2 : cov (fun _ _ => false) wtree.list wa2 [] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov1 : cov (fW inps prs [10] ztree1) wtree.list wa1 rst1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cov0 : cov (fW inps prs [57, 10] ztree0) wtree.list wa0 rst0 = true := by decide +kernel
'''
s += '''theorem all_drop {α : Type} {f : α → Bool} : ∀ (n : Nat) (l : List α), (∀ i, i < n → ((l.drop (100 * i)).take 100).all f = true) → l.length ≤ 100 * n → ∀ r ∈ l, f r = true := by
  intro n l h hl r hr
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hr
  refine List.all_eq_true.1 (h (j / 100) (by omega)) r ?_
  refine List.mem_of_getElem? (i := j % 100) ?_
  rw [List.getElem?_take, if_pos (Nat.mod_lt _ (by decide)), List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem hj, e]
/-- **표와 계산의 결론은 모두 참이다.** -/
theorem tabs : Tabs tRow tN tH inpZ pt5 wtree prs ztree1 ztree0 where
  hT := tab_ok
  hl := by decide +kernel
  hN := by decide +kernel
  hS := side_row
  out := by rw [xt_eq]; exact lay_out
  lib := by decide +kernel
  xL := by rw [inp_cod]; decide +kernel
  xnd := by decide +kernel
  xne := by decide +kernel
  w2 := by rw [inp_cod]; exact why_of _ cov2 wa2_ok rfl (fun _ _ h => nomatch h)
  w1 := by rw [inp_cod]; exact why_of _ cov1 wa1_ok rst1_ok (fun _ _ h => fW_ok (by decide) h)
  w0 := by rw [inp_cod]; exact why_of _ cov0 wa0_ok rst0_ok (fun _ _ h => fW_ok (by decide) h)
  z1 := by
    rw [inp_cod]; refine all_drop N1 _ (fun i hi => ?_) (by decide +kernel)
    match i, hi with
Z1
  z0 := by
    rw [inp_cod]; refine all_drop N0 _ (fun i hi => ?_) (by decide +kernel)
    match i, hi with
Z0
  l0 := by decide +kernel
/-- **`다` 를 쓰는 7자 풀이는 없다.** 걸음 제한은 없다. -/
theorem no_add {src : List Char} (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : ¬ Uses src .add := no_add_of tabs (by decide +kernel) h h7
end
end Aheui
#print axioms Aheui.no_add
'''
nz = {r: open(os.path.join(out, 'WrapTab.lean'), encoding='utf8').read().count(f'theorem zok{r}_') for r in (1, 0)}
for r in (1, 0):
    s = s.replace(f'N{r} _ (fun', f'{nz[r]} _ (fun').replace(f'Z{r}\n', ''.join(f'    | {i}, _ => exact zok{r}_{i}\n' for i in range(nz[r])))
p = os.path.join(out, 'LastTab.lean')
if not os.path.exists(p) or open(p, encoding='utf8').read() != s: open(p, 'w', encoding='utf8').write(s)
print(nw, nz)
