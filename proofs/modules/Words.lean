import Cert
import Tree
import Lean
/-! # 증명서의 표
  탐색에서 나오는 되풀이마다 증명서를 하나씩 적은 표이다. 앞부분 u 와 u ++ v 를 수 하나씩으로 적는다(`cde`).
  표는 `genwords.py` 가 만들지만 믿지 않아도 된다. 증명서마다 커널이 확인한다. -/
namespace Aheui

/-- 수를 명령열로 -/
def dcdF : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n+1, h, acc => bif Nat.beq h 0 then acc else dcdF n (h / 8) ((h % 8 - 1) :: acc)
def dcd (h : Nat) : List Nat := dcdF 60 h []

theorem hK_big {c h} (hc : 4 ≤ c) : hK c h = h := by unfold hK; rw [Nat.ble_eq_true_of_le hc]
theorem hK_small {c h} (hc : c < 4) : hK c h = 8 * h + (c + 1) := by
  unfold hK
  have : Nat.ble 4 c = false := by cases e : Nat.ble 4 c with | false => rfl | true => have := Nat.le_of_ble_eq_true e; omega
  rw [this]; rfl

theorem dcdF_cde : ∀ (r : List Nat) (n : Nat) (acc : List Nat), r.length ≤ n → dcdF n (cde r.reverse) acc = str r.reverse ++ acc := by
  intro r; induction r with
  | nil => intro n acc _; cases n <;> rfl
  | cons c r ih =>
    intro n acc h
    rw [List.reverse_cons, cde_snoc, str_app]
    by_cases hc : 4 ≤ c
    · rw [hK_big hc, ih n acc (by simp at h; omega), str_cons, if_pos hc]
      show _ = _ ++ [] ++ acc
      rw [List.append_nil]
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
      rw [hK_small (by omega)]
      unfold dcdF
      have e1 : Nat.beq (8 * cde r.reverse + (c + 1)) 0 = false := rfl
      rw [e1, cond_false, show (8 * cde r.reverse + (c + 1)) / 8 = cde r.reverse by omega, show (8 * cde r.reverse + (c + 1)) % 8 - 1 = c by omega,
        ih n _ (by simp at h; omega), str_cons, if_neg hc]
      show _ = _ ++ [c] ++ acc
      rw [List.append_assoc]; rfl
theorem dcd_cde {l : List Nat} (h : l.length ≤ 60) : dcd (cde l) = str l := by
  have := dcdF_cde l.reverse 60 [] (by simpa using h)
  simpa [dcd] using this

/-- 표의 한 줄: u, u ++ v, 증명서 -/
abbrev Row1 := Nat × Nat × Crt
def Row1.ok (L : List (List Nat)) (c : List Nat) (r : Row1) : Bool :=
  let u := dcd r.1; r.2.2.chk L c u ((dcd r.2.1).drop u.length)

section
open Lean Elab Term Meta
/-- 글로 적은 표를 읽는다: 줄마다 `u w l a b m k`, `u w d a b j h o M r`, `u w o a j` -/
elab "row_tab% " s:str : term => do
  let lit := mkRawNatLit
  let ty ← elabType (← `(Nat × Nat × Crt))
  let nat := Lean.mkConst ``Nat; let crt := Lean.mkConst ``Crt
  let pr := mkApp2 (Lean.mkConst ``Prod [levelZero, levelZero]) nat crt
  let mut l := mkApp (Lean.mkConst ``List.nil [levelZero]) ty
  for ln in (s.getString.splitOn ";").reverse do
    let w := (ln.splitOn " ").toArray
    if w.size < 4 then continue
    let a := w.map fun x => x.toNat!
    let cr := match w[2]! with
      | "0" => mkApp4 (Lean.mkConst ``Crt.lose) (lit a[3]!) (lit a[4]!) (lit a[5]!) (lit a[6]!)
      | "1" => mkAppN (Lean.mkConst ``Crt.dbl) #[lit a[3]!, lit a[4]!, lit a[5]!, lit a[6]!, if a[7]! == 1 then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false, lit a[8]!, lit a[9]!]
      | _ => mkApp2 (Lean.mkConst ``Crt.odd) (lit a[3]!) (lit a[4]!)
    let e := mkApp4 (Lean.mkConst ``Prod.mk [levelZero, levelZero]) nat pr (lit a[0]!) (mkApp4 (Lean.mkConst ``Prod.mk [levelZero, levelZero]) nat crt (lit a[1]!) cr)
    l := mkApp3 (Lean.mkConst ``List.cons [levelZero]) ty e l
  return l
end

/-- 나무에 있는 되풀이마다 c 로 시작하는 입력의 증명서가 있다 -/
def AllCrt (t : Tr) (L : List (List Nat)) (c : List Nat) (P : Nat → Nat → Prop) : Prop := ∀ u w, (u, w) ∈ t.list → P u w ∨ ∃ cr : Crt, cr.chk L c (dcd u) ((dcd w).drop (dcd u).length) = true

end Aheui
