import Table
import Lean
/-! # 찾아보기 나무
  탐색이 찾은 되풀이(앞부분과 전체를 수 하나씩으로 적은 것)가 표에 있는지 커널이 빨리 찾게 한다. -/
namespace Aheui

/-- u 와 w 의 쌍을 w, u 의 순서로 놓은 나무 -/
inductive Tr where
  | n
  | c (u w : Nat) (a b : Tr)
noncomputable def Tr.has (t : Tr) (u w : Nat) : Bool :=
  Tr.rec (motive := fun _ => Bool) false (fun u' w' _ _ a b => bif' (Nat.beq w w') (bif' (Nat.beq u u') true (bif' (Nat.ble u u') a b)) (bif' (Nat.ble w w') a b)) t
def Tr.list : Tr → List (Nat × Nat)
  | .n => []
  | .c u w a b => a.list ++ (u, w) :: b.list
theorem Tr.has_mem {t : Tr} {u w} (h : t.has u w = true) : (u, w) ∈ t.list := by
  induction t with
  | n => cases h
  | c u' w' a b iha ihb =>
    have h : (bif' (Nat.beq w w') (bif' (Nat.beq u u') true (bif' (Nat.ble u u') (a.has u w) (b.has u w))) (bif' (Nat.ble w w') (a.has u w) (b.has u w))) = true := h
    have go : ∀ z : Bool, (bif' z (a.has u w) (b.has u w)) = true → (u, w) ∈ (Tr.c u' w' a b).list := fun z h => by
      cases z with
      | true => exact List.mem_append_left _ (iha h)
      | false => exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihb h))
    cases e1 : Nat.beq w w' with
    | false => rw [e1] at h; exact go _ h
    | true =>
      rw [e1] at h
      cases e2 : Nat.beq u u' with
      | false => rw [e2] at h; exact go _ h
      | true => rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2]; exact List.mem_append_right _ (List.mem_cons_self ..)

section
open Lean Elab Term Meta
def readNums (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?
/-- 정렬된 `u w` 목록에서 나무를 만든다 -/
partial def mkTr (a : Array (Nat × Nat)) (i j : Nat) : Expr :=
  if i ≥ j then Lean.mkConst ``Tr.n else
    let m := (i + j) / 2
    mkApp4 (Lean.mkConst ``Tr.c) (mkRawNatLit a[m]!.1) (mkRawNatLit a[m]!.2) (mkTr a i m) (mkTr a (m+1) j)
elab "tree_tab% " s:str : term => do
  let a := ((s.getString.splitOn ";").filterMap fun ln => match readNums ln with | [u, w] => some (u, w) | _ => none).toArray
  return mkTr a 0 a.size
end
end Aheui
#print axioms Aheui.Tr.has_mem
