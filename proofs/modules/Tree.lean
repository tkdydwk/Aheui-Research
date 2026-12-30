import Table
import CertFn
/-! # 찾아보기 나무
  탐색이 찾은 되풀이(앞부분과 전체를 수 하나씩으로 적은 것)가 표에 있는지 커널이 빨리 찾게 한다. -/
namespace Aheui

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

end Aheui
#print axioms Aheui.Tr.has_mem
