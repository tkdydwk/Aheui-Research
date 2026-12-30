import Cert
import Tree
/-! # 증명서의 표
  탐색에서 나오는 되풀이마다 증명서를 하나씩 적은 표이다. 앞부분 u 와 u ++ v 를 수 하나씩으로 적는다(`cde`).
  표는 `genwords.py` 가 만들지만 믿지 않아도 된다. 증명서마다 커널이 확인한다. -/
namespace Aheui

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

end Aheui
