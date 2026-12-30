import Ends
import Early
import Frame
import WalkOk
/-! # 실제 `타` 7자 코드
  7자 코드의 꼴(`Frame`)에서 `Grid` 를 만들고, 빈 큐로 `상` 을 지난 뒤의 실행이 풀이일 수 없음을 보인다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

theorem mask_of (b : Nat → Bool) : ∃ m < 32, ∀ x < 5, m.testBit x = b x := by
  have key : ∀ b0 b1 b2 b3 b4 : Bool, ∃ m, m < 32 ∧ Nat.testBit m 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧ m.testBit 3 = b3 ∧ m.testBit 4 = b4 := by decide
  obtain ⟨m, h, h0, h1, h2, h3, h4⟩ := key (b 0) (b 1) (b 2) (b 3) (b 4)
  refine ⟨m, h, fun x hx => ?_⟩
  match x, hx with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

/-- 앞의 몇 글자를 더 읽은 뒤의 입력들 -/
def Fam.up {r0 : Nat} (F : Fam r0) (r : Nat) (h : r0 ≤ r) (h4 : r ≤ 4) : Fam r where
  small := h4
  lo := F.lo
  hlo := F.hlo
  e := F.e
  odd := F.odd
  I := F.I
  Good := F.Good
  read := fun x hx i hi => F.read x hx i (Nat.le_trans h hi)
  tail := fun x x' hx hx' i hi => F.tail x x' hx hx' i (Nat.le_trans h hi)
  first := F.first
  det := fun x x' T hx hx' hg hg' i hf hi => F.det x x' T hx hx' hg hg' i hf (Nat.le_trans h hi)

/-- 탐색이 말하는 것 (`walks_fin`). 글자 셋을 읽고 시작하는 일은 없다. -/
def Walked : Prop := ∀ m, m < 32 → ∀ rd, rd < 5 → rd ≠ 3 → ∀ W : World, W.Ok m → W.Fin m inp0 ⟨pos0 m, [], rd⟩

/-- **빈 큐로 시작한 실행은 풀이가 아니다.** -/
theorem empty_false (hW : Walked) (B : Shp .sub src) : ∀ d r0 (F : Fam r0) N k, r0 + d = 4 → r0 ≠ 3 → (k.s = 1 ∨ k.s = 2) → Run (rows src) F N k [] r0 → False := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r0 F N k hd h3r hs h
    obtain ⟨n, T, _, h1, h2⟩ := h F.lo on_lo
    obtain ⟨c, r, h3, _⟩ := F.first _ _ on_lo h2
    rcases empty_run B.ari B.okay n k _ T hs h1 with h | ⟨k', a, b, c⟩
    · rw [h] at h3; cases h3
    · obtain ⟨T1⟩ := B.tile
      obtain ⟨m, hm, hb⟩ := mask_of T1.fm
      let G : Grid (rows src) m := ⟨T1, hb, (k'.d.vert, k'.s == 2, k'.d.fw)⟩
      have R : Run (rows src) F N (T1.k ⟨false, false⟩ (G.ps (pos0 m))) ([] : List Dat) r0 := fun x hx => by
        obtain ⟨n, T, g1, g2, g3⟩ := h x hx
        obtain ⟨n', g4, g5⟩ := c _ _ _ g2
        obtain ⟨p1, p2⟩ := T1.lone _ _ _ _ 1 a (T1.name 1 (by decide))
        obtain ⟨q1, q2⟩ := T1.k_at ⟨false, false⟩ (v := k'.d.vert) (s := k'.s == 2) (d := k'.d.fw) (y := 1) (by decide) p1 p2
          (by cases k'.d <;> rfl) (by rcases b with e | e <;> rw [e] <;> rfl)
        have e : G.ps (pos0 m) = G.wd.at' 1 k'.d.vert (k'.s == 2) k'.d.fw := by
          unfold pos0 Wd.at'
          cases hb : m.testBit 1 with
          | true => obtain ⟨_, _, _, ht⟩ := G.ty_firm (by decide) hb; rw [ht]; rfl
          | false => obtain ⟨_, _, ht⟩ := G.ty_slide (by decide) hb; rw [ht]; show Ps.mk _ _ _ (true == k'.d.fw) = _; cases k'.d.fw <;> rfl
        exact ⟨n', T, by omega, by rw [e]; exact (veval_same q1 q2 ..).symm.trans g5, g3⟩
      have hA : G.At (pos0 m) (T1.k ⟨false, false⟩ (G.ps (pos0 m))) := by
        refine ⟨?_, rfl⟩
        unfold pos0
        cases hb : m.testBit 1 with
        | true => exact ⟨by decide, hb⟩
        | false => exact ⟨.inr ⟨rfl, hb⟩, by decide, hb, G.ln_self (.inr ⟨rfl, hb⟩)⟩
      have S : Tally r0 ⟨pos0 m, [], r0⟩ [] := by
        refine ⟨rfl, by simp, fun h => absurd rfl h, fun i => ⟨(fun h => by cases h), fun h => ?_⟩, fun _ => ?_, fun h => absurd rfl h, Nat.le_refl _⟩
        · have : i < r0 := h.2.2
          have := h.2.1; omega
        · show (pos0 m).cell = 1
          unfold pos0; cases m.testBit 1 <;> rfl
      obtain ⟨k2, rd, q1, q2, q3, q4⟩ := fin_false B.okay G S hA R (hW m hm r0 (by omega) h3r _ G.ok)
      exact ih (4 - rd) (by omega) rd (F.up rd (by omega) (by omega)) N k2 (by omega) (by omega) q1 q4

end Aheui
#print axioms Aheui.empty_false
