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

theorem name_opB {o x} (h : nameOf o = some x) : x < 5 ∧ o = opB .sub x := by
  rcases nameOf_op h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> exact ⟨by decide, e⟩
theorem opB_name : ∀ x < 5, nameOf (opB .sub x) = some x := by decide

/-- 코드에서 온 배치. 밯 에 처음 온 비행 T0 만 비워 둔다. -/
theorem board_grid (B : Shp .sub src) : ∃ m < 32, ∀ T0 : Trip, (T0.s = 1 ∨ T0.s = 2) → lineName (rows src) T0.v T0.o T0.e = some 1 →
    ∃ G : Grid (rows src) m, G.T0 = T0 := by
  obtain ⟨r, c, ch, d, s, b, fm, h1, h2, h3, h4, h5, h6⟩ := B.frame (N := nameOf) (fun _ _ => name_opB) opB_name
  obtain ⟨m, hm, hb⟩ := mask_of fm
  exact ⟨m, hm, fun T0 e1 e2 => ⟨⟨h1, r, c, ch, d, s, b, T0, h2, h3, fun x hx h => h4 x hx ((hb x hx).symm.trans h), fun x hx h => h5 x hx ((hb x hx).symm.trans h), e1, e2, h6⟩, rfl⟩⟩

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
    · have a : nameAt (rows src) k'.r k'.c = some 1 := by
        obtain ⟨ch, e1, e2⟩ := hasop_fetch (by decide) a
        have e1 : cellAt (rows src) k'.r k'.c = some ch := e1
        unfold nameAt; rw [e1]; simp only; rw [e2]; rfl
      obtain ⟨m, hm, hG⟩ := board_grid B
      obtain ⟨G, hT⟩ := hG (tripOf k' k'.d k'.s) b ((lineName_pos (rows src) k').trans a)
      have R : Run (rows src) F N k' ([] : List Dat) r0 := fun x hx => by
        obtain ⟨n, T, g1, g2, g3⟩ := h x hx
        obtain ⟨n', g4, g5⟩ := c _ _ _ g2
        exact ⟨n', T, by omega, g5, g3⟩
      obtain ⟨p1, p2, p3⟩ := G.named a
      have hA : G.At (pos0 m) k' := by
        unfold pos0
        cases hb : m.testBit 1 with
        | true => exact ⟨p1, hb, p2, p3⟩
        | false =>
          refine ⟨.inr ⟨rfl, hb⟩, p1, hb, p2, p3, ?_⟩
          have : G.trip 5 = tripOf k' k'.d k'.s := (if_pos rfl).trans hT
          rw [this]; exact ⟨rfl, rfl, rfl, by show (k'.d.fw == k'.d.fw) = true; simp⟩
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
