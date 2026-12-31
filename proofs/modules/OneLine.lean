import Judge
import JudgeR
import JudgeP
/-! # `ㅃ` 이 한 칸이고 한 축으로만 나가면 풀이가 없다
  `ㅃ` 을 지나 나가는 길은 방향 둘과 걸음 둘로 많아야 넷이다. 넷일 때를 `judge` 로 끝낸다. -/
namespace Aheui.Wall.Judge
variable {g : List (List Char)} {r c : Nat} {ch : Char} {v : Bool} {w : Bool → Bool}

theorem reach_s {k} (h : Reach g k) : k.s = 1 ∨ k.s = 2 := by
  induction h with
  | st => exact .inl rfl
  | @go k f _ _ ih =>
    cases hc : cellAt g k.r k.c with
    | none => unfold next; rw [hc]; exact ih
    | some ch =>
      rw [next_leave hc]
      rcases vowel ch with ⟨d, s, hs, hF⟩ | ⟨w, hS⟩
      · show (turn ch k.d k.s).2 = 1 ∨ _; rw [hF]; exact hs
      · show (turn ch k.d k.s).2 = 1 ∨ _; rw [hS]; exact ih

/-- 축 v 의 두 방향 -/
def dr (v : Bool) (f : Nat) : Dir := if v then (if f % 2 = 0 then .up else .down) else if f % 2 = 0 then .left else .right
def xq (g : List (List Char)) (r c : Nat) (v : Bool) (f : Nat) : Ctl := leave g r c (dr v f) (if f < 2 then 1 else 2)
theorem xq_inj {f f'} (hf : f < 4) (hf' : f' < 4) (h : xq g r c v f = xq g r c v f') : f = f' := by
  have h1 : dr v f = dr v f' := congrArg Ctl.d h
  have h2 : (if f < 2 then 1 else 2) = (if f' < 2 then 1 else 2 : Nat) := congrArg Ctl.s h
  have a : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  have b : f' = 0 ∨ f' = 1 ∨ f' = 2 ∨ f' = 3 := by omega
  revert h1 h2
  rcases a with rfl | rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl | rfl <;> cases v <;> decide
theorem xq_ex {d s} (hd : d.vert = v) (hs : s = 1 ∨ s = 2) : ∃ f, f < 4 ∧ leave g r c d s = xq g r c v f := by
  have : ∃ f, f < 4 ∧ d = dr v f ∧ s = if f < 2 then 1 else 2 := by
    subst hd
    rcases hs with rfl | rfl <;> cases d <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
  obtain ⟨f, h1, h2, h3⟩ := this
  exact ⟨f, h1, by unfold xq; rw [← h2, ← h3]⟩

/-- 살아 있는 채로 `ㅃ` 을 지나 나가는 방향은 축 v 이다. -/
def Ax (g : List (List Char)) (v : Bool) : Prop := ∀ k c j m z, Wall.S g c (next g k true) j m z → fetch g k = .dup → (next g k true).d.vert = v

theorem nx_slide (hch : cellAt g r c = some ch) (hS : Slide ch w) (d s) : next g ⟨r, c, d, s⟩ true = leave g r c (if w d.vert then d.rev else d) s := by
  have := next_leave (g := g) (k := ⟨r, c, d, s⟩) hch true
  simp only [if_true] at this; rw [this, hS]
theorem dr_vert (f) : (dr v f).vert = v := by unfold dr; cases v <;> by_cases h : f % 2 = 0 <;> simp [h, Dir.vert]
theorem dr_op {f f'} (h : f' % 2 = 1 - f % 2) : (dr v f).rev = dr v f' := by
  unfold dr; have : f % 2 = 0 ∨ f % 2 = 1 := by omega
  rcases this with a | a <;> rw [a] at h <;> rw [a, h] <;> cases v <;> rfl

theorem env_ok {gd op : List (Nat × Nat)} (h1 : ∀ k, fetch g k = .dup → k.r = r ∧ k.c = c) (hd : fetch g ⟨r, c, .up, 1⟩ = .dup) (hch : cellAt g r c = some ch) (hh : isHangul ch = true) (hS : Slide ch w) (hA : Ax g v)
    (e : (w v = false ∧ gd = [(0, 1), (1, 0)] ∧ op = [(0, 1), (1, 0)]) ∨ (w v = true ∧ gd = [(0, 0), (1, 1)] ∧ op = [(0, 0), (1, 1)])) :
    EnvS g ⟨4, gd, op⟩ (xq g r c v) := by
  have hg : Hg g r c := ⟨ch, hch, hh⟩
  have hf : ∀ d s, fetch g ⟨r, c, d, s⟩ = .dup := fun d s => hd
  -- 출구 f 로 나가는 명령
  have back : ∀ A f, f < 4 → fetch g A = .dup → next g A true = xq g r c v f → A = ⟨r, c, if w v then (dr v f).rev else dr v f, if f < 2 then 1 else 2⟩ := by
    intro A f _ hA hx
    obtain ⟨a1, a2⟩ := h1 A hA
    obtain ⟨r', c', d, s⟩ := A
    simp only at a1 a2; subst a1; subst a2
    rw [nx_slide hch hS] at hx
    have q1 : (if w d.vert then d.rev else d) = dr v f := congrArg Ctl.d hx
    have q2 : s = if f < 2 then 1 else 2 := congrArg Ctl.s hx
    have q3 : d.vert = v := by
      rw [← dr_vert (v := v) f, ← q1]; split
      · exact Echo.rev_vert _ |>.symm
      · rfl
    rw [q3] at q1; rw [← q1, ← q2]
    cases w v <;> simp [Echo.rev_rev]
  constructor
  · exact fun f f' a b h => xq_inj a b h
  · intro k c' j m z hs hk
    have hr := hs.r
    obtain ⟨a1, a2⟩ := h1 k hk
    have hv := hA _ _ _ _ _ hs hk
    obtain ⟨r', c', d, s⟩ := k
    simp only at a1 a2; subst a1; subst a2
    rw [nx_slide hch hS] at hv hr ⊢
    exact xq_ex hv (reach_s hr)
  · intro f u hu
    have hfu : f < 2 ∧ u < 2 ∧ (if w v then u = f else u = 1 - f) := by
      rcases e with ⟨hw, rfl, _⟩ | ⟨hw, rfl, _⟩ <;> rw [hw] <;> have := look_mem hu <;> simp at this <;> rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    obtain ⟨a, b, c1⟩ := hfu
    refine ⟨by show u < 4; omega, ⟨r, c, if w v then (dr v f).rev else dr v f, 1⟩, ⟨rfl, hg, ?_⟩, fun A' h2 h3 => ?_⟩
    · unfold xq; rw [if_pos b]
      cases hw : w v <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at c1 ⊢
      · rw [dr_op (f' := u) (by omega)]
      · rw [Echo.rev_rev, c1]
    · rw [back A' f (by omega) h2 h3, if_pos a]
  · intro f hf4
    refine ⟨r, c, dr v f, _, hg, rfl, fun hs => ?_⟩
    have a : f < 2 := by
      by_cases h : f < 2
      · exact h
      · rw [if_neg h] at hs; cases hs
    refine ⟨if w v then f else 1 - f, ?_, ?_, hf _ _, ?_⟩
    · have : f = 0 ∨ f = 1 := by omega
      rcases e with ⟨hw, _, rfl⟩ | ⟨hw, _, rfl⟩ <;> rw [hw] <;> rcases this with rfl | rfl <;> rfl
    · show _ < 4; split <;> omega
    · rw [nx_slide hch hS, Echo.rev_vert, dr_vert]
      unfold xq
      cases hw : w v <;> simp only [if_true, if_false, Bool.false_eq_true]
      · rw [dr_op (f' := 1 - f) (by omega), if_pos (by omega)]
      · rw [Echo.rev_rev, if_pos a]

variable {src : List Char}

/-- **산술이 `타` 뿐이고, `ㅃ` 이 한 칸이며 살아 있는 채로는 한 축으로만 나가면 풀이가 없다.** `ㅊ` 의 수와 모음, `ㅃ` 의 모음, 배치에 조건이 없고, 한글은 2^20 자까지 된다. -/
theorem no_line (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (h1 : ∀ k, fetch (rows src) k = .dup → k.r = r ∧ k.c = c) (hA : Ax (rows src) v) : False := by
  have go : (∀ w k t, Wk (rows src) w k t → t ≤ 2) → False := fun H => no_room h hc hok (room_of_walk (G := 2) fun n k t _ w => H n k t w) (by decide)
  by_cases hd : fetch (rows src) ⟨r, c, .up, 1⟩ = .dup
  · obtain ⟨ch, hch, hh⟩ := hg_op (g := rows src) (k := ⟨r, c, .up, 1⟩) (by rw [hd]; decide)
    rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨w, hS⟩
    · exact no_dup_dir h hc hok h1 hch hF
    · cases hw : w v
      · exact go (judge_ok (G := 2) (env_ok h1 hd hch hh hS hA (.inl ⟨hw, rfl, rfl⟩)) kP)
      · exact go (judge_ok (G := 2) (env_ok h1 hd hch hh hS hA (.inr ⟨hw, rfl, rfl⟩)) kR)
  · refine no_two (a := start) (b' := start) h hc hok fun k _ hk _ => absurd ?_ hd
    obtain ⟨rfl, rfl⟩ := h1 k hk
    exact hk

end Aheui.Wall.Judge
#print axioms Aheui.Wall.Judge.no_line
