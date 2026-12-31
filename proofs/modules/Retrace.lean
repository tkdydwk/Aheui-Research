import Echo
import Event
/-! # 되짚기
  한 칸 걸음은 되돌릴 수 있다. 글자 X 를 떠나 아무 일도 하지 않는 글자만 지나 글자 A 에 한 칸 걸음으로 왔다고 하자.
  그러면 A 에서 온 쪽으로 되나가면 다시 A 로 오거나, X 에 거꾸로 이른다(`retrace`). 배치에 조건이 없다. -/
namespace Aheui

/-- 글자가 하나라도 있는 줄에서 한 칸 걸음으로 가면 글자를 만난다. -/
theorem hit_ex {L : Ln} {C : Nat → Prop} (hL : L.In C) {r} (hr : C r) (f p) : ∃ q, Hit L C 1 f p q := by
  classical
  have here : ∀ {f p}, C (L.go 1 f p) → ∃ q, Hit L C 1 f p q := fun h => ⟨_, .here h⟩
  have more : ∀ {f p}, ¬ C (L.go 1 f p) → (∃ q, Hit L C 1 f (L.go 1 f p) q) → ∃ q, Hit L C 1 f p q := fun h h' => by obtain ⟨q, h'⟩ := h'; exact ⟨q, .more h h'⟩
  cases f with
  | false =>
    have a1 : ∀ p, r < p → ∃ q, Hit L C 1 false p q := by
      intro p; induction p with
      | zero => intro h; omega
      | succ p ih =>
        intro h
        have e : L.go 1 false (p+1) = p := by simp [Ln.go]
        by_cases hc : C p
        · exact here (by rw [e]; exact hc)
        · exact more (by rw [e]; exact hc) (by rw [e]; exact ih (by have : r ≠ p := fun e => hc (e ▸ hr); omega))
    induction p with
    | zero =>
      have e : L.go 1 false 0 = L.hi := by simp [Ln.go]
      by_cases hc : C L.hi
      · exact here (by rw [e]; exact hc)
      · exact more (by rw [e]; exact hc) (by rw [e]; exact a1 _ (by have := hL.hi r hr; have : r ≠ L.hi := fun e => hc (e ▸ hr); omega))
    | succ p ih =>
      have e : L.go 1 false (p+1) = p := by simp [Ln.go]
      by_cases hc : C p
      · exact here (by rw [e]; exact hc)
      · exact more (by rw [e]; exact hc) (by rw [e]; exact ih)
  | true =>
    have a1 : ∀ n p, r = p + 1 + n → ∃ q, Hit L C 1 true p q := by
      intro n; induction n with
      | zero =>
        intro p h
        have e : L.go 1 true p = p + 1 := by have := hL.top r hr; simp [Ln.go]; omega
        exact here (by rw [e]; exact h ▸ hr)
      | succ n ih =>
        intro p h
        have e : L.go 1 true p = p + 1 := by have := hL.top r hr; simp [Ln.go]; omega
        by_cases hc : C (p+1)
        · exact here (by rw [e]; exact hc)
        · exact more (by rw [e]; exact hc) (by rw [e]; exact ih _ (by omega))
    have a2 : ∀ n p, L.B ≤ p + 1 + n → ∃ q, Hit L C 1 true p q := by
      intro n; induction n with
      | zero =>
        intro p h
        have e : L.go 1 true p = L.lo := by simp [Ln.go]; omega
        by_cases hc : C L.lo
        · exact here (by rw [e]; exact hc)
        · have := hL.lo r hr
          have : r ≠ L.lo := fun e => hc (e ▸ hr)
          exact more (by rw [e]; exact hc) (by rw [e]; exact a1 (r - (L.lo + 1)) _ (by omega))
      | succ n ih =>
        intro p h
        by_cases hb : L.B ≤ p + 1
        · exact ih p (by omega)
        · have e : L.go 1 true p = p + 1 := by simp [Ln.go]; omega
          by_cases hc : C (p+1)
          · exact here (by rw [e]; exact hc)
          · exact more (by rw [e]; exact hc) (by rw [e]; exact ih _ (by omega))
    exact a2 L.B p (by omega)

theorem hit_land {g : List (List Char)} {d s o p q} (h : Hit (lineOf g d.vert o) (onLine g d.vert o) s d.fw p q) : ∀ {r c}, (Ctl.mk r c d s).oth = o → (Ctl.mk r c d s).pos = p → ∃ y, Land g (leave g r c d s) y := by
  induction h with
  | @here p h =>
    intro r c h1 h2
    refine ⟨_, .here fun hb => hb ?_⟩
    unfold Ctl.oth at h1; unfold Ctl.pos at h2
    unfold leave; rw [adv_go]
    cases hv : d.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at h h1 h2 ⊢ <;> subst h1 <;> subst h2 <;> exact h
  | @more p q h _ ih =>
    intro r c h1 h2
    have hb : Blank g (leave g r c d s) := by
      unfold Ctl.oth at h1; unfold Ctl.pos at h2
      unfold Blank leave; rw [adv_go]
      cases hv : d.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at h h1 h2 ⊢ <;> subst h1 <;> subst h2 <;> exact h
    obtain ⟨y, hy⟩ := ih (r := (leave g r c d s).r) (c := (leave g r c d s).c) (by
      rw [← h1]; unfold leave Ctl.oth; rw [adv_go]; cases hv : d.vert <;> simp [hv]) (by
      rw [← h2]; unfold leave Ctl.pos; rw [adv_go]
      unfold Ctl.oth at h1
      cases hv : d.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at h1 ⊢ <;> subst h1 <;> rfl)
    exact ⟨y, .more hb (by rw [blank_next hb]; exact hy)⟩

/-- 글자 y 에 한 칸 걸음으로 왔으면, 되돌아가도 글자를 만난다. 그것은 떠난 글자이다. -/
theorem back_land {g : List (List Char)} {r c d y} (hX : Hg g r c) (h : Land g (leave g r c d 1) y) : Land g (leave g y.r y.c d.rev 1) ⟨r, c, d.rev, 1⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := land_hit h
  have ho : onLine g d.vert y.oth (Ctl.mk r c d 1).pos := by
    rw [← h3]; unfold onLine Ctl.oth Ctl.pos; cases hv : d.vert <;> simp <;> exact hX
  have vr : d.rev.vert = d.vert := Echo.rev_vert d
  obtain ⟨q, hq⟩ := hit_ex (line_in g d.vert y.oth) ho d.rev.fw y.pos
  rw [← vr] at hq
  obtain ⟨y', hy'⟩ := hit_land hq (r := y.r) (c := y.c) (by unfold Ctl.oth; rw [vr, h1]) (by unfold Ctl.pos; rw [vr, h1])
  have := Echo.back hX h hy'
  subst this; exact hy'

namespace Wall
open Echo (rev_vert rev_rev)
variable {g : List (List Char)}

theorem Clean.trans {a b c} (h : Clean g a b) (h' : Clean g b c) : Clean g a c := by
  induction h with
  | z => exact h'
  | s i _ ih => exact .s i (ih h')
theorem land_clean {x y} (h : Land g x y) : Clean g x y := by
  induction h with
  | here _ => exact .z
  | more hb _ ih => exact .s (.inl (blank_fetch hb)) ih

/-- 한 칸 걸음으로 온 글자 A 와, 온 쪽으로 되나간 자리 -/
def Gt (g : List (List Char)) (A out : Ctl) : Prop := A.s = 1 ∧ Hg g A.r A.c ∧ out = leave g A.r A.c A.d.rev 1

theorem retrace_walk {T : Ctl → Prop} {x A} (h : Clean g x A) (hA : Hg g A.r A.c) (h1 : A.s = 1) (hT : T A) : ∀ R C, Hg g R C → (∀ y, Land g x y → Land g (leave g R C x.d x.s) y) →
    (x.s = 1 → ∃ t, T t ∧ Clean g ⟨R, C, x.d.rev, 1⟩ t) → ∃ t, T t ∧ Clean g (leave g A.r A.c A.d.rev 1) t := by
  induction h with
  | @z x =>
    intro R C hR hL hO
    obtain ⟨t, t1, t2⟩ := hO h1
    have := hL x (.here fun h => h hA); rw [h1] at this
    exact ⟨t, t1, (land_clean (back_land hR this)).trans t2⟩
  | @s x A i h ih =>
    intro R C hR hL hO
    by_cases hB : Blank g x
    · have e := blank_next hB
      exact ih hA h1 hT R C hR (fun y hy => by have := hL y (.more hB hy); rw [e]; exact this) (fun h => by rw [e] at h ⊢; exact hO h)
    · obtain ⟨ch, e1, e2⟩ := Classical.not_not.1 hB
      have e := next_leave e1 true
      simp only [if_true] at e
      refine ih hA h1 hT x.r x.c ⟨ch, e1, e2⟩ (fun y hy => by rw [e] at hy ⊢; exact hy) (fun hs => ?_)
      -- 글자 x 에 거꾸로 들어간다
      have i' : ∀ d' s', Idle g ⟨x.r, x.c, d', s'⟩ := fun _ _ => i
      have en := next_leave (g := g) (k := ⟨x.r, x.c, (next g x true).d.rev, 1⟩) e1 true
      simp only [if_true] at en
      rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨s, hS⟩
      · exact ⟨A, hT, .s (i' _ _) (by rw [en, hF, ← hF x.d x.s, ← e]; exact h)⟩
      · have hd : (next g x true).d = if s x.d.vert then x.d.rev else x.d := by rw [e, hS]; rfl
        have hs1 : x.s = 1 := by rw [e, hS] at hs; exact hs
        obtain ⟨t, t1, t2⟩ := hO hs1
        have ed : (turn ch (next g x true).d.rev 1) = (x.d.rev, 1) := by
          rw [hS, hd]; cases hh : s x.d.vert <;> simp [rev_vert, rev_rev, hh]
        have := hL x (.here hB); rw [hs1] at this
        exact ⟨t, t1, .s (i' _ _) (by rw [en, ed]; exact (land_clean (back_land hR this)).trans t2)⟩

/-- **되짚기.** (r, c) 의 글자를 떠나 아무 일도 하지 않는 글자만 지나 A 에 왔다. A 에서 되나가면 A 로 다시 오거나, (r, c) 에 거꾸로 이른다. -/
theorem retrace {r c d s A u} (hX : Hg g r c) (h : Clean g (leave g r c d s) A) (G : Gt g A u) : Clean g u A ∨ (s = 1 ∧ Clean g u ⟨r, c, d.rev, 1⟩) := by
  obtain ⟨h1, h2, rfl⟩ := G
  obtain ⟨t, t1, t2⟩ := retrace_walk (T := fun t => t = A ∨ (s = 1 ∧ t = ⟨r, c, d.rev, 1⟩)) h h2 h1 (.inl rfl) r c hX (fun y hy => hy) fun hs => ⟨_, .inr ⟨hs, rfl⟩, .z⟩
  rcases t1 with rfl | ⟨a, rfl⟩
  · exact .inl t2
  · exact .inr ⟨a, t2⟩

end Wall
end Aheui
#print axioms Aheui.Wall.retrace
