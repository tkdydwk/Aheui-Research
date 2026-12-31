import Retrace
/-! # 축을 두 번 바꾸려면 방향 모음이 여섯 필요하다
  방향 없는 `ㅃ` 한 칸에서 축 v 로 나와 다른 축으로 다시 들어가려면, 줄을 바꾸는 방향 모음이 서로 다른 세 칸에 있어야 한다(`turn3`).
  거기서 다시 축 v 로 들어가려면 또 세 칸이 필요하고, 이 여섯 칸은 모두 다르다(`six`). `ㅃ` `ㅎ` `맣` 을 더하면 한글이 9자 이상이다.
  `맣` 을 지나지 않는 길만 본다. -/
namespace Aheui.Wall
open Aheui.Echo
variable {g : List (List Char)}

/-- 찍지 않고 끝나지 않는 길 -/
inductive Cp (g : List (List Char)) : Ctl → Ctl → Prop where
  | z {k} : Cp g k k
  | s {k k'} f : Cp g k k' → fetch g k' ≠ .printChr → fetch g k' ≠ .halt → Cp g k (next g k' f)
theorem Cp.trans {a b c} (h : Cp g a b) (h' : Cp g b c) : Cp g a c := by
  induction h' with
  | z => exact h
  | s f _ a b ih => exact .s f ih a b

/-- 줄 번호와 줄 안의 자리. v 이면 세로줄이다. -/
def ln (v : Bool) (p : Nat × Nat) : Nat := if v then p.2 else p.1
def ps (v : Bool) (p : Nat × Nat) : Nat := if v then p.1 else p.2
theorem ln_not {v p} : ln (!v) p = ps v p := by cases v <;> rfl
theorem ps_not {v p} : ps (!v) p = ln v p := by cases v <;> rfl
def _root_.Aheui.Ctl.p (k : Ctl) : Nat × Nat := (k.r, k.c)

/-- 칸 p 의 글자는 축 v 로 내보내는 방향 모음이고, `ㅃ` `ㅎ` `맣` 이 아니다. -/
def Tn (g : List (List Char)) (v : Bool) (p : Nat × Nat) : Prop := ∃ ch d s, cellAt g p.1 p.2 = some ch ∧ (∀ d' s', turn ch d' s' = (d, s)) ∧ d.vert = v ∧ opOf ch ≠ .dup ∧ opOf ch ≠ .halt ∧ opOf ch ≠ .printChr

/-- 한 걸음에 축이 그대로이거나 방향 모음을 지난다. 줄은 새 축을 따라 그대로이다. -/
theorem mv {k f} (h1 : fetch g k ≠ .printChr) (h2 : fetch g k ≠ .halt) (h3 : fetch g k ≠ .dup) :
    ln (next g k f).d.vert (next g k f).p = ln (next g k f).d.vert k.p ∧ ((next g k f).d.vert = k.d.vert ∨ Tn g (next g k f).d.vert k.p) := by
  have adv : ∀ d s, ln d.vert (Ctl.p (leave g k.r k.c d s)) = ln d.vert k.p := by intro d s; cases d <;> rfl
  cases hc : cellAt g k.r k.c with
  | none =>
    have e : next g k f = leave g k.r k.c (if f then k.d else k.d.rev) k.s := by unfold next leave; rw [hc]
    rw [e]; exact ⟨adv _ _, .inl (by show Dir.vert (if f then _ else _) = _; cases f; exact rev_vert _; rfl)⟩
  | some ch =>
    rw [next_leave hc]
    have hf : fetch g k = opOf ch := by unfold fetch; rw [hc]
    rw [hf] at h1 h2 h3
    refine ⟨adv _ _, ?_⟩
    rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨w, hS⟩
    · right; rw [hF]; refine ⟨ch, d, s, hc, hF, ?_, h3, h2, h1⟩
      show _ = Dir.vert (if f then _ else _); cases f
      · exact (rev_vert _).symm
      · rfl
    · left; rw [hS]; show Dir.vert (if f then _ else _) = _
      cases f <;> cases w k.d.vert <;> simp [rev_vert]

/-- 축 v 로 나와 다른 축으로 들어오는 길에 있는 세 칸. q 는 `ㅃ` 의 칸이다. -/
structure T3 (g : List (List Char)) (v : Bool) (q : Nat × Nat) : Prop where
  x : ∃ p, Tn g (!v) p ∧ ln v p = ln v q ∧ ps v p ≠ ps v q
  y : ∃ p, Tn g v p ∧ ln v p ≠ ln v q ∧ ps v p ≠ ps v q
  z : ∃ p, Tn g (!v) p ∧ ln v p ≠ ln v q ∧ ps v p = ps v q

/-- 길 위에서 지키는 것 -/
def J (g : List (List Char)) (v : Bool) (q : Nat × Nat) (k : Ctl) : Prop :=
  (k.d.vert = v ∧ (ln v k.p = ln v q ∨ (∃ p, Tn g (!v) p ∧ ln v p = ln v q ∧ ps v p ≠ ps v q) ∧ ∃ p, Tn g v p ∧ ln v p ≠ ln v q ∧ ps v p ≠ ps v q)) ∨
  (k.d.vert = !v ∧ (ps v k.p ≠ ps v q ∧ (∃ p, Tn g (!v) p ∧ ln v p = ln v q ∧ ps v p ≠ ps v q) ∨ T3 g v q))

/-- `ㅃ` 은 한 칸 q 이고 모음에 방향이 없다. -/
structure Lone (g : List (List Char)) (q : Nat × Nat) : Prop where
  u : ∀ k, fetch g k = .dup → k.p = q
  d : fetch g ⟨q.1, q.2, .up, 1⟩ = .dup
  s : ∃ ch w, cellAt g q.1 q.2 = some ch ∧ Slide ch w
theorem pt_eq {v : Bool} {p q : Nat × Nat} (h1 : ln v p = ln v q) (h2 : ps v p = ps v q) : p = q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; cases v <;> simp [ln, ps] at h1 h2 <;> simp [h1, h2]
theorem Lone.at (L : Lone g q) {k} (h : k.p = q) : fetch g k = .dup := by subst h; exact L.d
/-- `ㅃ` 은 축을 바꾸지 않는다. -/
theorem Lone.vert (L : Lone g q) {k} (h : fetch g k = .dup) (f) : (next g k f).d.vert = k.d.vert := by
  obtain ⟨ch, w, a, b⟩ := L.s
  have e := L.u k h; subst e
  rw [next_leave (k := k) a, b]; show Dir.vert (if f then _ else _) = _
  cases f <;> cases w k.d.vert <;> simp [rev_vert]
theorem Lone.ln (L : Lone g q) {k} (h : fetch g k = .dup) (f) : ln (next g k f).d.vert (next g k f).p = ln (next g k f).d.vert q := by
  obtain ⟨ch, w, a, b⟩ := L.s
  have e := L.u k h; subst e
  rw [next_leave (k := k) a]
  generalize (if f then (turn ch k.d k.s).1 else (turn ch k.d k.s).1.rev) = d
  cases d <;> rfl

theorem J.step (L : Lone g q) {k f} (h : J g v q k) (h1 : fetch g k ≠ .printChr) (h2 : fetch g k ≠ .halt) : J g v q (next g k f) := by
  by_cases hd : fetch g k = .dup
  · have a := L.vert hd f; have b := L.ln hd f
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3] at a; rw [a] at b; exact .inl ⟨a, .inl b⟩
    · rw [h3] at a
      refine .inr ⟨a, .inr (h4.resolve_left fun h => h.1 ?_)⟩
      rw [L.u k hd]
  obtain ⟨m1, m2⟩ := mv (f := f) h1 h2 hd
  have hq : k.p ≠ q := fun e => hd (L.at e)
  by_cases hv : (next g k f).d.vert = v
  · rw [hv] at m1 m2
    refine .inl ⟨hv, ?_⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases h4 with h4 | h4
      · exact .inl (m1.trans h4)
      · exact .inr h4
    · have t : Tn g v k.p := m2.resolve_left (by rw [h3]; cases v <;> decide)
      rcases h4 with ⟨h4, h5⟩ | h4
      · by_cases hl : ln v k.p = ln v q
        · exact .inl (m1.trans hl)
        · exact .inr ⟨h5, _, t, hl, h4⟩
      · exact .inr ⟨h4.x, h4.y⟩
  · have hv : (next g k f).d.vert = !v := by revert hv; cases (next g k f).d.vert <;> cases v <;> decide
    rw [hv] at m1 m2; rw [ln_not, ln_not] at m1
    refine .inr ⟨hv, ?_⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · have t : Tn g (!v) k.p := m2.resolve_left (by rw [h3]; cases v <;> decide)
      by_cases hp : ps v k.p = ps v q
      · have hl : ln v k.p ≠ ln v q := fun e => hq (pt_eq e hp)
        rcases h4 with h4 | ⟨h4, h5⟩
        · exact absurd h4 hl
        · exact .inr ⟨h4, h5, _, t, hl, hp⟩
      · rcases h4 with h4 | ⟨h4, h5⟩
        · exact .inl ⟨by rw [m1]; exact hp, _, t, h4, hp⟩
        · exact .inl ⟨by rw [m1]; exact hp, h4⟩
    · rcases h4 with ⟨h4, h5⟩ | h4
      · exact .inl ⟨by rw [m1]; exact h4, h5⟩
      · exact .inr h4

/-- **축을 바꾸려면 세 칸이 필요하다.** -/
theorem turn3 (L : Lone g q) {k k' f} (h : fetch g k = .dup) (hp : Cp g (next g k f) k') (h' : fetch g k' = .dup) (hv : k'.d.vert = !(next g k f).d.vert) : T3 g (next g k f).d.vert q := by
  have j : J g (next g k f).d.vert q k' := by
    generalize hx : next g k f = x at hp
    have j0 : J g x.d.vert q x := by rw [← hx]; exact .inl ⟨rfl, .inl (L.ln h f)⟩
    clear hv h'
    induction hp with
    | z => exact j0
    | s f _ a b ih => exact ih.step L a b
  rcases j with ⟨a, _⟩ | ⟨_, b⟩
  · exact absurd (hv.symm.trans a) (by cases (next g k f).d.vert <;> decide)
  · refine b.resolve_left fun b => b.1 ?_
    rw [L.u k' h']

theorem Tn.ne {v p p'} (h : Tn g v p) (h' : Tn g (!v) p') : p ≠ p' := by
  rintro rfl
  obtain ⟨ch, d, s, a, b, c, _⟩ := h; obtain ⟨ch', d', s', a', b', c', _⟩ := h'
  rw [a] at a'; cases a'
  have := (b .up 1).symm.trans (b' .up 1); cases this
  rw [c] at c'; revert c'; cases v <;> decide
theorem Tn.op {v p} (h : Tn g v p) : ∃ ch, cellAt g p.1 p.2 = some ch ∧ isHangul ch = true ∧ opOf ch ≠ .dup ∧ opOf ch ≠ .halt ∧ opOf ch ≠ .printChr := by
  obtain ⟨ch, d, s, a, b, _, c⟩ := h
  refine ⟨ch, a, ?_, c⟩
  cases hh : isHangul ch with
  | true => rfl
  | false =>
    have e : ∀ d s, turn ch d s = (d, s) := fun d s => if_neg (by rw [hh]; decide)
    have h1 := (e .up 1).symm.trans (b .up 1); have h2 := (e .down 1).symm.trans (b .down 1)
    rw [← h1] at h2; cases h2

variable {src : List Char}

/-- **축을 두 번 바꾸면 한글이 9자 이상이다.** -/
theorem six {v q} (L : Lone (rows src) q) (h1 : T3 (rows src) v q) (h2 : T3 (rows src) (!v) q) (hh : Uses src .halt) (hp : Uses src .printChr) : 9 ≤ hangulCount src := by
  obtain ⟨⟨x, a1, a2, a3⟩, ⟨y, b1, b2, b3⟩, ⟨z, c1, c2, c3⟩⟩ := h1
  obtain ⟨⟨x', d1, d2, d3⟩, ⟨y', e1, e2, e3⟩, ⟨z', f1, f2, f3⟩⟩ := h2
  rw [Bool.not_not] at d1 f1
  rw [ln_not, ln_not] at d2 e2 f2
  rw [ps_not, ps_not] at d3 e3 f3
  obtain ⟨h, hh⟩ := hasop_of_uses (by decide) hh
  obtain ⟨p, hp⟩ := hasop_of_uses (by decide) hp
  have hq : HasOp (rows src) .dup q := hasop_fetch (by decide) L.d
  have ne : ∀ {v t o r}, Tn (rows src) v t → HasOp (rows src) o r → o = .dup ∨ o = .halt ∨ o = .printChr → t ≠ r := by
    intro v t o r ht hr ho e
    subst e
    obtain ⟨ch, a, _, b, c, d⟩ := ht.op; obtain ⟨ch', a', b'⟩ := hr
    rw [a] at a'; cases a'; rcases ho with rfl | rfl | rfl
    · exact b b'
    · exact c b'
    · exact d b'
  have ne' : ∀ {o o' r r'}, HasOp (rows src) o r → HasOp (rows src) o' r' → o ≠ o' → r ≠ r' := by
    rintro o o' r r' ⟨ch, a, b⟩ ⟨ch', a', b'⟩ hn rfl
    rw [a] at a'; cases a'; exact hn (b.symm.trans b')
  have dl : ∀ {a b : Nat × Nat}, ln v a ≠ ln v b → a ≠ b := fun h e => h (by rw [e])
  have dp : ∀ {a b : Nat × Nat}, ps v a ≠ ps v b → a ≠ b := fun h e => h (by rw [e])
  obtain ⟨P, hP, hin⟩ := positions src
  have := (Card.list P).len _ (show [x, z, y', y, x', z', q, h, p].Nodup by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨dl (by rw [a2]; exact Ne.symm c2), dl (by rw [a2]; exact Ne.symm e3), (b1.ne a1).symm, (d1.ne a1).symm, (f1.ne a1).symm, ne a1 hq (.inl rfl), ne a1 hh (.inr (.inl rfl)), ne a1 hp (.inr (.inr rfl))⟩,
      ⟨dp (by rw [c3]; exact Ne.symm e2), (b1.ne c1).symm, (d1.ne c1).symm, (f1.ne c1).symm, ne c1 hq (.inl rfl), ne c1 hh (.inr (.inl rfl)), ne c1 hp (.inr (.inr rfl))⟩,
      ⟨(b1.ne e1).symm, (d1.ne e1).symm, (f1.ne e1).symm, ne e1 hq (.inl rfl), ne e1 hh (.inr (.inl rfl)), ne e1 hp (.inr (.inr rfl))⟩,
      ⟨dp (by rw [d2]; exact b3), dl (by rw [f3]; exact b2), ne b1 hq (.inl rfl), ne b1 hh (.inr (.inl rfl)), ne b1 hp (.inr (.inr rfl))⟩,
      ⟨dl (by rw [f3]; exact d3), ne d1 hq (.inl rfl), ne d1 hh (.inr (.inl rfl)), ne d1 hp (.inr (.inr rfl))⟩,
      ⟨ne f1 hq (.inl rfl), ne f1 hh (.inr (.inl rfl)), ne f1 hp (.inr (.inr rfl))⟩, ⟨ne' hq hh (by decide), ne' hq hp (by decide)⟩, ne' hh hp (by decide)⟩) (by
    have t : ∀ {v a}, Tn (rows src) v a → a ∈ P := fun h => by obtain ⟨ch, a, b, _⟩ := h.op; exact hin _ _ ch a b
    have o : ∀ {o a}, HasOp (rows src) o a → o ≠ .nop → a ∈ P := fun h hn => by obtain ⟨ch, a, b⟩ := h; exact hin _ _ ch a (isHangul_of_op (by rw [b]; exact hn))
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact t a1
    · exact t c1
    · exact t e1
    · exact t b1
    · exact t d1
    · exact t f1
    · exact o hq (by decide)
    · exact o hh (by decide)
    · exact o hp (by decide))
  simp at this; omega

end Aheui.Wall
#print axioms Aheui.Wall.six
