import StackA
/-! # 정리 S (2): 읽지 않는 동안 스택은 정해진 만큼만 자란다 -/
namespace Aheui
variable {w : Int → Int} {g : List (List Char)}

/-- 맨 위 u 만 보고 u' 로 바꾸는 한 걸음 -/
def SS (w : Int → Int) (g : List (List Char)) (q : Md) (u : List Int) (o : List Char) (q' : Md) (u' : List Int) : Prop :=
  ∀ r i, sstep w g ⟨q, u ++ r, i⟩ = .ok o ⟨q', u' ++ r, i⟩

/-- 한 걸음의 네 종류 -/
inductive Kind (w : Int → Int) (g : List (List Char)) (c : Cfg) (o : List Char) (c' : Cfg) : Prop where
  | top (u u' l : List Int) (h1 : c.l = u ++ l) (h2 : c'.l = u' ++ l) (hi : c'.i = c.i) (hs : SS w g c.q u o c'.q u')
      (h3 : (u = [] ∧ u' = []) ∨ (fetch g c.q.k ≠ .nop ∧
        ((u = [] ∧ ∃ v, u' = [v]) ∨ (∃ a, u = [a] ∧ (u' = [] ∨ (∃ v, u' = [v]) ∨ ∃ v y, u' = [v, y])) ∨
          (∃ a b, u = [a, b] ∧ ((∃ v, u' = [v]) ∨ ∃ v y, u' = [v, y])))))
  | fail (h1 : c'.l = c.l) (h2 : c.l.length ≤ 1) (hi : c'.i = c.i) (ho : o = []) (hn : fetch g c.q.k ≠ .nop)
  | reset (h1 : c'.l = []) (hi : c'.i = c.i) (ho : o = []) (hn : fetch g c.q.k ≠ .nop)
  | read (r : List Char → Option (Int × List Char)) (v : Int) (hr : r = parseNum ∨ r = rchr) (h : r c.i = some (v, c'.i))
      (ho : o = []) (h1 : c'.l = v :: c.l) (hn : fetch g c.q.k ≠ .nop)
      (hf : ∀ l i i', r i = some (v, i') → sstep w g ⟨c.q, l, i⟩ = .ok [] ⟨c'.q, v :: l, i'⟩)

theorem bin_act {w o f} (h : binFun w o = some f) (s p) : act w o s p = .two fun a b => (f b a).map ([·]) := by
  cases o <;> simp [binFun] at h <;> subst h <;> rfl

theorem kind {c o c'} (h : sstep w g c = .ok o c') : Kind w g c o c' := by
  obtain ⟨q, l, i⟩ := c
  have fr : ∀ p u, act w (fetch g q.k) q.s q.p = .free p u →
      ((u = []) ∨ (fetch g q.k ≠ .nop ∧ ∃ v, u = [v])) → Kind w g ⟨q, l, i⟩ o c' := by
    intro p u e hu
    simp only [sstep, e] at h; cases h
    refine .top [] u l rfl rfl rfl (fun r i => by simp only [sstep, e]; rfl) ?_
    rcases hu with x | ⟨x, y⟩
    · exact .inl ⟨rfl, x⟩
    · exact .inr ⟨x, .inl ⟨rfl, y⟩⟩
  have on : ∀ f, act w (fetch g q.k) q.s q.p = .one f → fetch g q.k ≠ .nop →
      (∀ a, (f a).2.2.2 = [] ∨ (∃ v, (f a).2.2.2 = [v]) ∨ ∃ v y, (f a).2.2.2 = [v, y]) → Kind w g ⟨q, l, i⟩ o c' := by
    intro f e hn hu
    simp only [sstep, e] at h
    cases l with
    | nil => simp only at h; cases h; exact .fail rfl (by simp) rfl rfl hn
    | cons a l =>
      simp only at h; cases h
      exact .top [a] _ l rfl rfl rfl (fun r i => by simp only [sstep, e]; rfl) (.inr ⟨hn, .inr (.inl ⟨a, rfl, hu a⟩)⟩)
  have tw : ∀ f, act w (fetch g q.k) q.s q.p = .two f → fetch g q.k ≠ .nop →
      (∀ a b u, f a b = some u → (∃ v, u = [v]) ∨ ∃ v y, u = [v, y]) → Kind w g ⟨q, l, i⟩ o c' := by
    intro f e hn hu
    simp only [sstep, e] at h
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp only at h; cases h; exact .fail rfl (by simp) rfl rfl hn
    · simp only at h; cases h; exact .fail rfl (by simp) rfl rfl hn
    · simp only at h
      cases e2 : f a b with
      | none => rw [e2] at h; cases h
      | some u =>
        rw [e2] at h; simp only at h; cases h
        exact .top [a, b] u l rfl rfl rfl (fun r i => by simp only [sstep, e, List.cons_append, List.nil_append, e2])
          (.inr ⟨hn, .inr (.inr ⟨a, b, rfl, hu a b u e2⟩)⟩)
  have rd : ∀ r, act w (fetch g q.k) q.s q.p = .rd r → fetch g q.k ≠ .nop → (r = parseNum ∨ r = rchr) →
      Kind w g ⟨q, l, i⟩ o c' := by
    intro r e hn hr
    simp only [sstep, e] at h
    cases e2 : r i with
    | none => rw [e2] at h; cases h
    | some x =>
      obtain ⟨v, i'⟩ := x
      rw [e2] at h; simp only at h; cases h
      exact .read r v hr e2 rfl rfl hn (fun l i i' e3 => by simp only [sstep, e, e3])
  have bi : ∀ f, binFun w (fetch g q.k) = some f → fetch g q.k ≠ .nop → Kind w g ⟨q, l, i⟩ o c' := by
    intro f hf hn
    refine tw _ (bin_act hf _ _) hn ?_
    intro a b u hu
    cases e : f b a with
    | none => rw [e] at hu; cases hu
    | some v => rw [e] at hu; cases hu; exact .inl ⟨v, rfl⟩
  cases e : fetch g q.k with
  | nop => exact fr _ _ (by rw [e]; rfl) (.inl rfl)
  | halt => simp only [sstep, e, act] at h; cases h
  | add => exact bi _ (by rw [e]; rfl) (by simp [e])
  | mul => exact bi _ (by rw [e]; rfl) (by simp [e])
  | sub => exact bi _ (by rw [e]; rfl) (by simp [e])
  | div => exact bi _ (by rw [e]; rfl) (by simp [e])
  | mod => exact bi _ (by rw [e]; rfl) (by simp [e])
  | cmp => exact bi _ (by rw [e]; rfl) (by simp [e])
  | br => exact on _ (by rw [e]; rfl) (by simp [e]) (fun _ => .inl rfl)
  | pop => exact on _ (by rw [e]; rfl) (by simp [e]) (fun _ => .inl rfl)
  | printNum => exact on _ (by rw [e]; rfl) (by simp [e]) (fun _ => .inl rfl)
  | printChr => exact on _ (by rw [e]; rfl) (by simp [e]) (fun _ => .inl rfl)
  | push n => exact fr _ _ (by rw [e]; rfl) (.inr ⟨by simp [e], _, rfl⟩)
  | readNum => exact rd _ (by rw [e]; rfl) (by simp [e]) (.inl rfl)
  | readChr => exact rd _ (by rw [e]; rfl) (by simp [e]) (.inr rfl)
  | dup => exact on _ (by rw [e]; rfl) (by simp [e]) (fun _ => .inr (.inr ⟨_, _, rfl⟩))
  | swap => exact tw _ (by rw [e]; rfl) (by simp [e]) (fun a b u h => by cases h; exact .inr ⟨_, _, rfl⟩)
  | sel j =>
    by_cases hj : q.s = j
    · exact fr q.p [] (by rw [e]; simp [act, hj]) (.inl rfl)
    · have e2 : act w (fetch g q.k) q.s q.p = .reset j := by rw [e]; simp [act, hj]
      simp only [sstep, e2] at h; cases h
      exact .reset rfl rfl rfl (by simp [e])
  | mov j =>
    refine on _ (by rw [e]; rfl) (by simp [e]) (fun a => ?_)
    by_cases hj : j = q.s
    · exact .inr (.inl ⟨a, by simp [hj]⟩)
    · exact .inl (by simp [hj])

theorem run_sub {n m c o c1 o1 e} (h : run w g n c = some (o, c1)) (h' : run w g (n+m) c = some (o1, e)) :
    ∃ o2, run w g m c1 = some (o2, e) := by
  induction n generalizing c o o1 with
  | zero => simp [run] at h; obtain ⟨a, b⟩ := h; subst b; exact ⟨o1, by simpa using h'⟩
  | succ n ih =>
    rw [Nat.add_right_comm] at h'
    simp only [run] at h h'
    cases e1 : sstep w g c with
    | halt => rw [e1] at h; cases h
    | stuck => rw [e1] at h; cases h
    | ok o3 c3 =>
      rw [e1] at h h'; simp only at h h'
      cases e2 : run w g n c3 with
      | none => rw [e2] at h; cases h
      | some x =>
        cases e4 : run w g (n+m) c3 with
        | none => rw [e4] at h'; cases h'
        | some y =>
          obtain ⟨o5, c5⟩ := x; obtain ⟨o6, c6⟩ := y
          rw [e2] at h; rw [e4] at h'; simp at h h'
          obtain ⟨_, b⟩ := h; obtain ⟨_, d⟩ := h'; subst b; subst d
          exact ih e2 e4

/-- 아래에 무엇이 있든 n 걸음 뒤에 u 가 u' 로 바뀐다. -/
def RR (w : Int → Int) (g : List (List Char)) (n : Nat) (q : Md) (u : List Int) (q' : Md) (u' : List Int) : Prop :=
  ∀ r i, ∃ o, run w g n ⟨q, u ++ r, i⟩ = some (o, ⟨q', u' ++ r, i⟩)

theorem RR.refl (q u) : RR w g 0 q u q u := fun _ _ => ⟨[], rfl⟩

theorem RR.step {n q x q1 u v o q2 u'} (h : RR w g n q x q1 (u ++ v)) (hs : SS w g q1 u o q2 u') :
    RR w g (n+1) q x q2 (u' ++ v) := by
  intro r i
  obtain ⟨o1, h1⟩ := h r i
  rw [List.append_assoc] at h1
  have h2 : run w g 1 ⟨q1, u ++ (v ++ r), i⟩ = some (o ++ [], ⟨q2, u' ++ (v ++ r), i⟩) := run_succ (hs _ _) rfl
  exact ⟨_, by rw [List.append_assoc]; exact run_add h1 h2⟩

/-- 같은 상태에서 스택만 자라면 영영 끝나지 않는다. -/
theorem pump {q A B d} (hd : 0 < d) (h : ∀ r i, ∃ o, run w g d ⟨q, A ++ r, i⟩ = some (o, ⟨q, A ++ (B ++ r), i⟩)) :
    ∀ N r i T, seval w g N ⟨q, A ++ r, i⟩ ≠ some T := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro r i T e
    obtain ⟨o, h1⟩ := h r i
    obtain ⟨T', m, _, h2, h3⟩ := seval_split h1 e
    exact ih m (by omega) (B ++ r) i T' h2

/-! ### 표지: 각 높이를 마지막으로 새로 만든 때 -/

structure Mark where
  q : Md
  x : Int
  n : Nat

def Mark.up (m : Mark) : Mark := { m with n := m.n + 1 }

structure Tw (w : Int → Int) (g : List (List Char)) (q : Md) (ys : List Int) (ms : List Mark) : Prop where
  len : ys.length = ms.length
  ord : ms.Pairwise (fun a b => a.n < b.n)
  rr : ∀ i m, ms[i]? = some m → RR w g m.n m.q [m.x] q (ys.take (i+1))

theorem Tw.nil (q) : Tw w g q [] [] := ⟨rfl, .nil, by intro i m h; simp at h⟩

/-- 새 표지를 하나 얹는다. -/
theorem Tw.cons {q ys} {ms : List Mark} (v : Int) (hl : ys.length = ms.length) (ho : ms.Pairwise (fun a b => a.n < b.n))
    (hp : ∀ m ∈ ms, 0 < m.n) (h2 : ∀ i m, ms[i]? = some m → RR w g m.n m.q [m.x] q (v :: ys.take (i+1))) :
    Tw w g q (v :: ys) (⟨q, v, 0⟩ :: ms) := by
  refine ⟨by simp [hl], List.pairwise_cons.2 ⟨fun m hm => hp m hm, ho⟩, ?_⟩
  intro i m hm
  cases i with
  | zero => simp at hm; subst hm; simpa using RR.refl q [v]
  | succ i => simp at hm; simpa using h2 i m hm

theorem Tw.adv {q ys1 ms q' u u' o} (h : Tw w g q (u ++ ys1) ms) (hs : SS w g q u o q' u') (j t : Nat) (e : t + u.length = j + 1)
    (i m) (hm : (ms.drop j)[i]? = some m) : RR w g (m.n+1) m.q [m.x] q' (u' ++ ys1.take (i+t)) := by
  rw [List.getElem?_drop] at hm
  have := h.rr _ _ hm
  rw [List.take_append, List.take_of_length_le (by omega), show j + i + 1 - u.length = i + t by omega] at this
  exact this.step hs

theorem Tw.mk' {q ys} {ms : List Mark} (j : Nat) {ms0 : List Mark} (h0 : ms0.Pairwise (fun a b => a.n < b.n)) (e : ms = (ms0.drop j).map Mark.up)
    (hl : ys.length = ms.length)
    (h : ∀ i m, (ms0.drop j)[i]? = some m → RR w g (m.n+1) m.q [m.x] q (ys.take (i+1))) : Tw w g q ys ms := by
  subst e
  refine ⟨hl, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (h0.sublist (List.drop_sublist _ _)).imp (fun h => by simp [Mark.up]; exact h)
  · intro i m hm
    rw [List.getElem?_map] at hm
    cases e : (ms0.drop j)[i]? with
    | none => rw [e] at hm; cases hm
    | some m0 => rw [e] at hm; cases hm; exact h i m0 e

def HI (w : Int → Int) (g : List (List Char)) (Mk : Md → Int → Prop) (h : Nat) (c : Cfg) : Prop :=
  ∃ ms ys rest, c.l = ys ++ rest ∧ rest.length ≤ h ∧ Tw w g c.q ys ms ∧ ∀ m ∈ ms, Mk m.q m.x

theorem HI.base {Mk h c} (hl : c.l.length ≤ h) : HI w g Mk h c := ⟨[], [], c.l, rfl, hl, Tw.nil _, by simp⟩

theorem up_pos {ms : List Mark} {j} : ∀ m ∈ (ms.drop j).map Mark.up, 0 < m.n := by
  intro m hm; obtain ⟨a, _, e⟩ := List.mem_map.1 hm; subst e; simp [Mark.up]

theorem up_mk {Mk : Md → Int → Prop} {ms : List Mark} {j} (h : ∀ m ∈ ms, Mk m.q m.x) : ∀ m ∈ (ms.drop j).map Mark.up, Mk m.q m.x := by
  intro m hm; obtain ⟨a, ha, e⟩ := List.mem_map.1 hm; subst e; exact h a (List.mem_of_mem_drop ha)

theorem HI.step {Mk h c o c'} (h1 : 1 ≤ h) (H : HI w g Mk h c) (k : Kind w g c o c')
    (hM : fetch g c.q.k ≠ .nop → ∀ x ∈ c'.l, Mk c'.q x) : HI w g Mk h c' ∨
    ∃ v r, c'.l = v :: c.l ∧ (r = parseNum ∨ r = rchr) ∧ r c.i = some (v, c'.i) := by
  cases k with
  | fail e1 e2 _ _ _ => exact .inl (.base (by rw [e1]; omega))
  | reset e1 _ _ _ => exact .inl (.base (by rw [e1]; simp))
  | read r v h1 h2 _ e _ _ => exact .inr ⟨v, r, e, h1, h2⟩
  | top u u' l e1 e2 _ hs h3 =>
    left
    obtain ⟨ms, ys, rest, e, hrest, T, hm⟩ := H
    rw [e1] at e
    by_cases hlen : u.length ≤ ys.length
    · obtain ⟨ys1, ey, el⟩ : ∃ ys1, ys = u ++ ys1 ∧ l = ys1 ++ rest := by
        refine ⟨ys.drop u.length, ?_, ?_⟩
        · have := congrArg (List.take u.length) e
          rw [List.take_left, List.take_append_of_le_length hlen] at this
          conv => lhs; rw [← List.take_append_drop u.length ys, ← this]
        · have := congrArg (List.drop u.length) e
          rw [List.drop_left, List.drop_append_of_le_length hlen] at this
          exact this
      subst ey; subst el
      have hl := T.len
      rw [List.length_append] at hl
      -- 아래쪽 표지를 남기고 맨 위 값만 바꾸기
      have keep : ∀ (z : Int) (pre : List Int), 1 ≤ u.length → u' = pre ++ [z] →
          (∀ i m, ((ms.drop (u.length-1)).map Mark.up)[i]? = some m → RR w g m.n m.q [m.x] c'.q (pre ++ (z :: ys1).take (i+1))) := by
        intro z pre hu hu' i m hi
        rw [List.getElem?_map] at hi
        cases e : (ms.drop (u.length-1))[i]? with
        | none => rw [e] at hi; cases hi
        | some m0 =>
          rw [e] at hi; cases hi
          have := T.adv hs (u.length-1) 0 (by omega) i m0 e
          rw [hu'] at this; simpa [Mark.up] using this
      have pw : ∀ j, ((ms.drop j).map Mark.up).Pairwise (fun a b => a.n < b.n) := by
        intro j; rw [List.pairwise_map]
        exact (T.ord.sublist (List.drop_sublist _ _)).imp (fun h => by simp [Mark.up]; exact h)
      have two : ∀ (v y : Int), 1 ≤ u.length → u' = [v, y] → fetch g c.q.k ≠ .nop → HI w g Mk h c' := by
        intro v y hu hu' hn
        refine ⟨⟨c'.q, v, 0⟩ :: (ms.drop (u.length-1)).map Mark.up, v :: y :: ys1, rest, by rw [e2, hu']; simp, hrest, ?_, ?_⟩
        · refine Tw.cons v (by simp; omega) (pw _) up_pos ?_
          intro i m hi; simpa using keep y [v] hu hu' i m hi
        · intro m hm'
          rcases List.mem_cons.1 hm' with x | x
          · subst x; exact hM hn v (by rw [e2, hu']; simp)
          · exact up_mk hm m x
      have one : ∀ (v : Int), 1 ≤ u.length → u' = [v] → HI w g Mk h c' := by
        intro v hu hu'
        refine ⟨(ms.drop (u.length-1)).map Mark.up, v :: ys1, rest, by rw [e2, hu']; simp, hrest, ⟨by simp; omega, pw _, ?_⟩, up_mk hm⟩
        intro i m hi; simpa using keep v [] hu hu' i m hi
      have low : ∀ i m, ((ms.drop u.length).map Mark.up)[i]? = some m → RR w g m.n m.q [m.x] c'.q (u' ++ ys1.take (i+1)) := by
        intro i m hi
        rw [List.getElem?_map] at hi
        cases e : (ms.drop u.length)[i]? with
        | none => rw [e] at hi; cases hi
        | some m0 =>
          rw [e] at hi; cases hi
          exact T.adv hs u.length 1 (by omega) i m0 e
      have zero : u' = [] → HI w g Mk h c' := by
        intro hu'
        refine ⟨(ms.drop u.length).map Mark.up, ys1, rest, by rw [e2, hu']; simp, hrest, ⟨by simp; omega, pw _, ?_⟩, up_mk hm⟩
        intro i m hi; simpa [hu'] using low i m hi
      rcases h3 with ⟨_, x⟩ | ⟨hn, x⟩
      · exact zero x
      · rcases x with ⟨x, v, y⟩ | ⟨a, x, y | ⟨v, y⟩ | ⟨v, z, y⟩⟩ | ⟨a, b, x, ⟨v, y⟩ | ⟨v, z, y⟩⟩
        · refine ⟨⟨c'.q, v, 0⟩ :: (ms.drop u.length).map Mark.up, v :: ys1, rest, by rw [e2, y]; simp, hrest, ?_, ?_⟩
          · refine Tw.cons v (by simp; omega) (pw _) up_pos ?_
            intro i m hi; simpa [y] using low i m hi
          · intro m hm'
            rcases List.mem_cons.1 hm' with x | x
            · subst x; exact hM hn v (by rw [e2, y]; simp)
            · exact up_mk hm m x
        · exact zero y
        · exact one v (by simp [x]) y
        · exact two v z (by simp [x]) y hn
        · exact one v (by simp [x]) y
        · exact two v z (by simp [x]) y hn
    · -- 표지가 붙은 부분보다 깊이 꺼낸 경우
      have hl : l.length + u.length = ys.length + rest.length := by
        have := congrArg List.length e; simp at this; omega
      have small : l.length + 1 ≤ h := by omega
      have mk1 : ∀ v y, u' = [v, y] → fetch g c.q.k ≠ .nop → HI w g Mk h c' := by
        intro v y hu' hn
        refine ⟨[⟨c'.q, v, 0⟩], [v], y :: l, by rw [e2, hu']; rfl, by simp; omega, Tw.cons v rfl .nil (by simp) (by simp), ?_⟩
        intro m hm'; simp at hm'; subst hm'; exact hM hn v (by rw [e2, hu']; simp)
      have mk0 : u'.length ≤ 1 → HI w g Mk h c' := by
        intro hu'; exact .base (by rw [e2]; simp; omega)
      rcases h3 with ⟨_, x⟩ | ⟨hn, x⟩
      · exact mk0 (by simp [x])
      · rcases x with ⟨x, v, y⟩ | ⟨a, x, y | ⟨v, y⟩ | ⟨v, z, y⟩⟩ | ⟨a, b, x, ⟨v, y⟩ | ⟨v, z, y⟩⟩
        · exact mk0 (by simp [y])
        · exact mk0 (by simp [y])
        · exact mk0 (by simp [y])
        · exact mk1 v z y hn
        · exact mk0 (by simp [y])
        · exact mk1 v z y hn

/-- 서로 다른 (상태, 값) 쌍이 G 가지뿐이면 표지의 수는 G 이하이다: 끝나는 실행에서는. -/
theorem HI.len {Mk : Md → Int → Prop} {G h c N T} (hG : ∀ L : List (Md × Int), L.Nodup → (∀ a ∈ L, Mk a.1 a.2) → L.length ≤ G)
    (H : HI w g Mk h c) (e : seval w g N c = some T) : c.l.length ≤ h + G := by
  obtain ⟨ms, ys, rest, e1, hrest, Tws, hm⟩ := H
  have nd : (ms.map fun m => (m.q, m.x)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    simp only [Prod.mk.injEq] at heq
    have r1 := Tws.rr i ms[i] (by simp [hi])
    have r2 := Tws.rr j ms[j] (by simp [hj])
    have lt := (List.pairwise_iff_getElem.1 Tws.ord) i j hi hj hij
    rw [← heq.1, ← heq.2] at r2
    have hyl := Tws.len
    -- ys.take (j+1) = ys.take (i+1) ++ B
    have hB : ys.take (j+1) = ys.take (i+1) ++ (ys.drop (i+1)).take (j - i) := by
      rw [← List.take_add]; congr 1; omega
    refine pump (w := w) (g := g) (q := c.q) (A := ys.take (i+1)) (B := (ys.drop (i+1)).take (j-i)) (d := ms[j].n - ms[i].n) (by omega) ?_
      N (ys.drop (i+1) ++ rest) c.i T ?_
    · intro r k
      obtain ⟨o1, h1⟩ := r1 r k
      obtain ⟨o2, h2⟩ := r2 r k
      rw [hB, List.append_assoc] at h2
      rw [show ms[j].n = ms[i].n + (ms[j].n - ms[i].n) by omega] at h2
      exact run_sub h1 h2
    · rw [← List.append_assoc, List.take_append_drop, ← e1]; exact e
  have := hG _ nd (by intro a ha; obtain ⟨m, h1, h2⟩ := List.mem_map.1 ha; subst h2; exact hm m h1)
  rw [e1, List.length_append, Tws.len]; simp at this; omega

end Aheui
