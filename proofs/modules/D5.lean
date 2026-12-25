import D4
/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (5) — 고르기, 출력, 전체
-/
namespace Aheui
open NB

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

/-! ### 두 수의 비교 -/

theorem stepC_cmp {x z : Int} {A P : List Int} {i : List Char} :
    stepC old w .cmp ⟨.S, A, [x, z], P, i⟩ 2
      = some (true, [], ⟨.S, A, [if x ≤ z then 1 else 0], P, i⟩, 1) := by
  cases old <;> rfl

/-- 맨 위가 더 크면 통로로 보낸다. -/
theorem cmp_big {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : RB old w m15 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    RB old w m1 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brF rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; tau; exact h)

/-- 맨 위가 더 작거나 같으면 두 수를 뒤집어 다시 비교한다. -/
theorem cmp_small {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : RB old w m1 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    RB old w m1 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brT (by decide) rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; tau; exact h)

/-- 새 수 b (≠ 0) 를 지금까지의 최솟값 m 과 견주기 시작한다. -/
theorem enterB {m b : Int} (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RB old w m1 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out) :
    RB old w m15 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  cases old with
  | false =>
    tau; tau; tau
    refine brT hb rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
    tau; tau; tau; tau; tau; tau
    exact h
  | true =>
    tau; tau; tau
    refine brT hb rfl (show (1:Nat) ≤ r.length + 2 by omega) ?_
    cases r with
    | nil =>
      tau; tau; tau; tau; tau; tau
      exact cmp_small (Int.le_refl _) h
    | cons e r =>
      tau; tau; tau; tau; tau; tau
      exact h

/-- 새 수가 0 이면 통로의 수를 모두 되돌리고 처음부터 다시 고른다. -/
theorem restartB {m : Int} {r P : List Int} {i : List Char}
    (h : RB old w m13 ⟨.A, P.reverse ++ 0 :: m :: r, [], [], i⟩ (P.reverse ++ 0 :: m :: r).length out) :
    RB old w m15 ⟨.A, m :: 0 :: r, [], P, i⟩ (m :: 0 :: r).length out := by
  have h' := backB P (0 :: m :: r) i h
  cases old with
  | false =>
    tau; tau; tau
    refine brF rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
    tau; tau; exact h'
  | true =>
    tau; tau; tau
    refine brF rfl (show (1:Nat) ≤ r.length + 2 by omega) ?_
    tau; tau; exact h'

theorem stepB {m b : Int} (hne : m ≠ b) (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RB old w m15 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    RB old w m15 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  refine enterB hb ?_
  by_cases hab : m ≤ b
  · rw [if_pos hab, if_pos hab] at h
    exact cmp_small hab (cmp_big (by omega) h)
  · rw [if_neg hab, if_neg hab] at h
    exact cmp_big hab h

/-- 한 걸음에서 남는 수와 통로로 가는 수 -/
theorem step_perm (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

/-- 남은 수에 0 이 없으면 최솟값을 끝까지 고른다. -/
theorem scanB : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup → (0 : Int) ∉ r →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, RB old w m18 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        RB old w m15 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _ _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) h
  | cons b r ih =>
    intro a P hn h0
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => h0 (by simp [e])
    have hp := step_perm a b r
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h2, h3⟩ := ih (if a ≤ b then a else b) ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2 (fun h => h0 (List.mem_cons_of_mem _ h))
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans hp)
    · intro x hx
      have ha := h2 _ List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hx
      · by_cases h : x ≤ b
        · rw [if_pos h] at ha; exact ha
        · rw [if_neg h] at ha; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · by_cases h : a ≤ x
          · rw [if_pos h] at ha; omega
          · rw [if_neg h] at ha; exact ha
        · exact h2 x (List.mem_cons_of_mem _ hx)
    · intro i out h
      exact stepB hne hb (h3 i out (by simpa using h))

/-- 0 을 만날 때까지 고르고, 0 을 만나면 처음부터 다시 시작한다. -/
theorem scanZ : ∀ (r1 : List Int) (a : Int) (r2 P : List Int), (a :: (r1 ++ 0 :: r2)).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r1) ∧
      ∀ i out, RB old w m13 ⟨.A, (Q ++ P).reverse ++ 0 :: m :: r2, [], [], i⟩
          ((Q ++ P).reverse ++ 0 :: m :: r2).length out →
        RB old w m15 ⟨.A, a :: (r1 ++ 0 :: r2), [], P, i⟩ (a :: (r1 ++ 0 :: r2)).length out := by
  intro r1
  induction r1 with
  | nil =>
    intro a r2 P _
    exact ⟨a, [], List.Perm.refl _, fun i out h => restartB h⟩
  | cons b r1 ih =>
    intro a r2 P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => (List.nodup_cons.1 (List.nodup_cons.1 hn).2).1 (by simp [e])
    have hp := step_perm a b (r1 ++ 0 :: r2)
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h3⟩ := ih (if a ≤ b then a else b) r2 ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans (step_perm a b r1))
    · intro i out h
      exact stepB hne hb (h3 i out (by simpa using h))

/-- 0 이 k 번째에 있을 때의 한 바퀴. 다시 시작할 때마다 0 이 한 칸 앞으로 온다. -/
theorem passZ : ∀ (k : Nat) (pre post : List Int) (d : Int), pre.length = k → (pre ++ 0 :: post).Nodup →
    ∃ m Q, (m :: Q).Perm (pre ++ 0 :: post) ∧ (∀ x ∈ pre ++ 0 :: post, m ≤ x) ∧
      ∀ i out, RB old w m18 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RB old w m13 ⟨.A, d :: (pre ++ 0 :: post), [], [], i⟩ (d :: (pre ++ 0 :: post)).length out := by
  intro k
  induction k with
  | zero =>
    intro pre post d hk hn
    have : pre = [] := List.length_eq_zero_iff.1 hk
    subst this
    obtain ⟨m, Q, h1, h2, h3⟩ := scanB (old := old) (w := w) post 0 [d] hn (List.nodup_cons.1 hn).1
    refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
    have h' := h3 i out h
    cases old <;> (tau; exact h')
  | succ k ih =>
    intro pre post d hk hn
    cases pre with
    | nil => cases hk
    | cons a r1 =>
      obtain ⟨m0, Q0, h1, h3⟩ := scanZ (old := old) (w := w) r1 a post [d] hn
      have hl : Q0.length = k := by
        have := h1.length_eq
        simp only [List.length_cons] at this hk; omega
      have hp : (Q0.reverse ++ 0 :: m0 :: post).Perm ((a :: r1) ++ 0 :: post) := by
        have e1 : (Q0.reverse ++ 0 :: m0 :: post).Perm (Q0 ++ 0 :: m0 :: post) :=
          (List.reverse_perm Q0).append_right _
        have e2 : (Q0 ++ 0 :: m0 :: post).Perm (m0 :: (Q0 ++ 0 :: post)) := by
          have : (Q0 ++ 0 :: m0 :: post).Perm (Q0 ++ m0 :: 0 :: post) :=
            List.Perm.append_left _ (List.Perm.swap _ _ _)
          exact this.trans List.perm_middle
        exact e1.trans (e2.trans (h1.append_right (0 :: post)))
      obtain ⟨m, Q, g1, g2, g3⟩ := ih Q0.reverse (m0 :: post) d (by simpa using hl) (hp.nodup_iff.2 hn)
      refine ⟨m, Q, g1.trans hp, fun x hx => g2 x (hp.mem_iff.2 hx), fun i out h => ?_⟩
      have h' := h3 i out (by simpa using g3 i out h)
      cases old <;> (tau; exact h')

theorem passB (L : List Int) (hL : L ≠ []) (d : Int) (hn : L.Nodup) :
    ∃ m Q, (m :: Q).Perm L ∧ (∀ x ∈ L, m ≤ x) ∧
      ∀ i out, RB old w m18 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RB old w m13 ⟨.A, d :: L, [], [], i⟩ (d :: L).length out := by
  by_cases h0 : (0 : Int) ∈ L
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem h0
    exact passZ _ pre post d rfl hn
  · cases L with
    | nil => exact absurd rfl hL
    | cons a r =>
      obtain ⟨m, Q, h1, h2, h3⟩ := scanB (old := old) (w := w) r a [d] hn
        (fun h => h0 (List.mem_cons_of_mem _ h))
      refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
      have h' := h3 i out h
      cases old <;> (tau; exact h')

/-! ### 출력과 전체 -/

theorem printB (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : RB old w m13 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    RB old w m18 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := backB P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC old w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  cases old <;>
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ FB w m22 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loopB (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    RB old w m13 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    cases old <;> (tau; tau; tau; exact CRun.halt rfl rfl)
  | succ n ih =>
    intro L hl hn d i
    have hL : L ≠ [] := by intro e; subst e; cases hl
    obtain ⟨m, Q, hp, hm, hr⟩ := passB (old := old) (w := w) L hL d hn
    refine hr i _ ?_
    rw [sort_min hp hm, text_cons]
    refine printB hw ?_
    have hlen : Q.length = n := by
      have := hp.length_eq
      simp only [List.length_cons] at this; omega
    have := ih Q.reverse (by simpa using hlen) ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
    simpa using this

theorem codeB_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    RB old w m0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine startB (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_readB hw xs [] h1 h2 ?_
  have := main_loopB (old := old) hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 B 는 두 판 모두에서 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem codeB_both (hw : Small w) {xs : List Int} (hv : Valid xs) (old : Bool) :
    ∃ n m', evalC old w (rows codeB) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC codeB_impl (codeB_run (old := old) hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

/-- 코드 B 는 표준 의미론에서 BOJ 2750 을 푼다. -/
theorem codeB_solves (hw : Small w) : Solves w codeB := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := codeB_both hw hv false
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem codeB_length : codeB.length = 25 ∧ hangulCount codeB = 23 ∧ codeB.count '\n' = 2 := by decide +kernel

end Aheui

#print axioms Aheui.codeB_both
#print axioms Aheui.codeB_solves
