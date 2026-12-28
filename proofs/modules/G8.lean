import G7
/-!
  # 한글 21자 코드 6: 정당성
  코드 2 와 같은 비교를 같은 차례로 한다. 백준 판의 -O2 에서도 시험을 통과했지만, 이 증명은 명세대로 세는 기계에서만 한 것이다.
-/
namespace Aheui
open N21b

variable {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev RH (w : Int → Int) (p : N21b) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun false F21b w p t c out

theorem brTH {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : RH w q8 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : RH w q5 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp [hv]

theorem brFH {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : RH w q9 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : RH w q5 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp

theorem backH : ∀ (P A : List Int) (i : List Char),
    RH w q15 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    RH w q9 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; tau; tau; exact h
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    tau; tau; exact h'

/-! ### 읽기 -/

theorem startH {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : RH w q8 ⟨.S, [], [N], [], rest⟩ 1 out) : RH w q0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC false w .read ⟨.S, [], [], [], inp⟩ c
      = some (true, [], ⟨.S, [], [N], [], rest⟩, Op.count .readNum false c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  · tau; tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau
    exact brTH hN rfl (show (1:Nat) ≤ 2 by decide) h

theorem read_oneH (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : RH w q5 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    RH w q8 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
  have hcmp : ∀ k, 2 ≤ k → stepC false w .cmp ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩, Op.count .cmp false k 2) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 3 < 2; omega)]
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  have hsub : ∀ k, 2 ≤ k → stepC false w .sub ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩, Op.count .sub false k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  have hread : ∀ k, stepC false w .read ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [y, ((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum false k 2) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ 1 < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  · tau; tau; tau; tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_readH (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    RH w q15 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    RH w q8 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_oneH hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brFH rfl (by decide) ?_
      have h' : RH w q15 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      tau; tau; tau; tau; exact h'
    | cons z zs =>
      refine brTH (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      exact ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)

/-! ### 두 수의 비교 -/

/-- 맨 위가 더 크면 통로로 보낸다. -/
theorem cmp_bigH {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : RH w q17 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    RH w q1 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl rfl ?_
  refine brFH rfl (Nat.le_refl _) ?_
  tau; tau; tau; exact h

/-- 맨 위가 더 작거나 같으면 두 수를 뒤집어 다시 비교한다. -/
theorem cmp_smallH {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : RH w q1 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    RH w q1 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl rfl ?_
  refine brTH (by decide) rfl (Nat.le_refl _) ?_
  tau; tau; tau; tau; tau; tau; tau; tau; tau; exact h

/-- 새 수 b (≠ 0) 를 지금까지의 최솟값 m 과 견주기 시작한다. -/
theorem enterH {m b : Int} (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RH w q1 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out) :
    RH w q17 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  tau; tau; tau
  refine brTH hb rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
  tau; tau; tau; tau; tau; tau; tau
  exact h

/-- 새 수가 0 이면 통로의 수를 모두 되돌리고 처음부터 다시 고른다. -/
theorem restartH {m : Int} {r P : List Int} {i : List Char}
    (h : RH w q15 ⟨.A, P.reverse ++ 0 :: m :: r, [], [], i⟩ (P.reverse ++ 0 :: m :: r).length out) :
    RH w q17 ⟨.A, m :: 0 :: r, [], P, i⟩ (m :: 0 :: r).length out := by
  have h' := backH P (0 :: m :: r) i h
  tau; tau; tau
  refine brFH rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
  tau; tau; exact h'

theorem stepH {m b : Int} (hne : m ≠ b) (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RH w q17 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    RH w q17 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  refine enterH hb ?_
  by_cases hab : m ≤ b
  · rw [if_pos hab, if_pos hab] at h
    exact cmp_smallH hab (cmp_bigH (by omega) h)
  · rw [if_neg hab, if_neg hab] at h
    exact cmp_bigH hab h

/-- 한 걸음에서 남는 수와 통로로 가는 수 -/
theorem step_permH (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

/-- 남은 수에 0 이 없으면 최솟값을 끝까지 고른다. -/
theorem scanH : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup → (0 : Int) ∉ r →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, RH w q19 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        RH w q17 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _ _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl rfl h
  | cons b r ih =>
    intro a P hn h0
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => h0 (by simp [e])
    have hp := step_permH a b r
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
      exact stepH hne hb (h3 i out (by simpa using h))

/-- 0 을 만날 때까지 고르고, 0 을 만나면 처음부터 다시 시작한다. -/
theorem scanZH : ∀ (r1 : List Int) (a : Int) (r2 P : List Int), (a :: (r1 ++ 0 :: r2)).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r1) ∧
      ∀ i out, RH w q15 ⟨.A, (Q ++ P).reverse ++ 0 :: m :: r2, [], [], i⟩
          ((Q ++ P).reverse ++ 0 :: m :: r2).length out →
        RH w q17 ⟨.A, a :: (r1 ++ 0 :: r2), [], P, i⟩ (a :: (r1 ++ 0 :: r2)).length out := by
  intro r1
  induction r1 with
  | nil =>
    intro a r2 P _
    exact ⟨a, [], List.Perm.refl _, fun i out h => restartH h⟩
  | cons b r1 ih =>
    intro a r2 P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => (List.nodup_cons.1 (List.nodup_cons.1 hn).2).1 (by simp [e])
    have hp := step_permH a b (r1 ++ 0 :: r2)
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h3⟩ := ih (if a ≤ b then a else b) r2 ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans (step_permH a b r1))
    · intro i out h
      exact stepH hne hb (h3 i out (by simpa using h))

/-- 0 이 k 번째에 있을 때의 한 바퀴. 다시 시작할 때마다 0 이 한 칸 앞으로 온다. -/
theorem passZH : ∀ (k : Nat) (pre post : List Int) (d : Int), pre.length = k → (pre ++ 0 :: post).Nodup →
    ∃ m Q, (m :: Q).Perm (pre ++ 0 :: post) ∧ (∀ x ∈ pre ++ 0 :: post, m ≤ x) ∧
      ∀ i out, RH w q19 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RH w q15 ⟨.A, d :: (pre ++ 0 :: post), [], [], i⟩ (d :: (pre ++ 0 :: post)).length out := by
  intro k
  induction k with
  | zero =>
    intro pre post d hk hn
    have : pre = [] := List.length_eq_zero_iff.1 hk
    subst this
    obtain ⟨m, Q, h1, h2, h3⟩ := scanH (w := w) post 0 [d] hn (List.nodup_cons.1 hn).1
    refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
    have h' := h3 i out h
    tau; exact h'
  | succ k ih =>
    intro pre post d hk hn
    cases pre with
    | nil => cases hk
    | cons a r1 =>
      obtain ⟨m0, Q0, h1, h3⟩ := scanZH (w := w) r1 a post [d] hn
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
      tau; exact h'

theorem passH (L : List Int) (hL : L ≠ []) (d : Int) (hn : L.Nodup) :
    ∃ m Q, (m :: Q).Perm L ∧ (∀ x ∈ L, m ≤ x) ∧
      ∀ i out, RH w q19 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RH w q15 ⟨.A, d :: L, [], [], i⟩ (d :: L).length out := by
  by_cases h0 : (0 : Int) ∈ L
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem h0
    exact passZH _ pre post d rfl hn
  · cases L with
    | nil => exact absurd rfl hL
    | cons a r =>
      obtain ⟨m, Q, h1, h2, h3⟩ := scanH (w := w) r a [d] hn
        (fun h => h0 (List.mem_cons_of_mem _ h))
      refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
      have h' := h3 i out h
      tau; exact h'

/-! ### 출력과 전체 -/

theorem printH (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : RH w q15 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    RH w q19 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := backH P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC false w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add false k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ F21b w q23 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loopH (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    RH w q15 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    tau; tau; tau; exact CRun.halt rfl rfl
  | succ n ih =>
    intro L hl hn d i
    have hL : L ≠ [] := by intro e; subst e; cases hl
    obtain ⟨m, Q, hp, hm, hr⟩ := passH (w := w) L hL d hn
    refine hr i _ ?_
    rw [sort_min hp hm, text_cons]
    refine printH hw ?_
    have hlen : Q.length = n := by
      have := hp.length_eq
      simp only [List.length_cons] at this; omega
    have := ih Q.reverse (by simpa using hlen) ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
    simpa using this

theorem code21b_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    RH w q0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine startH (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_readH hw xs [] h1 h2 ?_
  have := main_loopH hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 6 은 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code21b_exit (hw : Small w) {xs : List Int} (hv : Valid xs) :
    ∃ n m', evalC false w (rows code21b) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC code21b_impl (code21b_run hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

theorem code21b_solves (hw : Small w) : Solves w code21b := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := code21b_exit hw hv
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem code21b_length : hangulCount code21b = 21 ∧ code21b.count '\n' = 4 ∧ code21b.length = 28 := by decide +kernel

end Aheui

#print axioms Aheui.code21b_exit
#print axioms Aheui.code21b_solves
