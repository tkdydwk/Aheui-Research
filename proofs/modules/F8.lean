import F7
/-!
  # 한글 21자 코드 5: 정당성
  코드 3, 4 와 같은 비교를 같은 차례로 한다. 명세대로 세는 기계에서만 옳다.
-/
namespace Aheui
open N21

variable {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev R21 (w : Int → Int) (p : N21) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun false F21 w p t c out

theorem stepC_br21 {v : Int} {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c) :
    stepC false w .br t c = some (decide (v ≠ 0), [], t.put t.r l, Op.count .br false c ((t.put t.r l).get t.r).length) := by
  unfold stepC
  have h1 : ¬ c < (AOp.br).op.need := by show ¬ c < 1; omega
  rw [if_neg h1, hg]
  have h2 : ¬ (v :: l).length < (AOp.br).op.need := by show ¬ l.length + 1 < 1; omega
  rw [if_neg h2]
  simp only [AOp.run, hg, put_r, AOp.op]

theorem brT21 {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : R21 w p4 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : R21 w p3 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp [hv]

theorem brF21 {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : R21 w p5 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : R21 w p3 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp

theorem back21 : ∀ (P A : List Int) (i : List Char),
    R21 w p9 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    R21 w p5 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; tau; tau; tau; exact h
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    tau; tau; exact h'

/-! ### 읽기 -/

theorem start21 {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : R21 w p16 ⟨.S, [], [N], [], rest⟩ 1 out) : R21 w p0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC false w .read ⟨.A, [], [], [], inp⟩ c
      = some (true, [], ⟨.A, [N], [], [], rest⟩, Op.count .readNum false c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  · tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau; tau
    refine brT21 hN rfl (show (1:Nat) ≤ 2 by decide) ?_
    tau; tau; tau; exact h

theorem read_one21 (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : R21 w p3 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    R21 w p16 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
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

theorem phase_read21 (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    R21 w p9 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    R21 w p16 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_one21 hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brF21 rfl (by decide) ?_
      have h' : R21 w p9 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      tau; tau; tau; tau; tau; exact h'
    | cons z zs =>
      refine brT21 (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      have h' := ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)
      tau; tau; tau; exact h'

/-! ### 고르기 -/

theorem stepC_cmp21 {x z : Int} {A P : List Int} {i : List Char} :
    stepC false w .cmp ⟨.S, A, [x, z], P, i⟩ 2
      = some (true, [], ⟨.S, A, [if x ≤ z then 1 else 0], P, i⟩, 1) := by
  rfl

theorem cmp_big21 {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : R21 w p13 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    R21 w p16 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl rfl ?_
  refine brF21 rfl (Nat.le_refl _) ?_
  tau; tau; tau; tau; exact h

theorem cmp_small21 {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : R21 w p16 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    R21 w p16 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl rfl ?_
  refine brT21 (by decide) rfl (Nat.le_refl _) ?_
  tau; tau; tau; tau; tau; tau; tau; tau; tau; exact h

theorem step21 {m b : Int} (hne : m ≠ b) {r P : List Int} {i : List Char}
    (h : R21 w p13 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    R21 w p13 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  have key : R21 w p16 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out := by
    by_cases hab : m ≤ b
    · rw [if_pos hab, if_pos hab] at h
      exact cmp_small21 hab (cmp_big21 (by omega) h)
    · rw [if_neg hab, if_neg hab] at h
      exact cmp_big21 hab h
  tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; exact key

theorem step_perm21 (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

theorem scan21 : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, R21 w p17 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        R21 w p13 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl rfl h
  | cons b r ih =>
    intro a P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hp := step_perm21 a b r
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h2, h3⟩ := ih (if a ≤ b then a else b) ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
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
      exact step21 hne (h3 i out (by simpa using h))

/-! ### 출력과 전체 -/

theorem print21 (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : R21 w p9 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    R21 w p17 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := back21 P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC false w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add false k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ F21 w p21 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loop21 (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    R21 w p9 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    tau; tau; tau; exact CRun.halt rfl rfl
  | succ n ih =>
    intro L hl hn d i
    cases L with
    | nil => cases hl
    | cons a r =>
      obtain ⟨m, Q, hp, hm, hr⟩ := scan21 (w := w) r a [d] hn
      have hlen : Q.length = n := by
        have := hp.length_eq
        simp only [List.length_cons] at this hl; omega
      have h1 := ih Q.reverse (by simpa using hlen)
        ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
      have h2 := hr i (showInt m ++ '\n' :: text (sort Q.reverse)) (print21 hw (by simpa using h1))
      rw [sort_min hp hm, text_cons]
      tau; exact h2

theorem code21_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    R21 w p0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine start21 (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_read21 hw xs [] h1 h2 ?_
  have := main_loop21 hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 5 는 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code21_exit (hw : Small w) {xs : List Int} (hv : Valid xs) :
    ∃ n m', evalC false w (rows code21) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC code21_impl (code21_run hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

theorem code21_solves (hw : Small w) : Solves w code21 := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := code21_exit hw hv
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem code21_length : hangulCount code21 = 21 ∧ code21.count '\n' = 4 ∧ code21.length = 27 := by decide +kernel

end Aheui

#print axioms Aheui.code21_exit
#print axioms Aheui.code21_solves
