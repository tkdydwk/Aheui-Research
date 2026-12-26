import F5
/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (9) — 22자 코드 4 의 정당성
  코드 3 과 같은 일을 같은 차례로 한다. 글자만 두 개 적다.
-/
namespace Aheui
open N22

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev R22 (old : Bool) (w : Int → Int) (p : N22) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun old F22 w p t c out

theorem stepC_br22 {v : Int} {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c) :
    stepC old w .br t c = some (decide (v ≠ 0), [], t.put t.r l, Op.count .br old c ((t.put t.r l).get t.r).length) := by
  unfold stepC
  have h1 : ¬ c < (AOp.br).op.need := by show ¬ c < 1; omega
  rw [if_neg h1, hg]
  have h2 : ¬ (v :: l).length < (AOp.br).op.need := by show ¬ l.length + 1 < 1; omega
  rw [if_neg h2]
  simp only [AOp.run, hg, put_r, AOp.op]

theorem brT22 {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : R22 old w q5 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : R22 old w q4 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br22 hg hc]; simp [hv]

theorem brF22 {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : R22 old w q6 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : R22 old w q4 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br22 hg hc]; simp

theorem back22 : ∀ (P A : List Int) (i : List Char),
    R22 old w q12 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    R22 old w q6 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; cases old <;> (tau; tau; exact h)
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    cases old <;> (tau; tau; exact h')

/-! ### 읽기 -/

theorem start22 {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : R22 old w q5 ⟨.S, [], [N], [], rest⟩ 1 out) : R22 old w q0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC old w .read ⟨.S, [], [], [], inp⟩ c
      = some (true, [], ⟨.S, [], [N], [], rest⟩, Op.count .readNum old c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  cases old <;>
  · tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau; tau
    exact brT22 hN rfl (show (1:Nat) ≤ 2 by decide) h

theorem read_one22 (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : R22 old w q4 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    R22 old w q5 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
  have hcmp : ∀ k, 2 ≤ k → stepC old w .cmp ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩, Op.count .cmp old k 2) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 3 < 2; omega)]
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  have hsub : ∀ k, 2 ≤ k → stepC old w .sub ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩, Op.count .sub old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  have hread : ∀ k, stepC old w .read ⟨.A, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.A, y :: acc, [((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum old k (y :: acc).length) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ acc.length < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  cases old <;>
  · tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    tau
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_read22 (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    R22 old w q12 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    R22 old w q5 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_one22 hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brF22 rfl (by decide) ?_
      have h' : R22 old w q12 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      cases old <;> (tau; tau; tau; tau; exact h')
    | cons z zs =>
      refine brT22 (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      have h' := ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)
      cases old <;> exact h'

/-! ### 고르기 -/

theorem stepC_cmp22 {x z : Int} {A P : List Int} {i : List Char} :
    stepC old w .cmp ⟨.S, A, [x, z], P, i⟩ 2
      = some (true, [], ⟨.S, A, [if x ≤ z then 1 else 0], P, i⟩, 1) := by
  cases old <;> rfl

theorem cmp_big22 {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : R22 old w q14 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    R22 old w q16 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp22 ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brF22 rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; exact h)

theorem cmp_small22 {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : R22 old w q16 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    R22 old w q16 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp22 ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brT22 (by decide) rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; exact h)

theorem step22 {m b : Int} (hne : m ≠ b) {r P : List Int} {i : List Char}
    (h : R22 old w q14 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    R22 old w q14 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  have key : R22 old w q16 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out := by
    by_cases hab : m ≤ b
    · rw [if_pos hab, if_pos hab] at h
      exact cmp_small22 hab (cmp_big22 (by omega) h)
    · rw [if_neg hab, if_neg hab] at h
      exact cmp_big22 hab h
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; exact key)

theorem step_perm22 (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

theorem scan22 : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, R22 old w q17 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        R22 old w q14 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) h
  | cons b r ih =>
    intro a P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hp := step_perm22 a b r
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
      exact step22 hne (h3 i out (by simpa using h))

/-! ### 출력과 전체 -/

theorem print22 (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : R22 old w q12 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    R22 old w q17 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := back22 P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC old w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  cases old <;>
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ F22 w q23 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loop22 (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    R22 old w q12 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    cases old <;> (tau; tau; tau; tau; tau; exact CRun.halt rfl rfl)
  | succ n ih =>
    intro L hl hn d i
    cases L with
    | nil => cases hl
    | cons a r =>
      obtain ⟨m, Q, hp, hm, hr⟩ := scan22 (old := old) (w := w) r a [d] hn
      have hlen : Q.length = n := by
        have := hp.length_eq
        simp only [List.length_cons] at this hl; omega
      have h1 := ih Q.reverse (by simpa using hlen)
        ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
      have h2 := hr i (showInt m ++ '\n' :: text (sort Q.reverse)) (print22 hw (by simpa using h1))
      rw [sort_min hp hm, text_cons]
      cases old <;> (tau; exact h2)

theorem code22_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    R22 old w q0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine start22 (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_read22 hw xs [] h1 h2 ?_
  have := main_loop22 (old := old) hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 4 도 두 판 모두에서 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code22_both (hw : Small w) {xs : List Int} (hv : Valid xs) (old : Bool) :
    ∃ n m', evalC old w (rows code22) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC code22_impl (code22_run (old := old) hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

theorem code22_solves (hw : Small w) : Solves w code22 := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := code22_both hw hv false
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem code22_length : code22.length = 24 ∧ hangulCount code22 = 22 ∧ code22.count '\n' = 2 := by decide +kernel

end Aheui

#print axioms Aheui.code22_both
#print axioms Aheui.code22_solves
