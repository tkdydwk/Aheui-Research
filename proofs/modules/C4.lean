import C3
/-!
  # 실례의 정당성 (4) — 본 증명
-/
namespace Aheui
open Nd

/-- 산술 결과의 정규화 w 가 작은 수를 바꾸지 않는다 (무한 정밀도, 64비트 모두 해당) -/
def Small (w : Int → Int) : Prop := ∀ v : Int, 0 ≤ v → v ≤ 1000 → w v = v

variable {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine Run.tau rfl rfl ?_)

theorem br_run {v : Int} {a l p : List Int} {i : List Char} :
    AOp.br.run w ⟨.S, a, v :: l, p, i⟩ = some (decide (v ≠ 0), [], ⟨.S, a, l, p, i⟩) := rfl

/-! ## 1단계: 읽기 -/

theorem phase_n {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest))
    (h : Run w n9 ⟨.S, [], [N], [], rest⟩ out) : Run w n0 ⟨.A, [], [], [], inp⟩ out := by
  tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.S, [], [N], [], rest⟩) rfl ?_ h
  show AOp.read.run w ⟨.S, [], [], [], inp⟩ = _
  simp only [AOp.run, hp]; rfl

/-- 카운터가 c (≥ 1) 일 때 수 하나를 읽고 5번 노드(ㅊ)에 닿는다. -/
theorem read_one (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : Run w n5 ⟨.S, y :: acc, [(c - 1 : Nat), (c - 1 : Nat)], [], text ys⟩ out) :
    Run w n9 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ out := by
  tau; tau; tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩) rfl ?_ ?_
  · show AOp.cmp.run w ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ = _
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  refine Run.tau (f := true) (t' := ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩) rfl ?_ ?_
  · show AOp.sub.run w ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ = _
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  tau
  refine Run.tau (f := true) (t' := ⟨.S, acc, [y, ((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩) rfl ?_ ?_
  · show AOp.read.run w ⟨.S, acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ = _
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  tau
  exact h

theorem phase_read (hw : Small w) : ∀ (ys : List Int) (acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    Run w n10 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ out →
    Run w n9 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_one hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine Run.tau (f := false) (t' := ⟨.S, y :: acc, [0], [], []⟩) rfl ?_ ?_
      · exact br_run
      tau; tau; tau; tau
      exact h
    | cons z zs =>
      refine Run.tau (f := true) (t' := ⟨.S, y :: acc, [((z :: zs).length : Int)], [], text (z :: zs)⟩) rfl ?_ ?_
      · refine br_run.trans ?_
        have : ((z :: zs).length : Int) ≠ 0 := by simp only [List.length_cons]; omega
        simp only [this, ne_eq, not_false_eq_true, decide_true]
      refine ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) ?_
      simpa using h

/-! ## 2단계: 최솟값 고르기 -/

/-- 맨 위의 두 수를 S 에 옮겨 비교하고 5번 노드에 닿는다. -/
theorem compare {a b : Int} {r P : List Int} {i : List Char}
    (h : Run w n5 ⟨.S, a :: b :: r, [if a ≤ b then 1 else 0], P, i⟩ out) :
    Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out := by
  tau; tau; tau; tau; tau
  exact h

/-- 15번 노드에서 한 번 뒤집어 비교를 준비한다. -/
theorem prep {a b : Int} {r P : List Int} {i : List Char}
    (h : Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out) :
    Run w n15 ⟨.A, a :: b :: r, [], P, i⟩ out := by
  tau; tau; tau; tau; tau; tau; tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.S, b :: a :: r, [], P, i⟩) rfl ?_ ?_
  · show AOp.br.run w ⟨.S, b :: a :: r, [if b ≤ b then 1 else 0], P, i⟩ = _
    rw [br_run, if_pos (Int.le_refl _)]; rfl
  tau; tau; tau; tau; tau
  exact h

/-- 큰 쪽이 맨 위에 있으면 통로로 보낸다. -/
theorem drop_big {a b : Int} (hab : ¬ a ≤ b) {r P : List Int} {i : List Char}
    (h : Run w n15 ⟨.A, b :: r, [], a :: P, i⟩ out) :
    Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out := by
  refine compare ?_
  refine Run.tau (f := false) (t' := ⟨.S, a :: b :: r, [], P, i⟩) rfl ?_ ?_
  · rw [if_neg hab]; exact br_run
  tau; tau; tau
  exact h

/-- 작은 쪽이 맨 위에 있으면 뒤집어서 다시 비교한다. -/
theorem flip {a b : Int} (hab : a < b) {r P : List Int} {i : List Char}
    (h : Run w n15 ⟨.A, a :: r, [], b :: P, i⟩ out) :
    Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out := by
  refine compare ?_
  refine Run.tau (f := true) (t' := ⟨.S, a :: b :: r, [], P, i⟩) rfl ?_ ?_
  · rw [if_pos (by omega)]; exact br_run
  tau; tau; tau; tau; tau
  exact drop_big (by omega) h

theorem phase_select : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, Run w n18 ⟨.A, [m], [], Q ++ P, i⟩ out → Run w n15 ⟨.A, a :: r, [], P, i⟩ out := by
  intro r
  induction r with
  | nil =>
    intro a P _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    tau
    exact h
  | cons b r ih =>
    intro a P hn
    have hn1 := List.nodup_cons.1 hn
    have hn2 := List.nodup_cons.1 hn1.2
    have hne : a ≠ b := fun e => hn1.1 (by simp [e])
    by_cases hab : a ≤ b
    · have hlt : a < b := by omega
      obtain ⟨m, Q, hp, hm, hr⟩ := ih a (b :: P)
        (List.nodup_cons.2 ⟨fun h => hn1.1 (List.mem_cons_of_mem _ h), hn2.2⟩)
      refine ⟨m, Q ++ [b], ?_, ?_, ?_⟩
      · have h1 : (m :: (Q ++ [b])).Perm (b :: (m :: Q)) := by
          have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [b])
          simpa using this
        exact h1.trans ((List.Perm.cons b hp).trans (List.Perm.swap a b r))
      · intro x hx
        have ha := hm a List.mem_cons_self
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact hm x (List.mem_cons_of_mem _ hx)
      · intro i out h
        exact prep (flip hlt (hr i out (by simpa using h)))
    · obtain ⟨m, Q, hp, hm, hr⟩ := ih b (a :: P) hn1.2
      refine ⟨m, Q ++ [a], ?_, ?_, ?_⟩
      · have h1 : (m :: (Q ++ [a])).Perm (a :: (m :: Q)) := by
          have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [a])
          simpa using this
        exact h1.trans (List.Perm.cons a hp)
      · intro x hx
        have hb := hm b List.mem_cons_self
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hm x hx
      · intro i out h
        exact prep (drop_big hab (hr i out (by simpa using h)))

/-! ## 3단계: 출력과 되돌리기 -/

theorem phase_back : ∀ (R A : List Int) (i : List Char),
    Run w n10 ⟨.A, R.reverse ++ A, [], [], i⟩ out → Run w n22 ⟨.P, A, [], R, i⟩ out := by
  intro R
  induction R with
  | nil => intro A i h; tau; tau; tau; tau; tau; exact h
  | cons x R ih =>
    intro A i h
    tau; tau
    exact ih (x :: A) i (by simpa using h)

theorem phase_print (hw : Small w) {m : Int} {R : List Int} {i : List Char}
    (h : Run w n10 ⟨.A, R.reverse, [], [], i⟩ out) :
    Run w n18 ⟨.A, [m], [], R, i⟩ (showInt m ++ '\n' :: out) := by
  refine Run.emit (f := true) (t' := ⟨.A, [], [], R, i⟩) rfl rfl ?_
  tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.A, [10], [], R, i⟩) rfl ?_ ?_
  · show AOp.add.run w ⟨.A, [5, 5], [], R, i⟩ = _
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  show Run w n19 _ (['\n'] ++ out)
  refine Run.emit (f := true) (t' := ⟨.A, [], [], R, i⟩) rfl rfl ?_
  tau
  exact phase_back R [] i (by simpa using h)

/-! ## 전체 -/

theorem main_loop (hw : Small w) : ∀ (n : Nat) (l : List Int), l.length = n → l.Nodup → ∀ i,
    Run w n10 ⟨.A, 0 :: l, [], [], i⟩ (text (sort l)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _ i
    have : l = [] := List.length_eq_zero_iff.1 hl
    subst this
    tau; tau; tau
    exact Run.halt rfl
  | succ n ih =>
    intro l hl hn i
    cases l with
    | nil => cases hl
    | cons a r =>
      tau
      obtain ⟨m, Q, hp, hm, hr⟩ := phase_select (w := w) r a [0] hn
      refine hr i _ ?_
      rw [sort_min hp hm, text_cons]
      refine phase_print hw ?_
      have e : (Q ++ [0]).reverse = 0 :: Q.reverse := by simp
      rw [e]
      have hlen : Q.length = n := by
        have := hp.length_eq
        simp only [List.length_cons] at this hl; omega
      refine ih Q.reverse (by simpa using hlen) ?_ i
      have := (hp.nodup_iff.2 hn)
      exact (List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 this).2

/-- 서로 다른 정수 N 개(1 ≤ N ≤ 1000)에 대해, 정답을 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code23_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    Run w n0 ⟨.A, [], [], [], inputText xs⟩ (text (sort xs)) := by
  refine phase_n (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) ?_
  refine phase_read hw xs [] h1 h2 ?_
  have := main_loop hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

theorem mem0_conc (xs : List Int) : mem0 xs = conc ⟨.A, [], [], [], inputText xs⟩ 0 := by
  unfold mem0 conc
  simp only [Mem.mk.injEq, and_true, true_and]
  refine ⟨rfl, ?_⟩
  funext i
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h4 : i = 4
    · simp [h4]
    · by_cases h27 : i = 27 <;> simp [h0, h4]

/-- **상한 (실례)**: 23자 + 줄바꿈 2개짜리 코드가 BOJ 2750 을 푼다. -/
theorem code23_solves (hw : Small w) : Solves w code23 := by
  intro xs hv
  obtain ⟨h1, h2, _, hn⟩ := hv
  obtain ⟨n, h⟩ := run_eval (code23_run hw xs h1 h2 hn) .down 1 0
  exact ⟨n, _, by rw [mem0_conc]; exact h, Or.inl rfl⟩

theorem code23_hangul : hangulCount code23 = 23 := by decide +kernel
theorem code23_newlines : code23.count '\n' = 2 := by decide +kernel
theorem code23_length : code23.length = 25 := rfl
theorem small_id : Small id := fun _ _ _ => rfl

end Aheui

#print axioms Aheui.code23_solves
