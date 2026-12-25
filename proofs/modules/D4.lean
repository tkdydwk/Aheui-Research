import D3
/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (4) — 코드 B 의 정당성
-/
namespace Aheui
open NB

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

/-- ㅊ 에서 0 이 아닌 값 -/
theorem brT {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : RB old w m8 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : RB old w m5 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br hg hc]; simp [hv]

/-- ㅊ 에서 0 -/
theorem brF {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : RB old w m9 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : RB old w m5 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br hg hc]; simp

/-! ### 읽기 -/

theorem startB {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : RB old w m8 ⟨.S, [], [N], [], rest⟩ 1 out) : RB old w m0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC old w .read ⟨.S, [], [], [], inp⟩ c
      = some (true, [], ⟨.S, [], [N], [], rest⟩, Op.count .readNum old c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  cases old <;>
  · tau; tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau
    exact brT hN rfl (show (1:Nat) ≤ 2 by decide) h

theorem read_oneB (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : RB old w m5 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    RB old w m8 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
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
  have hread : ∀ k, stepC old w .read ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [y, ((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum old k 2) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ 1 < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  cases old <;>
  · tau; tau; tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_readB (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    RB old w m13 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    RB old w m8 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_oneB hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brF rfl (by decide) ?_
      have h' : RB old w m13 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      cases old <;> (tau; tau; tau; tau; tau; exact h')
    | cons z zs =>
      refine brT (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      have h' := ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)
      cases old <;> exact h'

end Aheui
