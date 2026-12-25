import D2
/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (3) — 23자 코드 B
  순샤도뺘명쌴하푸 / 자텨뷸츄싸뼈뱅 / 쑨샿멓쎠포쎃서빠
-/
namespace Aheui

def codeB : List Char :=
  ['순','샤','도','뺘','명','쌴','하','푸','\n',
   '자','텨','뷸','츄','싸','뼈','뱅','\n',
   '쑨','샿','멓','쎠','포','쎃','서','빠']

inductive NB where
  | m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8 | m9 | m10 | m11 | m12 | m13 | m14 | m15 | m16 | m17
  | m18 | m19 | m20 | m21 | m22 | m23
  deriving DecidableEq, Repr
open NB

def opB : NB → AOp
  | m0 => .sel .S | m1 => .cmp | m2 => .sub | m3 => .read | m4 => .read | m5 => .br | m6 => .dup | m7 => .mov .A
  | m8 => .dup | m9 => .mov .A | m10 => .mov .S | m11 => .sel .A | m12 => .sel .P | m13 => .mov .P | m14 => .swap
  | m15 => .swap | m16 => .sel .A | m17 => .dup | m18 => .pnum | m19 => .mov .S | m20 => .add | m21 => .halt
  | m22 => .pchr | m23 => .push5

def nxB : NB → Bool → NB
  | m0, _ => m1
  | m1, true => m2 | m1, false => m3
  | m2, true => m4 | m2, false => m5
  | m3, _ => m6
  | m4, _ => m7
  | m5, true => m8 | m5, false => m9
  | m6, _ => m5
  | m7, _ => m6
  | m8, true => m10 | m8, false => m11
  | m9, true => m12 | m9, false => m13
  | m10, _ => m14
  | m11, _ => m8
  | m12, _ => m9
  | m13, true => m15 | m13, false => m16
  | m14, _ => m17
  | m15, true => m7 | m15, false => m18
  | m16, _ => m13
  | m17, _ => m19
  | m18, true => m20 | m18, false => m21
  | m19, _ => m0
  | m20, true => m22 | m20, false => m23
  | m21, _ => m21
  | m22, _ => m12
  | m23, _ => m20

def lvB : NB → Bool → Bool
  | m1, _ | m2, _ | m5, _ | m8, _ | m9, _ | m13, _ | m14, _ | m15, _ | m18, _ | m20, _ => true
  | m21, _ => false
  | _, f => f

def FB : Flow := ⟨NB, m0, opB, nxB, lvB⟩
instance : DecidableEq FB.N := inferInstanceAs (DecidableEq NB)

def tabB : List (Ctl × NB) :=
  [(⟨0, 0, .down, 1⟩, m0), (⟨1, 0, .down, 1⟩, m1), (⟨1, 1, .right, 1⟩, m2), (⟨1, 6, .left, 1⟩, m3),
   (⟨1, 6, .left, 2⟩, m4), (⟨1, 3, .right, 2⟩, m5), (⟨1, 3, .left, 2⟩, m5), (⟨1, 5, .left, 1⟩, m6),
   (⟨1, 5, .right, 1⟩, m6), (⟨1, 4, .left, 2⟩, m7), (⟨1, 4, .up, 1⟩, m7), (⟨0, 3, .down, 2⟩, m8),
   (⟨0, 3, .right, 2⟩, m8), (⟨2, 3, .up, 2⟩, m9), (⟨2, 3, .right, 2⟩, m9), (⟨0, 5, .right, 2⟩, m10),
   (⟨0, 1, .left, 2⟩, m11), (⟨2, 1, .left, 2⟩, m12), (⟨2, 1, .left, 1⟩, m12), (⟨2, 5, .right, 2⟩, m13),
   (⟨2, 5, .left, 1⟩, m13), (⟨0, 7, .right, 2⟩, m14), (⟨2, 4, .left, 1⟩, m15), (⟨2, 6, .right, 1⟩, m16),
   (⟨2, 7, .down, 1⟩, m17), (⟨2, 7, .up, 1⟩, m17), (⟨0, 4, .down, 1⟩, m18), (⟨2, 0, .right, 1⟩, m19),
   (⟨0, 2, .left, 2⟩, m20), (⟨0, 2, .down, 2⟩, m20), (⟨0, 6, .right, 2⟩, m21), (⟨2, 2, .up, 1⟩, m22),
   (⟨1, 2, .down, 1⟩, m23)]

theorem codeB_impl : FImpl FB codeB (fun k p => (k, p) ∈ tabB) :=
  tbl_impl (F := FB) (by decide +kernel) (by decide +kernel)

/-! ## 실행 -/

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev RB (old : Bool) (w : Int → Int) (p : NB) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun old FB w p t c out

theorem stepC_br {v : Int} {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c) :
    stepC old w .br t c = some (decide (v ≠ 0), [], t.put t.r l, Op.count .br old c ((t.put t.r l).get t.r).length) := by
  unfold stepC
  have h1 : ¬ c < (AOp.br).op.need := by show ¬ c < 1; omega
  rw [if_neg h1, hg]
  have h2 : ¬ (v :: l).length < (AOp.br).op.need := by show ¬ l.length + 1 < 1; omega
  rw [if_neg h2]
  simp only [AOp.run, hg, put_r, AOp.op]

/-! ### 되돌리기 -/

theorem backB : ∀ (P A : List Int) (i : List Char),
    RB old w m13 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    RB old w m9 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; cases old <;> (tau; tau; tau; exact h)
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    cases old <;> (tau; tau; exact h')

end Aheui
