import D2
/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (3) — 23자 코드 2 의 흐름도
  대벌뱡싀빠싼퓨멓 / 벙뮹텨퍄츄뻐써 / 샨하조쏳싸섷빠싼
-/
namespace Aheui

def codeB : List Char :=
  ['대','벌','뱡','싀','빠','싼','퓨','멓','\n',
   '벙','뮹','텨','퍄','츄','뻐','써','\n',
   '샨','하','조','쏳','싸','섷','빠','싼']

inductive NB where
  | m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8 | m9 | m10 | m11 | m12 | m13 | m14 | m15 | m16 | m17 | m18 | m19 | m20 | m21 | m22 | m23 | m24
  deriving DecidableEq, Repr
open NB

def opB : NB → AOp
  | m0 => .add
  | m1 => .sel .S
  | m2 => .cmp
  | m3 => .sub
  | m4 => .read
  | m5 => .read
  | m6 => .br
  | m7 => .dup
  | m8 => .mov .A
  | m9 => .mov .A
  | m10 => .mov .S
  | m11 => .sel .A
  | m12 => .dup
  | m13 => .sel .P
  | m14 => .mov .P
  | m15 => .swap
  | m16 => .swap
  | m17 => .sel .A
  | m18 => .dup
  | m19 => .pnum
  | m20 => .mov .S
  | m21 => .push5
  | m22 => .halt
  | m23 => .add
  | m24 => .pchr

def nxB : NB → Bool → NB
  | m0, true => m1 | m0, false => m1
  | m1, true => m2 | m1, false => m2
  | m2, true => m3 | m2, false => m4
  | m3, true => m5 | m3, false => m6
  | m4, true => m7 | m4, false => m7
  | m5, true => m8 | m5, false => m8
  | m6, true => m7 | m6, false => m9
  | m7, true => m10 | m7, false => m11
  | m8, true => m12 | m8, false => m12
  | m9, true => m13 | m9, false => m14
  | m10, true => m15 | m10, false => m15
  | m11, true => m7 | m11, false => m7
  | m12, true => m6 | m12, false => m6
  | m13, true => m9 | m13, false => m9
  | m14, true => m16 | m14, false => m17
  | m15, true => m18 | m15, false => m18
  | m16, true => m12 | m16, false => m19
  | m17, true => m14 | m17, false => m14
  | m18, true => m20 | m18, false => m13
  | m19, true => m21 | m19, false => m22
  | m20, true => m1 | m20, false => m1
  | m21, true => m23 | m21, false => m23
  | m22, true => m22 | m22, false => m22
  | m23, true => m24 | m23, false => m21
  | m24, true => m15 | m24, false => m15

def lvB : NB → Bool → Bool
  | m0, true => false | m0, false => true
  | m1, true => true | m1, false => false
  | m2, true => true | m2, false => true
  | m3, true => true | m3, false => true
  | m4, true => true | m4, false => false
  | m5, true => true | m5, false => false
  | m6, true => true | m6, false => true
  | m7, true => true | m7, false => true
  | m8, true => true | m8, false => false
  | m9, true => true | m9, false => true
  | m10, true => true | m10, false => false
  | m11, true => true | m11, false => false
  | m12, true => true | m12, false => false
  | m13, true => true | m13, false => false
  | m14, true => true | m14, false => true
  | m15, true => true | m15, false => true
  | m16, true => true | m16, false => true
  | m17, true => true | m17, false => false
  | m18, true => true | m18, false => true
  | m19, true => true | m19, false => true
  | m20, true => true | m20, false => false
  | m21, true => true | m21, false => false
  | m22, true => false | m22, false => false
  | m23, true => true | m23, false => true
  | m24, true => true | m24, false => false

def FB : Flow := ⟨NB, m0, opB, nxB, lvB⟩
instance : DecidableEq FB.N := inferInstanceAs (DecidableEq NB)

def tabB : List (Ctl × NB) :=
  [(⟨0, 0, .down, 1⟩, m0),
   (⟨2, 0, .up, 1⟩, m1),
   (⟨2, 0, .right, 1⟩, m1),
   (⟨2, 2, .right, 2⟩, m2),
   (⟨1, 2, .up, 1⟩, m3),
   (⟨0, 2, .down, 1⟩, m4),
   (⟨1, 0, .left, 2⟩, m5),
   (⟨1, 4, .right, 2⟩, m6),
   (⟨1, 4, .left, 1⟩, m6),
   (⟨0, 4, .right, 2⟩, m7),
   (⟨0, 4, .down, 2⟩, m7),
   (⟨0, 4, .right, 1⟩, m7),
   (⟨1, 6, .left, 1⟩, m8),
   (⟨2, 4, .up, 2⟩, m9),
   (⟨2, 4, .left, 1⟩, m9),
   (⟨0, 5, .right, 1⟩, m10),
   (⟨0, 3, .left, 1⟩, m11),
   (⟨1, 5, .left, 1⟩, m12),
   (⟨1, 5, .right, 2⟩, m12),
   (⟨2, 5, .right, 1⟩, m13),
   (⟨2, 5, .left, 1⟩, m13),
   (⟨2, 3, .left, 1⟩, m14),
   (⟨2, 3, .up, 1⟩, m14),
   (⟨0, 6, .right, 1⟩, m15),
   (⟨0, 6, .left, 1⟩, m15),
   (⟨1, 3, .up, 1⟩, m16),
   (⟨0, 3, .down, 1⟩, m17),
   (⟨2, 6, .down, 2⟩, m18),
   (⟨2, 6, .up, 2⟩, m18),
   (⟨1, 1, .left, 2⟩, m19),
   (⟨2, 7, .right, 1⟩, m20),
   (⟨0, 1, .down, 2⟩, m21),
   (⟨0, 1, .right, 1⟩, m21),
   (⟨2, 1, .up, 2⟩, m22),
   (⟨0, 0, .left, 1⟩, m23),
   (⟨0, 7, .left, 1⟩, m24)]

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
    RB old w m14 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    RB old w m9 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; cases old <;> (tau; tau; tau; exact h)
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    cases old <;> (tau; tau; exact h')

end Aheui
