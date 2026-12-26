import D2
/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (8) — 22자 코드 4
  샌투저샤뭉파빠쌴 / 븅서묳더벌하소 / 빠쳐샇써사쑿뿌
-/
namespace Aheui

def code22 : List Char :=
  ['샌','투','저','샤','뭉','파','빠','쌴','\n',
   '븅','서','묳','더','벌','하','소','\n',
   '빠','쳐','샇','써','사','쑿','뿌']

inductive N22 where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23
  deriving DecidableEq, Repr
open N22

def op22 : N22 → AOp
  | q0 => .sel .S
  | q1 => .read
  | q2 => .sel .S
  | q3 => .dup
  | q4 => .br
  | q5 => .dup
  | q6 => .mov .A
  | q7 => .dup
  | q8 => .sel .A
  | q9 => .sel .P
  | q10 => .sel .A
  | q11 => .mov .S
  | q12 => .mov .P
  | q13 => .sel .S
  | q14 => .swap
  | q15 => .halt
  | q16 => .cmp
  | q17 => .pnum
  | q18 => .sub
  | q19 => .sel .A
  | q20 => .push5
  | q21 => .sel .A
  | q22 => .add
  | q23 => .pchr

def nx22 : N22 → Bool → N22
  | q0, true => q1 | q0, false => q1
  | q1, true => q2 | q1, false => q2
  | q2, true => q3 | q2, false => q3
  | q3, true => q4 | q3, false => q4
  | q4, true => q5 | q4, false => q6
  | q5, true => q7 | q5, false => q8
  | q6, true => q9 | q6, false => q10
  | q7, true => q11 | q7, false => q11
  | q8, true => q7 | q8, false => q7
  | q9, true => q6 | q9, false => q6
  | q10, true => q12 | q10, false => q12
  | q11, true => q13 | q11, false => q13
  | q12, true => q14 | q12, false => q15
  | q13, true => q16 | q13, false => q16
  | q14, true => q7 | q14, false => q17
  | q15, true => q15 | q15, false => q15
  | q16, true => q18 | q16, false => q19
  | q17, true => q20 | q17, false => q10
  | q18, true => q21 | q18, false => q4
  | q19, true => q14 | q19, false => q14
  | q20, true => q22 | q20, false => q22
  | q21, true => q1 | q21, false => q1
  | q22, true => q23 | q22, false => q20
  | q23, true => q9 | q23, false => q9

def lv22 : N22 → Bool → Bool
  | q0, true => true | q0, false => false
  | q1, true => true | q1, false => false
  | q2, true => true | q2, false => false
  | q3, true => true | q3, false => false
  | q4, true => true | q4, false => true
  | q5, true => true | q5, false => true
  | q6, true => true | q6, false => true
  | q7, true => true | q7, false => false
  | q8, true => true | q8, false => false
  | q9, true => true | q9, false => false
  | q10, true => true | q10, false => false
  | q11, true => true | q11, false => false
  | q12, true => true | q12, false => true
  | q13, true => true | q13, false => false
  | q14, true => true | q14, false => true
  | q15, true => false | q15, false => false
  | q16, true => true | q16, false => true
  | q17, true => true | q17, false => true
  | q18, true => true | q18, false => true
  | q19, true => true | q19, false => false
  | q20, true => true | q20, false => false
  | q21, true => true | q21, false => false
  | q22, true => true | q22, false => true
  | q23, true => true | q23, false => false

def F22 : Flow := ⟨N22, q0, op22, nx22, lv22⟩
instance : DecidableEq F22.N := inferInstanceAs (DecidableEq N22)

def tab22 : List (Ctl × N22) :=
  [(⟨0, 0, .down, 1⟩, q0),
   (⟨1, 0, .down, 1⟩, q1),
   (⟨1, 0, .left, 1⟩, q1),
   (⟨0, 0, .down, 2⟩, q2),
   (⟨2, 0, .down, 2⟩, q3),
   (⟨2, 1, .right, 1⟩, q4),
   (⟨2, 1, .up, 1⟩, q4),
   (⟨2, 6, .left, 2⟩, q5),
   (⟨2, 3, .right, 2⟩, q6),
   (⟨2, 3, .right, 1⟩, q6),
   (⟨0, 6, .down, 1⟩, q7),
   (⟨0, 6, .up, 1⟩, q7),
   (⟨0, 6, .right, 1⟩, q7),
   (⟨1, 6, .up, 1⟩, q8),
   (⟨2, 2, .left, 1⟩, q9),
   (⟨2, 2, .up, 2⟩, q9),
   (⟨2, 4, .right, 1⟩, q10),
   (⟨2, 4, .up, 1⟩, q10),
   (⟨0, 7, .right, 1⟩, q11),
   (⟨2, 5, .right, 1⟩, q12),
   (⟨0, 0, .right, 2⟩, q13),
   (⟨0, 5, .down, 1⟩, q14),
   (⟨0, 5, .right, 2⟩, q14),
   (⟨1, 5, .up, 1⟩, q15),
   (⟨0, 2, .right, 2⟩, q16),
   (⟨0, 4, .left, 1⟩, q17),
   (⟨0, 1, .left, 1⟩, q18),
   (⟨0, 3, .right, 1⟩, q19),
   (⟨1, 4, .down, 1⟩, q20),
   (⟨1, 4, .right, 1⟩, q20),
   (⟨1, 1, .down, 1⟩, q21),
   (⟨1, 3, .left, 1⟩, q22),
   (⟨1, 2, .left, 1⟩, q23)]

theorem code22_impl : FImpl F22 code22 (fun k p => (k, p) ∈ tab22) :=
  tbl_impl (F := F22) (by decide +kernel) (by decide +kernel)

end Aheui
