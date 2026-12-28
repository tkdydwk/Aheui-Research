import F8
/-!
  # 한글 21자 코드 6: 흐름도
  손 뺘뼈프셔쌘 / (빈 줄) / 하뭏더벌명 / 셔샿 쎠쓯 / 자텨 추싸뼈뱅
-/
namespace Aheui

def code21b : List Char :=
  ['손',' ','뺘','뼈','프','셔','쌘','\n',
   '\n',
   '하','뭏','더','벌','명','\n',
   '셔','샿',' ','쎠','쓯','\n',
   '자','텨',' ','추','싸','뼈','뱅']

inductive N21b where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24
  deriving DecidableEq, Repr
open N21b

def op21b : N21b → AOp
  | q0 => .sel .S
  | q1 => .cmp
  | q2 => .sub
  | q3 => .read
  | q4 => .read
  | q5 => .br
  | q6 => .dup
  | q7 => .mov .A
  | q8 => .dup
  | q9 => .mov .A
  | q10 => .mov .S
  | q11 => .sel .A
  | q12 => .sel .P
  | q13 => .sel .A
  | q14 => .swap
  | q15 => .mov .P
  | q16 => .dup
  | q17 => .swap
  | q18 => .swap
  | q19 => .pnum
  | q20 => .mov .S
  | q21 => .add
  | q22 => .halt
  | q23 => .pchr
  | q24 => .push5

def nx21b : N21b → Bool → N21b
  | q0, true => q1 | q0, false => q1
  | q1, true => q2 | q1, false => q3
  | q2, true => q4 | q2, false => q5
  | q3, true => q6 | q3, false => q6
  | q4, true => q7 | q4, false => q7
  | q5, true => q8 | q5, false => q9
  | q6, true => q5 | q6, false => q5
  | q7, true => q6 | q7, false => q6
  | q8, true => q10 | q8, false => q11
  | q9, true => q12 | q9, false => q13
  | q10, true => q14 | q10, false => q14
  | q11, true => q8 | q11, false => q8
  | q12, true => q9 | q12, false => q9
  | q13, true => q15 | q13, false => q15
  | q14, true => q16 | q14, false => q16
  | q15, true => q17 | q15, false => q17
  | q16, true => q18 | q16, false => q18
  | q17, true => q7 | q17, false => q19
  | q18, true => q20 | q18, false => q20
  | q19, true => q21 | q19, false => q22
  | q20, true => q0 | q20, false => q0
  | q21, true => q23 | q21, false => q24
  | q22, true => q22 | q22, false => q22
  | q23, true => q12 | q23, false => q12
  | q24, true => q21 | q24, false => q21

def lv21b : N21b → Bool → Bool
  | q0, true => true | q0, false => false
  | q1, true => true | q1, false => true
  | q2, true => true | q2, false => true
  | q3, true => true | q3, false => false
  | q4, true => true | q4, false => false
  | q5, true => true | q5, false => true
  | q6, true => true | q6, false => false
  | q7, true => true | q7, false => false
  | q8, true => true | q8, false => true
  | q9, true => true | q9, false => true
  | q10, true => true | q10, false => false
  | q11, true => true | q11, false => false
  | q12, true => true | q12, false => false
  | q13, true => true | q13, false => false
  | q14, true => true | q14, false => false
  | q15, true => true | q15, false => false
  | q16, true => true | q16, false => false
  | q17, true => true | q17, false => true
  | q18, true => true | q18, false => false
  | q19, true => true | q19, false => true
  | q20, true => true | q20, false => false
  | q21, true => true | q21, false => true
  | q22, true => false | q22, false => false
  | q23, true => true | q23, false => false
  | q24, true => true | q24, false => false

def F21b : Flow := ⟨N21b, q0, op21b, nx21b, lv21b⟩
instance : DecidableEq F21b.N := inferInstanceAs (DecidableEq N21b)

def tab21b : List (Ctl × N21b) :=
  [(⟨0, 0, .down, 1⟩, q0),
   (⟨0, 0, .right, 2⟩, q0),
   (⟨4, 0, .up, 1⟩, q1),
   (⟨4, 1, .right, 1⟩, q2),
   (⟨4, 6, .left, 1⟩, q3),
   (⟨4, 6, .left, 2⟩, q4),
   (⟨4, 3, .right, 2⟩, q5),
   (⟨4, 3, .left, 2⟩, q5),
   (⟨4, 5, .left, 1⟩, q6),
   (⟨4, 5, .right, 1⟩, q6),
   (⟨4, 4, .left, 2⟩, q7),
   (⟨4, 4, .up, 2⟩, q7),
   (⟨0, 3, .down, 1⟩, q8),
   (⟨0, 3, .left, 2⟩, q8),
   (⟨3, 3, .up, 1⟩, q9),
   (⟨3, 3, .right, 2⟩, q9),
   (⟨0, 6, .left, 2⟩, q10),
   (⟨0, 5, .right, 2⟩, q11),
   (⟨3, 1, .left, 2⟩, q12),
   (⟨3, 1, .down, 1⟩, q12),
   (⟨3, 0, .right, 2⟩, q13),
   (⟨0, 4, .left, 2⟩, q14),
   (⟨3, 4, .left, 2⟩, q15),
   (⟨0, 2, .left, 2⟩, q16),
   (⟨0, 4, .down, 2⟩, q17),
   (⟨0, 4, .right, 2⟩, q18),
   (⟨2, 4, .down, 2⟩, q19),
   (⟨0, 6, .right, 2⟩, q20),
   (⟨2, 2, .left, 2⟩, q21),
   (⟨2, 2, .left, 1⟩, q21),
   (⟨2, 0, .right, 2⟩, q22),
   (⟨2, 1, .left, 1⟩, q23),
   (⟨2, 3, .right, 1⟩, q24)]

theorem code21b_impl : FImpl F21b code21b (fun k p => (k, p) ∈ tab21b) :=
  tbl_impl (F := F21b) (by decide +kernel) (by decide +kernel)

end Aheui
