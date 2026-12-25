import D2
/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (6) — 24자 코드 3
  슌수뺘쌰쌴셯 / 뺘쎻쑨뻐서뮿더벌멍하퍄 / 자텨퓨초싸뼈뱅
-/
namespace Aheui

def codeC : List Char :=
  ['슌','수','뺘','쌰','쌴','셯','\n',
   '뺘','쎻','쑨','뻐','서','뮿','더','벌','멍','하','퍄','\n',
   '자','텨','퓨','초','싸','뼈','뱅']

inductive NC where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15 | c16 | c17 | c18 | c19 | c20 | c21 | c22 | c23 | c24
  deriving DecidableEq, Repr
open NC

def opC : NC → AOp
  | c0 => .sel .S
  | c1 => .cmp
  | c2 => .sub
  | c3 => .read
  | c4 => .read
  | c5 => .br
  | c6 => .dup
  | c7 => .mov .A
  | c8 => .dup
  | c9 => .mov .A
  | c10 => .mov .S
  | c11 => .sel .A
  | c12 => .sel .P
  | c13 => .sel .A
  | c14 => .swap
  | c15 => .mov .P
  | c16 => .dup
  | c17 => .swap
  | c18 => .mov .S
  | c19 => .dup
  | c20 => .pnum
  | c21 => .push5
  | c22 => .halt
  | c23 => .add
  | c24 => .pchr

def nxC : NC → Bool → NC
  | c0, true => c1 | c0, false => c1
  | c1, true => c2 | c1, false => c3
  | c2, true => c4 | c2, false => c5
  | c3, true => c6 | c3, false => c6
  | c4, true => c7 | c4, false => c7
  | c5, true => c8 | c5, false => c9
  | c6, true => c5 | c6, false => c5
  | c7, true => c6 | c7, false => c6
  | c8, true => c10 | c8, false => c11
  | c9, true => c12 | c9, false => c13
  | c10, true => c14 | c10, false => c14
  | c11, true => c8 | c11, false => c8
  | c12, true => c9 | c12, false => c9
  | c13, true => c15 | c13, false => c15
  | c14, true => c16 | c14, false => c16
  | c15, true => c17 | c15, false => c17
  | c16, true => c18 | c16, false => c18
  | c17, true => c19 | c17, false => c20
  | c18, true => c0 | c18, false => c0
  | c19, true => c10 | c19, false => c10
  | c20, true => c21 | c20, false => c22
  | c21, true => c23 | c21, false => c23
  | c22, true => c22 | c22, false => c22
  | c23, true => c24 | c23, false => c21
  | c24, true => c12 | c24, false => c12

def lvC : NC → Bool → Bool
  | c0, true => true | c0, false => false
  | c1, true => true | c1, false => true
  | c2, true => true | c2, false => true
  | c3, true => true | c3, false => false
  | c4, true => true | c4, false => false
  | c5, true => true | c5, false => true
  | c6, true => true | c6, false => false
  | c7, true => true | c7, false => false
  | c8, true => true | c8, false => true
  | c9, true => true | c9, false => true
  | c10, true => true | c10, false => false
  | c11, true => true | c11, false => false
  | c12, true => true | c12, false => false
  | c13, true => true | c13, false => false
  | c14, true => true | c14, false => true
  | c15, true => true | c15, false => false
  | c16, true => true | c16, false => false
  | c17, true => true | c17, false => true
  | c18, true => true | c18, false => false
  | c19, true => true | c19, false => false
  | c20, true => true | c20, false => true
  | c21, true => true | c21, false => false
  | c22, true => false | c22, false => false
  | c23, true => true | c23, false => true
  | c24, true => true | c24, false => false

def FC : Flow := ⟨NC, c0, opC, nxC, lvC⟩
instance : DecidableEq FC.N := inferInstanceAs (DecidableEq NC)

def tabC : List (Ctl × NC) :=
  [(⟨0, 0, .down, 1⟩, c0),
   (⟨0, 0, .right, 2⟩, c0),
   (⟨2, 0, .down, 2⟩, c1),
   (⟨2, 1, .right, 1⟩, c2),
   (⟨2, 6, .left, 1⟩, c3),
   (⟨2, 6, .left, 2⟩, c4),
   (⟨2, 3, .right, 2⟩, c5),
   (⟨2, 3, .left, 2⟩, c5),
   (⟨2, 5, .left, 1⟩, c6),
   (⟨2, 5, .right, 1⟩, c6),
   (⟨2, 4, .left, 2⟩, c7),
   (⟨1, 3, .up, 1⟩, c8),
   (⟨1, 3, .left, 1⟩, c8),
   (⟨0, 3, .down, 1⟩, c9),
   (⟨0, 3, .left, 2⟩, c9),
   (⟨1, 2, .left, 1⟩, c10),
   (⟨1, 2, .right, 2⟩, c10),
   (⟨1, 4, .right, 1⟩, c11),
   (⟨0, 5, .right, 2⟩, c12),
   (⟨0, 5, .down, 2⟩, c12),
   (⟨0, 1, .left, 2⟩, c13),
   (⟨2, 2, .down, 1⟩, c14),
   (⟨1, 1, .down, 1⟩, c15),
   (⟨0, 2, .down, 2⟩, c16),
   (⟨0, 2, .up, 2⟩, c16),
   (⟨1, 10, .left, 2⟩, c17),
   (⟨0, 4, .right, 2⟩, c18),
   (⟨1, 0, .right, 2⟩, c19),
   (⟨1, 8, .left, 2⟩, c20),
   (⟨1, 7, .left, 1⟩, c21),
   (⟨1, 7, .right, 1⟩, c21),
   (⟨1, 9, .right, 1⟩, c22),
   (⟨1, 6, .left, 1⟩, c23),
   (⟨1, 5, .left, 1⟩, c24)]

theorem codeC_impl : FImpl FC codeC (fun k p => (k, p) ∈ tabC) :=
  tbl_impl (F := FC) (by decide +kernel) (by decide +kernel)

end Aheui
