import D2
/-!
  # 한글 21자 코드 5: 흐름도
  쏘싀쌓포 / 봉 하망두 / 토뿌숳쟈몋 / 차쑨쏘 / 빼퍼 손불쎤
-/
namespace Aheui

def code21 : List Char :=
  ['쏘','싀','쌓','포','\n',
   '봉',' ','하','망','두','\n',
   '토','뿌','숳','쟈','몋','\n',
   '차','쑨','쏘','\n',
   '빼','퍼',' ','손','불','쎤']

inductive N21 where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p15 | p16 | p17 | p18 | p19 | p20 | p21 | p22
  deriving DecidableEq, Repr
open N21

def op21 : N21 → AOp
  | p0 => .mov .A
  | p1 => .dup
  | p2 => .read
  | p3 => .br
  | p4 => .mov .S
  | p5 => .mov .A
  | p6 => .swap
  | p7 => .dup
  | p8 => .sel .P
  | p9 => .mov .P
  | p10 => .dup
  | p11 => .sel .S
  | p12 => .sel .A
  | p13 => .swap
  | p14 => .sel .A
  | p15 => .mov .S
  | p16 => .cmp
  | p17 => .pnum
  | p18 => .sub
  | p19 => .add
  | p20 => .halt
  | p21 => .pchr
  | p22 => .push5

def nx21 : N21 → Bool → N21
  | p0, true => p1 | p0, false => p2
  | p1, true => p3 | p1, false => p3
  | p2, true => p0 | p2, false => p0
  | p3, true => p4 | p3, false => p5
  | p4, true => p6 | p4, false => p7
  | p5, true => p8 | p5, false => p9
  | p6, true => p10 | p6, false => p11
  | p7, true => p4 | p7, false => p12
  | p8, true => p5 | p8, false => p5
  | p9, true => p13 | p9, false => p14
  | p10, true => p15 | p10, false => p15
  | p11, true => p16 | p11, false => p16
  | p12, true => p7 | p12, false => p7
  | p13, true => p11 | p13, false => p17
  | p14, true => p9 | p14, false => p9
  | p15, true => p11 | p15, false => p11
  | p16, true => p18 | p16, false => p7
  | p17, true => p19 | p17, false => p20
  | p18, true => p2 | p18, false => p3
  | p19, true => p21 | p19, false => p22
  | p20, true => p20 | p20, false => p20
  | p21, true => p8 | p21, false => p8
  | p22, true => p19 | p22, false => p19

def lv21 : N21 → Bool → Bool
  | p0, true => true | p0, false => true
  | p1, true => true | p1, false => false
  | p2, true => true | p2, false => false
  | p3, true => true | p3, false => true
  | p4, true => true | p4, false => true
  | p5, true => true | p5, false => true
  | p6, true => true | p6, false => true
  | p7, true => true | p7, false => true
  | p8, true => true | p8, false => false
  | p9, true => true | p9, false => true
  | p10, true => true | p10, false => false
  | p11, true => true | p11, false => false
  | p12, true => true | p12, false => false
  | p13, true => true | p13, false => true
  | p14, true => true | p14, false => false
  | p15, true => true | p15, false => false
  | p16, true => true | p16, false => true
  | p17, true => true | p17, false => true
  | p18, true => true | p18, false => true
  | p19, true => true | p19, false => true
  | p20, true => false | p20, false => false
  | p21, true => true | p21, false => false
  | p22, true => true | p22, false => false

def F21 : Flow := ⟨N21, p0, op21, nx21, lv21⟩
instance : DecidableEq F21.N := inferInstanceAs (DecidableEq N21)

def tab21 : List (Ctl × N21) :=
  [(⟨0, 0, .down, 1⟩, p0),
   (⟨0, 0, .up, 1⟩, p0),
   (⟨4, 0, .up, 1⟩, p1),
   (⟨1, 0, .down, 1⟩, p2),
   (⟨1, 0, .up, 1⟩, p2),
   (⟨3, 0, .up, 1⟩, p3),
   (⟨3, 0, .down, 1⟩, p3),
   (⟨3, 1, .right, 1⟩, p4),
   (⟨3, 1, .down, 1⟩, p4),
   (⟨3, 2, .left, 1⟩, p5),
   (⟨3, 2, .down, 1⟩, p5),
   (⟨4, 1, .down, 1⟩, p6),
   (⟨2, 1, .up, 1⟩, p7),
   (⟨2, 1, .down, 1⟩, p7),
   (⟨2, 1, .left, 2⟩, p7),
   (⟨2, 2, .up, 1⟩, p8),
   (⟨2, 2, .left, 2⟩, p8),
   (⟨0, 2, .down, 1⟩, p9),
   (⟨0, 2, .right, 1⟩, p9),
   (⟨4, 0, .left, 1⟩, p10),
   (⟨4, 3, .right, 1⟩, p11),
   (⟨4, 3, .up, 1⟩, p11),
   (⟨4, 3, .left, 2⟩, p11),
   (⟨0, 1, .up, 1⟩, p12),
   (⟨0, 3, .right, 1⟩, p13),
   (⟨0, 1, .left, 1⟩, p14),
   (⟨4, 5, .left, 1⟩, p15),
   (⟨2, 3, .up, 1⟩, p16),
   (⟨1, 3, .down, 1⟩, p17),
   (⟨2, 0, .right, 2⟩, p18),
   (⟨1, 4, .right, 1⟩, p19),
   (⟨1, 4, .down, 1⟩, p19),
   (⟨1, 2, .left, 1⟩, p20),
   (⟨2, 4, .down, 1⟩, p21),
   (⟨4, 4, .up, 1⟩, p22)]

theorem code21_impl : FImpl F21 code21 (fun k p => (k, p) ∈ tab21) :=
  tbl_impl (F := F21) (by decide +kernel) (by decide +kernel)

end Aheui
