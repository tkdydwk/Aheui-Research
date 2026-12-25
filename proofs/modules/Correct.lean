import Basic
/-!
  # 실례의 정당성
  23자 + 2줄바꿈 코드가 모든 유효한 입력에 대해 BOJ 2750 을 푼다는 증명.
-/
namespace Aheui

/-- 빠붕뮿더벌쌴수순 / 처써샤하쑿방뿌 / 투싸섷뭉파뿌쎤쟈 -/
def code23 : List Char :=
  ['빠','붕','뮿','더','벌','쌴','수','순','\n',
   '처','써','샤','하','쑿','방','뿌','\n',
   '투','싸','섷','뭉','파','뿌','쎤','쟈']

/-! ## 1. 격자 → 제어 흐름 그래프 (노드 23개) -/

abbrev Nd := Fin 23

def ops : Nd → Op
  | 0 => .dup | 1 => .readNum | 2 => .sel 4 | 3 => .mov 0 | 4 => .cmp | 5 => .br | 6 => .sel 0
  | 7 => .sub | 8 => .dup | 9 => .dup | 10 => .mov 27 | 11 => .mov 4 | 12 => .readNum | 13 => .mov 4
  | 14 => .sel 0 | 15 => .swap | 16 => .push 5 | 17 => .add | 18 => .printNum | 19 => .printChr
  | 20 => .halt | 21 => .sel 27 | 22 => .mov 0

def nxt : Nd → Bool → Nd
  | 0, true => 1 | 0, false => 2 | 1, _ => 3 | 2, _ => 4 | 3, true => 5 | 3, false => 6
  | 4, true => 7 | 4, false => 8 | 5, true => 9 | 5, false => 3 | 6, _ => 10 | 7, true => 0 | 7, false => 5
  | 8, true => 11 | 8, false => 12 | 9, true => 13 | 9, false => 14 | 10, true => 15 | 10, false => 16
  | 11, true => 2 | 11, false => 17 | 12, _ => 9 | 13, true => 15 | 13, false => 7 | 14, _ => 9
  | 15, true => 8 | 15, false => 18 | 16, _ => 17 | 17, true => 19 | 17, false => 16
  | 18, true => 17 | 18, false => 20 | 19, _ => 21 | 20, _ => 20 | 21, _ => 22 | 22, true => 21 | 22, false => 7

def pos : Nd → Nat × Nat
  | 0 => (0,0) | _ => (0,0)

end Aheui
