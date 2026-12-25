import Basic
/-!
  # 실례의 정당성 (1) — 격자에서 제어 흐름 그래프로
-/
namespace Aheui

/-- 빠붕뮿더벌쌴수순 / 처써샤하쑿방뿌 / 투싸섷뭉파뿌쎤쟈 : 한글 23자 + 줄바꿈 2개 -/
def code23 : List Char :=
  ['빠','붕','뮿','더','벌','쌴','수','순','\n',
   '처','써','샤','하','쑿','방','뿌','\n',
   '투','싸','섷','뭉','파','뿌','쎤','쟈']

inductive Nd where
  | n0 | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12 | n13 | n14 | n15 | n16 | n17
  | n18 | n19 | n20 | n21 | n22
  deriving DecidableEq, Repr
open Nd

def Nd.all : List Nd :=
  [n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22]

theorem Nd.mem_all (p : Nd) : p ∈ Nd.all := by cases p <;> decide

def ops : Nd → Op
  | n0 => .dup | n1 => .readNum | n2 => .sel 4 | n3 => .mov 0 | n4 => .cmp | n5 => .br | n6 => .sel 0
  | n7 => .sub | n8 => .dup | n9 => .dup | n10 => .mov 27 | n11 => .mov 4 | n12 => .readNum | n13 => .mov 4
  | n14 => .sel 0 | n15 => .swap | n16 => .push 5 | n17 => .add | n18 => .printNum | n19 => .printChr
  | n20 => .halt | n21 => .sel 27 | n22 => .mov 0

def nxt : Nd → Bool → Nd
  | n0, true => n1 | n0, false => n2
  | n1, true => n3 | n1, false => n22
  | n2, true => n4 | n2, false => n4
  | n3, true => n5 | n3, false => n6
  | n4, true => n7 | n4, false => n8
  | n5, true => n9 | n5, false => n3
  | n6, true => n10 | n6, false => n5
  | n7, true => n0 | n7, false => n5
  | n8, true => n11 | n8, false => n12
  | n9, true => n13 | n9, false => n14
  | n10, true => n15 | n10, false => n16
  | n11, true => n2 | n11, false => n17
  | n12, true => n9 | n12, false => n10
  | n13, true => n15 | n13, false => n7
  | n14, true => n9 | n14, false => n13
  | n15, true => n8 | n15, false => n18
  | n16, true => n17 | n16, false => n11
  | n17, true => n19 | n17, false => n16
  | n18, true => n17 | n18, false => n20
  | n19, true => n21 | n19, false => n21
  | n20, true => n10 | n20, false => n6
  | n21, true => n22 | n21, false => n18
  | n22, true => n21 | n22, false => n7

def pos : Nd → Nat × Nat
  | n0 => (0, 0) | n1 => (0, 1) | n2 => (0, 7) | n3 => (1, 1) | n4 => (2, 7) | n5 => (1, 0) | n6 => (1, 2)
  | n7 => (2, 0) | n8 => (2, 5) | n9 => (1, 6) | n10 => (1, 4) | n11 => (0, 5) | n12 => (1, 5) | n13 => (2, 6)
  | n14 => (0, 6) | n15 => (2, 4) | n16 => (0, 4) | n17 => (0, 3) | n18 => (2, 3) | n19 => (0, 2)
  | n20 => (1, 3) | n21 => (2, 2) | n22 => (2, 1)

/-- 방향을 새로 정하는 모음(ㅏㅑㅓㅕㅗㅛㅜㅠ)이면 그 방향과 걸음 -/
def setTurn (ch : Char) : Option (Dir × Nat) :=
  if isHangul ch then
    match (ch.toNat - 0xAC00) / 28 % 21 with
    | 0 => some (.right, 1) | 2 => some (.right, 2)
    | 4 => some (.left, 1)  | 6 => some (.left, 2)
    | 8 => some (.up, 1)    | 12 => some (.up, 2)
    | 13 => some (.down, 1) | 17 => some (.down, 2)
    | _ => none
  else none

theorem turn_of_set {ch : Char} {x : Dir × Nat} (h : setTurn ch = some x) (d : Dir) (s : Nat) :
    turn ch d s = x := by
  unfold setTurn at h
  unfold turn
  by_cases hh : isHangul ch = true
  · rw [if_pos hh] at h
    rw [if_pos hh]
    generalize (ch.toNat - 0xAC00) / 28 % 21 = m at h ⊢
    split at h
    all_goals first
      | (simp only [Option.some.injEq] at h; exact h)
      | (exact absurd h (by simp))
  · rw [if_neg hh] at h; exact absurd h (by simp)

/-- 노드 하나에 대한 유한 검사 -/
def nodeOK (g : List (List Char)) (p : Nd) : Bool :=
  match cellAt g (pos p).1 (pos p).2 with
  | none => false
  | some ch =>
    decide (opOf ch = ops p) &&
    match setTurn ch with
    | none => false
    | some (d, s) =>
      decide (advance g (pos p).1 (pos p).2 d s = pos (nxt p true)) &&
      decide (advance g (pos p).1 (pos p).2 d.rev s = pos (nxt p false))


#eval Nd.all.map (nodeOK (rows code23))
#eval Nd.all.map (fun p => (repr p, (cellAt (rows code23) (pos p).1 (pos p).2), (cellAt (rows code23) (pos p).1 (pos p).2).map opOf))
end Aheui
