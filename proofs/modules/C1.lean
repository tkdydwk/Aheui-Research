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
def setV (v : Nat) : Option (Dir × Nat) :=
    match v with
    | 0 => some (.right, 1) | 2 => some (.right, 2)
    | 4 => some (.left, 1)  | 6 => some (.left, 2)
    | 8 => some (.up, 1)    | 12 => some (.up, 2)
    | 13 => some (.down, 1) | 17 => some (.down, 2)
    | _ => none

theorem turnV_of_set {v : Nat} {x : Dir × Nat} (h : setV v = some x) (d : Dir) (s : Nat) :
    turnV v d s = x := by
  unfold setV at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · exact absurd h (by simp)

def setTurn (ch : Char) : Option (Dir × Nat) :=
  if isHangul ch then setV ((ch.toNat - 0xAC00) / 28 % 21) else none

theorem turn_of_set {ch : Char} {x : Dir × Nat} (h : setTurn ch = some x) (d : Dir) (s : Nat) :
    turn ch d s = x := by
  unfold setTurn at h
  unfold turn
  by_cases hh : isHangul ch = true
  · rw [if_pos hh] at h ⊢; exact turnV_of_set h d s
  · rw [if_neg hh] at h; exact absurd h (by simp)

/-- 빈칸을 건너뛰어 다음 글자에 닿는다. -/
def hop (g : List (List Char)) (d : Dir) (s : Nat) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _ => none
  | f+1, q =>
    match cellAt g q.1 q.2 with
    | some _ => some q
    | none => hop g d s f (advance g q.1 q.2 d s)

theorem hop_eval {g d s q'} : ∀ {f q}, hop g d s f q = some q' →
    ∃ n, ∀ w k m, eval w g (n + k) ⟨q.1, q.2, d, s⟩ m = eval w g k ⟨q'.1, q'.2, d, s⟩ m := by
  intro f
  induction f with
  | zero => intro q h; cases h
  | succ f ih =>
    intro q h
    unfold hop at h
    split at h
    · injection h with h; subst h; exact ⟨0, fun w k m => by rw [Nat.zero_add]⟩
    · rename_i hc
      obtain ⟨n, hn⟩ := ih h
      refine ⟨n + 1, fun w k m => ?_⟩
      have e : n + 1 + k = (n + k) + 1 := by omega
      rw [e, ← hn w k m]
      have hf : fetch g ⟨q.1, q.2, d, s⟩ = .nop := by simp only [fetch, hc]
      have hx : next g ⟨q.1, q.2, d, s⟩ true
          = ⟨(advance g q.1 q.2 d s).1, (advance g q.1 q.2 d s).2, d, s⟩ := by
        simp only [next, hc]; rfl
      simp only [eval, hf, exec, hx]
      cases eval w g (n + k) ⟨(advance g q.1 q.2 d s).1, (advance g q.1 q.2 d s).2, d, s⟩ m <;> simp

/-- 노드 하나에 대한 유한 검사 -/
def nodeOK (g : List (List Char)) (p : Nd) : Bool :=
  match cellAt g (pos p).1 (pos p).2 with
  | none => false
  | some ch =>
    decide (opOf ch = ops p) &&
    match setTurn ch with
    | none => false
    | some (d, s) =>
      decide (hop g d s 9 (advance g (pos p).1 (pos p).2 d s) = some (pos (nxt p true))) &&
      decide (hop g d.rev s 9 (advance g (pos p).1 (pos p).2 d.rev s) = some (pos (nxt p false)))

theorem all_ok : Nd.all.all (nodeOK (rows code23)) = true := by decide +kernel

theorem node_ok (p : Nd) : nodeOK (rows code23) p = true :=
  List.all_eq_true.1 all_ok p (Nd.mem_all p)

theorem grid_fetch (p : Nd) (d : Dir) (s : Nat) :
    fetch (rows code23) ⟨(pos p).1, (pos p).2, d, s⟩ = ops p := by
  have h := node_ok p
  unfold nodeOK at h
  unfold fetch
  split at h
  · cases h
  · rename_i ch hc
    simp only [hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- 노드 p 를 마치면 (빈칸 n 개를 지나) 노드 `nxt p f` 에 닿는다. -/
theorem grid_next (p : Nd) (f : Bool) (d : Dir) (s : Nat) : ∃ d' s' n, ∀ w k m,
    eval w (rows code23) (n + k) (next (rows code23) ⟨(pos p).1, (pos p).2, d, s⟩ f) m
      = eval w (rows code23) k ⟨(pos (nxt p f)).1, (pos (nxt p f)).2, d', s'⟩ m := by
  have h := node_ok p
  unfold nodeOK at h
  split at h
  · cases h
  · rename_i ch hc
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    split at h2
    · cases h2
    · rename_i d0 s0 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      unfold next
      simp only [hc, turn_of_set ht]
      cases f with
      | true => obtain ⟨n, hn⟩ := hop_eval h2.1; exact ⟨d0, s0, n, hn⟩
      | false => obtain ⟨n, hn⟩ := hop_eval h2.2; exact ⟨d0.rev, s0, n, hn⟩

theorem start_pos : start = ⟨(pos n0).1, (pos n0).2, .down, 1⟩ := rfl

end Aheui
