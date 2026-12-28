import Early
import Blocked
/-! # 쓰지 않은 수가 남는 입력
  `상` 을 일찍 만나게 하는 입력(`early_sel`)을 고르되, 자릿수가 모두 1 3 5 7 가운데 하나인 세 자리 수는 하나도 쓰지 않게 한다.
  세기에 여유가 있어서 그런 수가 든 묶음의 선택을 포기해도 된다. -/
namespace Aheui

def odig (d : Int) : Bool := d == 1 || d == 3 || d == 5 || d == 7
/-- 남겨 둘 수: 세 자리이고 자릿수가 모두 1 3 5 7 가운데 하나 -/
def Res (v : Int) : Bool := odig (v / 100) && odig (v / 10 % 10) && odig (v % 10)
/-- 남겨 둘 수가 든 묶음 -/
def held (i : Nat) : Bool := Res (bs i) || Res (bs i + 1) || Res (bs i + 2) || Res (bs i + 3)

theorem held_even : ∀ i < 450, Res (bs i) = false ∧ Res (bs i + 2) = false := by decide +kernel

/-- 남겨 둘 묶음에서는 늘 짝수 둘을 고르고, 나머지 묶음의 선택만 a 로 정한다 -/
def pad : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, i, a => if held i then 1 + 6 * pad n (i+1) a else a % 6 + 6 * pad n (i+1) (a / 6)
/-- 선택이 남은 묶음의 수 -/
def left : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => if held i then left n (i+1) else left n (i+1) + 1

theorem left_val : left 444 0 = 396 := by decide +kernel

theorem pad_lt : ∀ n i a, pad n i a < 6^n := by
  intro n; induction n with
  | zero => intros; exact Nat.zero_lt_one
  | succ n ih =>
    intro i a
    have h1 := ih (i+1) a
    have h2 := ih (i+1) (a/6)
    unfold pad; rw [Nat.pow_succ]; split <;> omega

theorem pad_inj : ∀ n i a a', a < 6^(left n i) → a' < 6^(left n i) → pad n i a = pad n i a' → a = a' := by
  intro n; induction n with
  | zero => intro i a a' h h' _; simp [left] at h h'; omega
  | succ n ih =>
    intro i a a' h h' e
    unfold pad at e; unfold left at h h'
    split at e
    · rename_i hh; rw [if_pos hh] at h h'; exact ih _ _ _ h h' (by omega)
    · rename_i hh; rw [if_neg hh, Nat.pow_succ] at h h'
      have := ih _ _ _ (by omega) (by omega) (by omega : pad n (i+1) (a/6) = pad n (i+1) (a'/6))
      omega

theorem pad_res : ∀ n i a, i + n ≤ 450 → ∀ v ∈ bl n i (pad n i a), Res v = false := by
  intro n; induction n with
  | zero => intro i a _ v h; cases h
  | succ n ih =>
    intro i a hi v h
    obtain ⟨h1, h2⟩ := held_even i (by omega)
    unfold pad at h
    split at h
    · have e1 : (1 + 6 * pad n (i+1) a) % 6 = 1 := by omega
      have e2 : (1 + 6 * pad n (i+1) a) / 6 = pad n (i+1) a := by omega
      unfold bl at h; rw [e1, e2] at h
      rcases List.mem_cons.1 h with e | h
      · subst e; show Res (bs i + 0) = false; rw [Int.add_zero]; exact h1
      · rcases List.mem_cons.1 h with e | h
        · subst e; exact h2
        · exact ih _ _ (by omega) v h
    · rename_i hh
      have e2 : (a % 6 + 6 * pad n (i+1) (a/6)) / 6 = pad n (i+1) (a/6) := by omega
      unfold bl at h; rw [e2] at h
      have hh : held i = false := by simpa using hh
      unfold held at hh
      simp only [Bool.or_eq_false_iff] at hh
      obtain ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ := hh
      have all : ∀ q : Int, 0 ≤ q → q ≤ 3 → Res (bs i + q) = false := fun q h0 h3 => by
        have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
        rcases this with e | e | e | e <;> subst e
        · rw [Int.add_zero]; exact a0
        · exact a1
        · exact a2
        · exact a3
      obtain ⟨p1, p2, p3⟩ := pq_r ((a % 6 + 6 * pad n (i+1) (a/6)) % 6)
      rcases List.mem_cons.1 h with e | h
      · subst e; exact all _ p1 (by omega)
      · rcases List.mem_cons.1 h with e | h
        · subst e; exact all _ (by omega) p3
        · exact ih _ _ (by omega) v h

set_option exponentiation.threshold 2000 in
theorem numSpare : nS + (nX * 6^219 + 6^225 * nK nW) < 6^396 := by decide +kernel

theorem last_res : ∀ v ∈ bl 6 444 0, Res v = false := by decide +kernel
theorem ba_app {a} (h : a < 6^444) : ba a = bl 444 0 a ++ bl 6 444 0 := by
  show bl (444 + 6) 0 a = _
  rw [bl_app, Nat.div_eq_of_lt h]

variable {src : List Char}

/-- **쓰지 않은 수를 남기면서도 `상` 을 일찍 만나는 입력이 있다.** -/
theorem early_spare {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay A (fetch (rows src) k)) :
    ∃ a, a < 6^444 ∧ Early src a ∧ ∀ v ∈ ba a, Res v = false := by
  classical
  apply Classical.byContradiction
  intro hno
  have cd : Card (fun a : Nat => a < 6^396) (nS + (nX * NB + NA * nK nW)) :=
    (late_card h hc hok).comap (pad 444 0) (fun a _ => ⟨pad_lt _ _ _, fun he => hno ⟨_, pad_lt _ _ _, he, fun v hv => by
      rw [ba_app (pad_lt _ _ _)] at hv
      rcases List.mem_append.1 hv with h | h
      · exact pad_res 444 0 a (by omega) v h
      · exact last_res v h⟩⟩) (fun a a' h h' e => pad_inj 444 0 a a' (by rw [left_val]; exact h) (by rw [left_val]; exact h') e)
  have := cd.len (List.range (6^396)) List.nodup_range (fun a ha => List.mem_range.1 ha)
  rw [List.length_range] at this
  exact absurd numSpare (Nat.not_lt.2 this)

/-- 다다른 자리는 그때까지 읽은 앞부분 p 만으로 정해진다. 뒤에 무엇이 오든 같은 자리를 지나고, 그때까지의 출력도 같다. -/
theorem rch_prefix {A} {g : List (List Char)} (hok : ∀ k, Okay A (fetch g k)) {I k s l i} (h : Rch g I k s l i) :
    ∃ p o, I = p ++ i ∧ ∀ y n T, veval wrap64 g n start 0 [] (p ++ y) = some T → ∃ m T', veval wrap64 g m k s l y = some T' ∧ T = o ++ T' := by
  induction h with
  | st => exact ⟨[], [], rfl, fun y n T h => ⟨n, T, h, rfl⟩⟩
  | @go k s l i f out s' l' i' _ hi e ih =>
    obtain ⟨p, o, h1, h2⟩ := ih
    by_cases hr : fetch g k = .readChr
    · cases i with
      | nil => exact absurd rfl hi
      | cons c r =>
        rw [hr] at e; cases e
        refine ⟨p ++ [c], o, by rw [h1]; simp, fun y n T h => ?_⟩
        rw [List.append_assoc] at h
        obtain ⟨m, T', a, b⟩ := h2 _ _ _ h
        obtain ⟨m', T2, a', b'⟩ := vstep a (f := true) (o := []) (by rw [hr]; rfl)
        exact ⟨m', T2, a', by rw [b, b']; rfl⟩
    · obtain ⟨e1, e2⟩ := ex_inp (hok k) hr e
      subst e1
      refine ⟨p, o ++ out, h1, fun y n T h => ?_⟩
      obtain ⟨m, T', a, b⟩ := h2 _ _ _ h
      obtain ⟨m', T2, a', b'⟩ := vstep a (e2 y)
      exact ⟨m', T2, a', by rw [b, b']; simp⟩

end Aheui
#print axioms Aheui.early_spare
#print axioms Aheui.rch_prefix
