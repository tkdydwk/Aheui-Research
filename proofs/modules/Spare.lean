import Early
import Blocked
/-! # 쓰지 않은 수가 남는 입력
  이어 붙일 입력에 쓸 수들(P)을 비워 두고 입력을 고른다. P 의 수가 든 묶음은 선택을 정해 두고 나머지 묶음만 고르게 해도, 세기에 여유가 있다.
  `타` 는 자릿수가 모두 1 3 5 7 가운데 하나인 세 자리 수(`Res`)를, `다` 는 증명서에 쓰는 수(`Rv`, `Pick`)를 비워 둔다. -/
namespace Aheui

/-- 묶음 i 에서 j 번째 선택의 두 수가 모두 P 가 아니다 -/
def okj (P : Int → Bool) (i j : Nat) : Bool := !P (bs i + (pq j).1) && !P (bs i + (pq j).2)
/-- 그런 선택 -/
def slj (P : Int → Bool) (i : Nat) : Nat := ((List.range 6).find? (okj P i)).getD 0
def heldR (P : Int → Bool) (i : Nat) : Bool := !((List.range 6).all (okj P i))

/-- 비워 둔 수가 든 묶음의 선택은 정해 두고, 나머지 묶음의 선택만 a 로 정한다 -/
def padR (P : Int → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, i, a => if heldR P i then slj P i + 6 * padR P n (i+1) a else a % 6 + 6 * padR P n (i+1) (a / 6)
/-- 선택이 남은 묶음의 수 -/
def leftR (P : Int → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => if heldR P i then leftR P n (i+1) else leftR P n (i+1) + 1

/-- 묶음마다 P 가 아닌 선택이 있고, 고정한 마지막 묶음들에는 P 가 없다 -/
structure Fre (P : Int → Bool) : Prop where
  s : ∀ i < 450, slj P i < 6 ∧ okj P i (slj P i) = true
  e : ∀ v ∈ bl 6 444 0, P v = false

variable {P : Int → Bool}
theorem padR_lt (hP : Fre P) : ∀ n i a, i + n ≤ 450 → padR P n i a < 6^n := by
  intro n; induction n with
  | zero => intros; exact Nat.zero_lt_one
  | succ n ih =>
    intro i a hi
    have h1 := ih (i+1) a (by omega)
    have h2 := ih (i+1) (a/6) (by omega)
    have h3 := (hP.s i (by omega)).1
    unfold padR; rw [Nat.pow_succ]; split <;> omega
theorem padR_inj : ∀ n i a a', a < 6^(leftR P n i) → a' < 6^(leftR P n i) → padR P n i a = padR P n i a' → a = a' := by
  intro n; induction n with
  | zero => intro i a a' h h' _; simp [leftR] at h h'; omega
  | succ n ih =>
    intro i a a' h h' e
    unfold padR at e; unfold leftR at h h'
    split at e
    · rename_i hh; rw [if_pos hh] at h h'; exact ih _ _ _ h h' (by omega)
    · rename_i hh; rw [if_neg hh, Nat.pow_succ] at h h'
      have := ih _ _ _ (by omega) (by omega) (by omega : padR P n (i+1) (a/6) = padR P n (i+1) (a'/6))
      omega
theorem padR_res (hP : Fre P) : ∀ n i a, i + n ≤ 450 → ∀ v ∈ bl n i (padR P n i a), P v = false := by
  intro n; induction n with
  | zero => intro i a _ v h; cases h
  | succ n ih =>
    intro i a hi v h
    obtain ⟨s1, s2⟩ := hP.s i (by omega)
    have two : ∀ j, okj P i j = true → ∀ v, v = bs i + (pq j).1 ∨ v = bs i + (pq j).2 → P v = false := fun j hj v hv => by
      unfold okj at hj; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj
      rcases hv with rfl | rfl; exact hj.1; exact hj.2
    unfold padR at h
    split at h
    · unfold bl at h
      rw [show (slj P i + 6 * padR P n (i+1) a) % 6 = slj P i by omega, show (slj P i + 6 * padR P n (i+1) a) / 6 = padR P n (i+1) a by omega] at h
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact two _ s2 v (.inl h)
      · exact two _ s2 v (.inr h)
      · exact ih _ _ (by omega) v h
    · rename_i hh
      unfold bl at h
      rw [show (a % 6 + 6 * padR P n (i+1) (a/6)) % 6 = a % 6 by omega, show (a % 6 + 6 * padR P n (i+1) (a/6)) / 6 = padR P n (i+1) (a/6) by omega] at h
      have hh : (List.range 6).all (okj P i) = true := by unfold heldR at hh; simpa using hh
      have hj := List.all_eq_true.1 hh (a % 6) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact two _ hj v (.inl h)
      · exact two _ hj v (.inr h)
      · exact ih _ _ (by omega) v h

theorem ba_app {a} (h : a < 6^444) : ba a = bl 444 0 a ++ bl 6 444 0 := by
  show bl (444 + 6) 0 a = _
  rw [bl_app, Nat.div_eq_of_lt h]

/-- **P 의 수를 쓰지 않으면서 Q 인 입력이 있다.** Q 가 아닌 입력이 N 가지뿐이고, 고를 수 있는 입력은 그보다 많다. -/
theorem free_pick (hP : Fre P) {Q : Nat → Prop} {N} (cd : Card (fun a : Nat => a < 6^444 ∧ ¬ Q a) N) (hN : N < 6^(leftR P 444 0)) : ∃ a, a < 6^444 ∧ Q a ∧ ∀ v ∈ ba a, P v = false := by
  apply Classical.byContradiction
  intro hno
  have lt := fun a => padR_lt hP 444 0 a (by omega)
  have cd : Card (fun a : Nat => a < 6^(leftR P 444 0)) N :=
    cd.comap (padR P 444 0) (fun a _ => ⟨lt a, fun he => hno ⟨_, lt a, he, fun v hv => by
      rw [ba_app (lt a)] at hv
      rcases List.mem_append.1 hv with h | h
      · exact padR_res hP 444 0 a (by omega) v h
      · exact hP.e v h⟩⟩) (fun a a' h h' e => padR_inj 444 0 a a' h h' e)
  have := cd.len (List.range (6^(leftR P 444 0))) List.nodup_range (fun a ha => List.mem_range.1 ha)
  rw [List.length_range] at this
  exact absurd hN (Nat.not_lt.2 this)

/-! ### `타` 에서 비워 둘 수 -/

def odig (d : Int) : Bool := d == 1 || d == 3 || d == 5 || d == 7
/-- 남겨 둘 수: 세 자리이고 자릿수가 모두 1 3 5 7 가운데 하나 -/
def Res (v : Int) : Bool := odig (v / 100) && odig (v / 10 % 10) && odig (v % 10)
theorem fre_res : Fre Res := ⟨by decide +kernel, by decide +kernel⟩
theorem left_res : 396 ≤ leftR Res 444 0 := by decide +kernel
set_option exponentiation.threshold 2000 in
theorem numSpare : nS + (nX * 6^219 + 6^225 * nK nW) < 6^396 := by decide +kernel

variable {src : List Char}
/-- **쓰지 않은 수를 남기면서도 `상` 을 일찍 만나는 입력이 있다.** -/
theorem early_spare {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay A (fetch (rows src) k)) :
    ∃ a, a < 6^444 ∧ Early src a ∧ ∀ v ∈ ba a, Res v = false :=
  free_pick fre_res (late_card h hc hok) (Nat.lt_of_lt_of_le numSpare (Nat.pow_le_pow_right (by decide) left_res))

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
