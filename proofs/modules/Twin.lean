import Trail
/-! # 나란히 가는 두 입력
  맨 앞 값의 사본끼리만 더하면 큐의 값이 저마다 두 배, 네 배, … 가 될 뿐이다. 숫자 하나만 8 만큼 다른 두 입력은 61바퀴 뒤에 64비트에서 같아지고,
  `ㅊ` 이 0 을 보는 것은 그보다 뒤이다. 그래서 두 입력은 그때까지 같은 길을 걷는다. 걸음 수, 넘침, 큐의 길이에 조건이 없다.
  큐에 0 이 섞여 있어도 같다. 0 은 두 입력에서 같은 자리에 있고 두 배를 해도 0 이다. -/
namespace Aheui

theorem not_t {b : Bool} (h : (!b) = true) : b = false := by cases b <;> first | rfl | cases h

/-- M 바퀴 더 돌면 두 값이 같아지고, 그 전에는 0 이 되지 않는다. -/
def Mt (M : Nat) (x y : Int) : Prop :=
  (wrap64 x = x ∧ wrap64 y = y) ∧ (2^M * (x - y)) % 2^64 = 0 ∧ (1 ≤ M → (2^(M-1) * x) % 2^64 ≠ 0 ∧ (2^(M-1) * y) % 2^64 ≠ 0)

theorem Mt.eq {x y} (h : Mt 0 x y) : x = y := by
  obtain ⟨⟨h1, h2⟩, h3, _⟩ := h
  unfold wrap64 at h1 h2; simp at h3; omega
theorem Mt.ne {M x y} (h : Mt (M+1) x y) : x ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨_, _, h⟩ := h
  have := h (by omega)
  constructor
  · intro e; subst e; exact this.1 (by simp)
  · intro e; subst e; exact this.2 (by simp)
theorem mul_wrap (a v : Int) : (a * wrap64 v) % 2^64 = (a * v) % 2^64 := by
  have : wrap64 v = v - 2^64 * ((v + 9223372036854775808) / 18446744073709551616) := by unfold wrap64; omega
  rw [this, Int.mul_sub, Int.mul_left_comm, Int.sub_mul_emod_self_left]
theorem wrap_wrap (v : Int) : wrap64 (wrap64 v) = wrap64 v := by unfold wrap64; omega
theorem Mt.dbl {M x y} (h : Mt (M+1) x y) : Mt M (wrap64 (x + x)) (wrap64 (y + y)) := by
  obtain ⟨_, h1, h2⟩ := h
  have h2 := h2 (by omega)
  refine ⟨⟨wrap_wrap _, wrap_wrap _⟩, ?_, fun hM => ?_⟩
  · rw [Int.mul_sub, Int.sub_emod, mul_wrap, mul_wrap, ← Int.sub_emod, ← Int.mul_sub]
    rw [Int.pow_succ] at h1
    rw [show (x + x - (y + y)) = 2 * (x - y) by omega, ← Int.mul_assoc]; exact h1
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h2 ⊢
    rw [mul_wrap, mul_wrap, show x + x = 2 * x by omega, show y + y = 2 * y by omega, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_succ]
    exact h2

/-- 새로 읽는 값은 둘이 같고, 남은 바퀴 안에 0 이 되지 않는다. -/
theorem Mt.same {M v} (hM : M ≤ 60) (h1 : wrap64 v = v) (h2 : v % 32 ≠ 0) : Mt M v v := by
  refine ⟨⟨h1, h1⟩, by simp, fun h => ?_⟩
  have key : (2^(M-1) * v) % 2^64 ≠ 0 := by
    intro h3
    have h4 : (2:Int)^64 = 2^(M-1) * 2^(65-M) := by rw [← Int.pow_add]; congr 1; omega
    rw [h4, Int.mul_emod_mul_of_pos _ _ (Int.pow_pos (by decide))] at h3
    have h5 : v % 2^(65-M) = 0 := by
      rcases Int.mul_eq_zero.1 h3 with h | h
      · exact absurd h (Int.ne_of_gt (Int.pow_pos (by decide)))
      · exact h
    have h6 : (2:Int)^(65-M) = 32 * 2^(60-M) := by rw [show (32:Int) = 2^5 by decide, ← Int.pow_add]; congr 1; omega
    rw [h6] at h5
    have := Int.emod_emod_of_dvd v (Int.dvd_mul_right 32 (2^(60-M)))
    rw [h5] at this; omega
  exact ⟨key, key⟩

/-- 입력의 글자는 32의 배수가 아니다 -/
def Okc (i : List Char) : Prop := ∀ c ∈ i, c.toNat % 32 ≠ 0 ∧ c.toNat < 1000

def twq (h : Nat) (v : Int × Int) (L R : List (Int × Int)) : List (Int × Int) := List.replicate h v ++ (L ++ R)

/-- 명령 하나: 방향, 맨 앞 값의 사본을 다 썼는가, 사본의 수, 나머지의 길이. md 이면 길이를 세지 않는다. -/
def ab1 (md : Bool) (c h : Nat) (z : Bool) (l : Nat) : Option (Bool × Bool × Nat × Nat) :=
  match c with
  | 0 => if Nat.ble 2 h then some (!z, false, h - 1, l) else some (!z, true, 0, l)
  | 1 => some (true, false, h, l + 1)
  | 2 => if Nat.ble 3 h then some (true, false, h - 2, l + 1) else if Nat.beq h 2 then some (true, true, 0, l + 1) else if !md && Nat.beq l 0 then some (false, false, h, l) else none
  | 3 => some (true, false, h + 1, l)
  | _ => some (true, false, h, l)

/-! ### 나란한 두 큐 -/

/-- 짝이 (hz 일 때) 둘 다 0 이거나 나란하다 -/
def Mz (hz : Bool) (M : Nat) (p : Int × Int) : Prop := (hz = true ∧ p = (0, 0)) ∨ Mt M p.1 p.2

structure TwZ (hz : Bool) (M : Nat) (z : Bool) (v : Int × Int) (L R : List (Int × Int)) : Prop where
  hd : if z then hz = true ∧ v = (0, 0) else Mt (M+1) v.1 v.2
  l : ∀ p ∈ L, Mz hz (M+1) p
  r : ∀ p ∈ R, Mz hz M p

theorem Mz.hd {hz M v} (h : Mz hz M v) : ∃ z : Bool, (if z then hz = true ∧ v = (0, 0) else Mt M v.1 v.2) ∧ (z = true → hz = true) := by
  rcases h with h | h
  · exact ⟨true, h, fun _ => h.1⟩
  · exact ⟨false, h, by simp⟩
theorem twz_next {hz M L R} (hL : ∀ p ∈ L, Mz hz (M+1) p) (hR : ∀ p ∈ R, Mz hz M p) :
    (L ++ R).map Prod.fst = (L ++ R).map Prod.snd ∨ ∃ M' z v L' R', M' ≤ M ∧ L ++ R = twq 1 v L' R' ∧ TwZ hz M' z v L' R' ∧ (z = true → hz = true) ∧ L.length + R.length = L'.length + R'.length + 1 := by
  cases L with
  | cons v L =>
    obtain ⟨z, h1, h2⟩ := (hL v (by simp)).hd
    exact .inr ⟨M, z, v, L, R, Nat.le_refl _, rfl, ⟨h1, fun p h => hL p (List.mem_cons_of_mem _ h), hR⟩, h2, by simp; omega⟩
  | nil =>
    cases M with
    | zero =>
      left
      refine List.map_congr_left fun p hp => ?_
      rcases hR p hp with h | h
      · rw [h.2]
      · exact h.eq
    | succ M =>
      cases R with
      | nil => left; rfl
      | cons v R =>
        obtain ⟨z, h1, h2⟩ := (hR v (by simp)).hd
        exact .inr ⟨M, z, v, R, [], by omega, by simp [twq], ⟨h1, fun p h => hR p (List.mem_cons_of_mem _ h), by simp⟩, h2, by simp⟩

/-- 명령 하나 뒤 -/
theorem twz_op {hz md M c h z l v L R I f ng h' l'} (hM : M ≤ 60) (hi : Okc I) (h1 : 1 ≤ h) (hl : md = false → l = L.length + R.length) (hT : TwZ hz M z v L R) (hh : ab1 md c h z l = some (f, ng, h', l')) :
    ∃ Q I', one c ((twq h v L R).map Prod.fst) I = (Q.map Prod.fst, I', f) ∧ one c ((twq h v L R).map Prod.snd) I = (Q.map Prod.snd, I', f) ∧ Okc I' ∧
      ∃ R1, (∀ p ∈ R1, Mz hz M p) ∧ (md = false → l' = L.length + R1.length) ∧ ((ng = true ∧ Q = L ++ R1) ∨ (ng = false ∧ 1 ≤ h' ∧ Q = twq h' v L R1)) := by
  have hv : (z = true ∧ v = (0, 0)) ∨ (z = false ∧ v.1 ≠ 0 ∧ v.2 ≠ 0) := by
    cases z with
    | true => exact .inl ⟨rfl, hT.hd.2⟩
    | false => exact .inr ⟨rfl, Mt.ne (show Mt (M+1) v.1 v.2 from hT.hd)⟩
  match c, hh with
  | 0, hh =>
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have x1 : one 0 ((twq (k+1) v L R).map Prod.fst) I = ((twq k v L R).map Prod.fst, I, !z) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, h, _⟩ <;> simp [twq, one, List.replicate_succ, *]
    have x2 : one 0 ((twq (k+1) v L R).map Prod.snd) I = ((twq k v L R).map Prod.snd, I, !z) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, _, h⟩ <;> simp [twq, one, List.replicate_succ, *]
    have hh : (if Nat.ble 2 (k+1) then some (!z, false, k+1-1, l) else some (!z, true, 0, l)) = some (f, ng, h', l') := hh
    split at hh
    · rename_i h2; have h2 := Nat.le_of_ble_eq_true h2
      cases hh
      exact ⟨_, I, x1, x2, hi, R, hT.r, hl, .inr ⟨rfl, by omega, rfl⟩⟩
    · rename_i h2
      cases hh
      have : k = 0 := by rcases Nat.eq_zero_or_pos k with h | h; exact h; exact absurd (Nat.ble_eq_true_of_le (by omega)) h2
      subst this
      exact ⟨_, I, x1, x2, hi, R, hT.r, hl, .inl ⟨rfl, by simp [twq]⟩⟩
  | 1, hh =>
    cases hh
    have rd : ∀ c : Int, wrap64 c = c → c % 32 ≠ 0 → ∀ p ∈ R ++ [(c, c)], Mz hz M p := fun c c1 c2 p hp => by
      rcases List.mem_append.1 hp with h | h
      · exact hT.r p h
      · rw [List.mem_singleton.1 h]; exact .inr (Mt.same hM c1 c2)
    cases I with
    | nil => exact ⟨twq h v L (R ++ [(-1, -1)]), [], by simp [twq, one], by simp [twq, one], hi, _, rd (-1) (by decide) (by decide), fun e => by rw [hl e]; simp; omega, .inr ⟨rfl, h1, rfl⟩⟩
    | cons ch I =>
      have hch := hi ch (by simp)
      exact ⟨twq h v L (R ++ [((ch.toNat : Int), (ch.toNat : Int))]), I, by simp [twq, one], by simp [twq, one], fun c hc => hi c (List.mem_cons_of_mem _ hc), _,
        rd (ch.toNat : Int) (by unfold wrap64; omega) (by omega), fun e => by rw [hl e]; simp; omega, .inr ⟨rfl, h1, rfl⟩⟩
  | 2, hh =>
    have hh : (if Nat.ble 3 h then some (true, false, h - 2, l + 1) else if Nat.beq h 2 then some (true, true, 0, l + 1) else if !md && Nat.beq l 0 then some (false, false, h, l) else none) = some (f, ng, h', l') := hh
    let u : Int × Int := (wrap64 (v.1 + v.1), wrap64 (v.2 + v.2))
    have dbl : ∀ k, one 2 ((twq (k+2) v L R).map Prod.fst) I = ((twq k v L (R ++ [u])).map Prod.fst, I, true) ∧ one 2 ((twq (k+2) v L R).map Prod.snd) I = ((twq k v L (R ++ [u])).map Prod.snd, I, true) := fun k =>
      ⟨by simp [twq, one, List.replicate_succ, u], by simp [twq, one, List.replicate_succ, u]⟩
    have hR : ∀ p ∈ R ++ [u], Mz hz M p := fun p hp => by
      rcases List.mem_append.1 hp with h | h
      · exact hT.r p h
      · rw [List.mem_singleton.1 h]
        cases z with
        | true => have := hT.hd; exact .inl ⟨this.1, by simp only [u]; rw [this.2]; rfl⟩
        | false => exact .inr (Mt.dbl (show Mt (M+1) v.1 v.2 from hT.hd))
    split at hh
    · rename_i h2; have h2 := Nat.le_of_ble_eq_true h2
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
      cases hh
      exact ⟨_, I, (dbl k).1, (dbl k).2, hi, _, hR, fun e => by rw [hl e]; simp; omega, .inr ⟨rfl, by omega, rfl⟩⟩
    · split at hh
      · rename_i h2; have h2 := Nat.eq_of_beq_eq_true h2
        subst h2; cases hh
        exact ⟨_, I, (dbl 0).1, (dbl 0).2, hi, _, hR, fun e => by rw [hl e]; simp; omega, .inl ⟨rfl, by simp [twq]⟩⟩
      · split at hh
        · rename_i n3 n2 h0
          cases hh
          rw [Bool.and_eq_true] at h0
          have h0' := hl (not_t h0.1)
          rw [Nat.eq_of_beq_eq_true h0.2] at h0'
          have eL : L = [] := List.length_eq_zero_iff.1 (by omega)
          have eR : R = [] := List.length_eq_zero_iff.1 (by omega)
          have : h = 1 := by
            have : ¬ 3 ≤ h := fun h => n3 (Nat.ble_eq_true_of_le h)
            have : h ≠ 2 := fun h => n2 (by rw [h]; rfl)
            omega
          subst this; subst eL; subst eR
          exact ⟨twq 1 v [] [], I, by simp [twq, one], by simp [twq, one], hi, [], by simp, hl, .inr ⟨rfl, Nat.le_refl _, rfl⟩⟩
        · cases hh
  | 3, hh =>
    cases hh
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    exact ⟨twq (k+2) v L R, I, by simp [twq, one, List.replicate_succ], by simp [twq, one, List.replicate_succ], hi, R, hT.r, hl, .inr ⟨rfl, by omega, rfl⟩⟩
  | k+4, hh => cases hh; exact ⟨twq h v L R, I, rfl, rfl, hi, R, hT.r, hl, .inr ⟨rfl, h1, rfl⟩⟩

end Aheui
#print axioms Aheui.twz_op
