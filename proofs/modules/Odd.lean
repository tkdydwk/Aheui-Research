import Value
import Same
import Keep
/-! # 자릿수가 모두 홀수인 입력
  세 자리 수 88개이고 자릿수는 모두 1, 3, 5, 7, 9 이다. 숫자의 문자 코드는 홀수, 줄바꿈과 첫 줄의 `88` 은 짝수이다.
  y 는 몇 번째 수가 125가지 가운데 어느 것인지 정한다. 어느 두 숫자를 골라도, 그 둘의 합(차)과 나머지 글자가 모두 같으면서 답이 다른 입력이 두 가지 있다. -/
namespace Aheui

def dgt (n p : Nat) : Nat := if p = 0 then 1 + 2 * (n / 25) else if p = 1 then 1 + 2 * (n / 5 % 5) else 1 + 2 * (n % 5)
def num (n : Nat) : Nat := 100 * dgt n 0 + 10 * dgt n 1 + dgt n 2
/-- 입력으로 쓸 수 있는 y: 서로 다른 수 88개 -/
def Yy (y : Nat → Nat) : Prop := (∀ t, y t < 125) ∧ ∀ t t', t < 88 → t' < 88 → y t = y t' → t = t'
def ysOf (y : Nat → Nat) : List Int := (List.range 88).map fun t => (num (y t) : Int)
/-- i 번째 글자 -/
def lc (y : Nat → Nat) (i : Nat) : Char :=
  if i < 2 then '8' else if i = 2 ∨ (i - 3) % 4 = 3 then '\n' else digit (dgt (y ((i - 3) / 4)) ((i - 3) % 4))
/-- i 번째 글자가 숫자(자유로운 것)인가 -/
def kd (i : Nat) : Bool := decide (3 ≤ i ∧ (i - 3) % 4 ≠ 3)
def lt' (y : Nat → Nat) (i : Nat) : Int := ((lc y i).toNat : Int)

theorem num_rng {n} (h : n < 125) : 100 ≤ num n ∧ num n < 1000 := by unfold num dgt; simp only [if_true, Nat.one_ne_zero, if_false, show (2:Nat) ≠ 0 by decide, show (2:Nat) ≠ 1 by decide]; omega
theorem num_dig {n} (h : n < 125) : showNat (num n) = [digit (dgt n 0), digit (dgt n 1), digit (dgt n 2)] := by
  obtain ⟨a, b⟩ := num_rng h
  rw [show3 a b]
  have : num n / 100 = dgt n 0 ∧ num n / 10 % 10 = dgt n 1 ∧ num n % 10 = dgt n 2 := by
    unfold num dgt; simp only [if_true, Nat.one_ne_zero, if_false, show (2:Nat) ≠ 0 by decide, show (2:Nat) ≠ 1 by decide]; omega
  rw [this.1, this.2.1, this.2.2]
theorem num_inj {n m} (h : n < 125) (h' : m < 125) (e : num n = num m) : n = m := by
  unfold num dgt at e; simp only [if_true, Nat.one_ne_zero, if_false, show (2:Nat) ≠ 0 by decide, show (2:Nat) ≠ 1 by decide] at e; omega

theorem ys_mem {y v} : v ∈ ysOf y ↔ ∃ t, t < 88 ∧ v = num (y t) := by
  unfold ysOf; rw [List.mem_map]
  exact ⟨fun ⟨t, a, b⟩ => ⟨t, List.mem_range.1 a, b.symm⟩, fun ⟨t, a, b⟩ => ⟨t, List.mem_range.2 a, b.symm⟩⟩
theorem ys_valid {y} (h : Yy y) : Valid (ysOf y) := by
  refine ⟨by simp [ysOf], by simp [ysOf], fun x hx => ?_, ?_⟩
  · obtain ⟨t, _, rfl⟩ := ys_mem.1 hx; have := num_rng (h.1 t); omega
  · unfold ysOf List.Nodup; rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := 88)).imp_of_mem fun {a b} ha hb hab e => ?_
    have := h.2 a b (List.mem_range.1 ha) (List.mem_range.1 hb) (num_inj (h.1 a) (h.1 b) (by omega)); omega

theorem ys_text {y} (h : Yy y) : ∀ n, text ((List.range n).map fun t => (num (y t) : Int)) = (List.range (4 * n)).map fun i => lc y (i + 3) := by
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, text_app, ih, show 4 * (n+1) = 4*n+1+1+1+1 by omega]
    simp only [List.range_succ, List.map_append, List.append_assoc, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    congr 1
    show showInt ((num (y n) : Nat) : Int) ++ ['\n'] ++ [] = _
    rw [show showInt ((num (y n) : Nat) : Int) = showNat (num (y n)) from rfl, num_dig (h.1 n)]
    have e : ∀ p, p < 3 → lc y (4*n+p+3) = digit (dgt (y n) p) := fun p hp => by
      unfold lc; rw [if_neg (by omega), if_neg (by omega), show 4*n+p+3-3 = 4*n+p by omega, show (4*n+p)/4 = n by omega, show (4*n+p)%4 = p by omega]
    have e3 : lc y (4*n+1+1+1+3) = '\n' := by unfold lc; rw [if_neg (by omega), if_pos (by omega)]
    rw [e3, show 4*n+3 = 4*n+0+3 from rfl, e 0 (by omega), show 4*n+1+1+3 = 4*n+2+3 from rfl, e 2 (by omega), e 1 (by omega)]; rfl
theorem range3 {α} (f : Nat → α) (m) : (List.range (3 + m)).map f = f 0 :: f 1 :: f 2 :: (List.range m).map fun i => f (i + 3) := by
  rw [List.range_add, List.map_append, List.map_map]
  exact congrArg ([f 0, f 1, f 2] ++ ·) (List.map_congr_left fun i _ => by show f (3 + i) = _; rw [Nat.add_comm])
theorem ys_inp {y} (h : Yy y) : inputText (ysOf y) = (List.range 355).map (lc y) := by
  have e : showNat 88 = ['8', '8'] := by decide
  unfold inputText; rw [show (ysOf y).length = 88 by simp [ysOf], e]; unfold ysOf; rw [ys_text h, show 355 = 3 + 4 * 88 from rfl, range3]
  rfl
theorem ys_read {y} (h : Yy y) {i} (hi : i < 355) : (inputText (ysOf y)).drop i = lc y i :: (inputText (ysOf y)).drop (i+1) := by
  rw [ys_inp h, List.drop_eq_getElem_cons (by simp; omega)]; simp

theorem dgt_rng {n} (h : n < 125) (p) : dgt n p % 2 = 1 ∧ dgt n p ≤ 9 := by unfold dgt; split <;> (try split) <;> omega
theorem digit_code : ∀ d, d ≤ 9 → ((digit d).toNat : Int) = 48 + d := by decide
theorem lt_dig {y} (h : Yy y) {i} (hi : kd i = true) : lt' y i = 48 + dgt (y ((i-3)/4)) ((i-3)%4) := by
  have hi := of_decide_eq_true hi
  unfold lt' lc; rw [if_neg (by omega), if_neg (by omega), digit_code _ (dgt_rng (h.1 _) _).2]
/-- 처음 읽었을 때의 값 -/
def rdY (i : Nat) : Dat := if kd i then .fr i 1 0 else .con (if i < 2 then 56 else 10)
theorem rdY_val {y} (h : Yy y) (i) : (rdY i).val (lt' y) = lt' y i := by
  unfold rdY; split
  · rename_i hi; have := lt_dig h hi; have := dgt_rng (h.1 ((i-3)/4)) ((i-3)%4)
    show wrap64 (1 * lt' y i + 0) = _; unfold wrap64; omega
  · rename_i hi
    have hi : ¬ (3 ≤ i ∧ (i-3)%4 ≠ 3) := fun h => hi (decide_eq_true h)
    show (if i < 2 then (56:Int) else 10) = _
    unfold lt' lc; split
    · rfl
    · rw [if_pos (by omega)]; rfl
theorem lt_odd {y} (h : Yy y) {i} (hi : kd i = true) : lt' y i % 2 = 1 := by
  have := lt_dig h hi; have := dgt_rng (h.1 ((i-3)/4)) ((i-3)%4); omega

/-- 읽은 글자 넷 가운데 셋이 숫자이다. -/
theorem nk_kd : ∀ i, Keep.nk kd (3 + i) = i - i / 4 := by
  intro i; induction i with
  | zero => decide
  | succ i ih =>
    show Keep.nk kd (3 + i) + (if kd (3 + i) then 1 else 0) = _
    rw [ih]; unfold kd
    by_cases h : i % 4 = 3
    · rw [decide_eq_false (by omega)]; simp only [Bool.false_eq_true, if_false]; omega
    · rw [decide_eq_true (by omega)]; simp only [if_true]; omega
theorem kd_dig {g0} (h : 3 ≤ g0) (j) : 3 * j + 4 * Keep.nk kd g0 ≤ 4 * Keep.nk kd (g0 + j) + 3 := by
  obtain ⟨a, rfl⟩ := Nat.le.dest h
  rw [Nat.add_assoc, nk_kd, nk_kd]; omega

/-! ### 고른 입력 -/

/-- A 번째 수를 u, B 번째 수를 v 로, 나머지는 124, 123, … -/
def sw (A u B v : Nat) (t : Nat) : Nat := if t = A then u else if t = B then v else if t < 88 then 124 - t else 0
/-- 자릿수가 모두 1 이나 3 -/
def Cub (u : Nat) : Prop := u / 25 ≤ 1 ∧ u / 5 % 5 ≤ 1 ∧ u % 5 ≤ 1
theorem sw_y {A u B v} (hu : Cub u) (hv : Cub v) (h : A = B ∨ u ≠ v) : Yy (sw A u B v) := by
  unfold Cub at hu hv
  refine ⟨fun t => by unfold sw; split <;> (try split) <;> (try split) <;> omega, fun t t' h1 h2 e => ?_⟩
  unfold sw at e; rw [if_pos h1, if_pos h2] at e
  split at e <;> split at e <;> (try split at e) <;> (try split at e) <;> omega
/-- p 번째 자릿수만 e, 나머지는 r -/
def cu (p e r : Nat) : Nat := 25 * (if p = 0 then e else r) + 5 * (if p = 1 then e else r) + (if p = 2 then e else r)
def cu2 (p q a b : Nat) : Nat := 25 * (if p = 0 then a else if q = 0 then b else 0) + 5 * (if p = 1 then a else if q = 1 then b else 0) + (if p = 2 then a else if q = 2 then b else 0)
theorem cu_ok : ∀ p < 3, ∀ e < 2, ∀ r < 2, Cub (cu p e r) ∧ ∀ p' < 3, dgt (cu p e r) p' = 1 + 2 * (if p' = p then e else r) := by unfold Cub; decide
theorem cu2_cub : ∀ p < 3, ∀ q < 3, ∀ a < 2, ∀ b < 2, Cub (cu2 p q a b) := by unfold Cub; decide
theorem cu2_dgt : ∀ p < 3, ∀ q < 3, ∀ a < 2, ∀ b < 2, ∀ p' < 3, dgt (cu2 p q a b) p' = 1 + 2 * (if p' = p then a else if p' = q then b else 0) := by decide
theorem cu2_ok (p) (hp : p < 3) (q) (hq : q < 3) (a) (ha : a < 2) (b) (hb : b < 2) : Cub (cu2 p q a b) ∧ ∀ p' < 3, dgt (cu2 p q a b) p' = 1 + 2 * (if p' = p then a else if p' = q then b else 0) :=
  ⟨cu2_cub p hp q hq a ha b hb, cu2_dgt p hp q hq a ha b hb⟩

/-- 답이 다른 두 입력 -/
def Apart (y y' : Nat → Nat) : Prop := Yy y ∧ Yy y' ∧ ∃ t, t < 88 ∧ ∀ t', t' < 88 → y t' ≠ y' t
theorem Apart.no {y y' T} (h : Apart y y') (a : Accept (ysOf y) T) (a' : Accept (ysOf y') T) : False := by
  obtain ⟨h1, h2, t, ht, hn⟩ := h
  have hb : ∀ {y}, Yy y → ∀ v ∈ ysOf y, -1000 ≤ v ∧ v ≤ 1000 := fun h => (ys_valid h).2.2.1
  obtain ⟨t', a1, a2⟩ := ys_mem.1 (accept_mem a' a (hb h2) (hb h1) (by simp [ysOf]) _ (ys_mem.2 ⟨t, ht, rfl⟩))
  exact hn t' a1 (num_inj (h1.1 _) (h2.1 _) (by omega))

/-- 숫자 하나만 다른 두 입력 -/
theorem one_apart {i} (hi : kd i = true) (hl : i < 355) : ∃ y y', Apart y y' ∧ ∀ k, k ≠ i → lt' y k = lt' y' k := by
  have h := of_decide_eq_true hi
  have c0 := cu_ok ((i-3)%4) (by omega) 0 (by omega) 0 (by omega)
  have c1 := cu_ok ((i-3)%4) (by omega) 1 (by omega) 0 (by omega)
  generalize hA : (i-3)/4 = A
  have y0 := sw_y (A := A) (B := A) c0.1 c0.1 (.inl rfl)
  have y1 := sw_y (A := A) (B := A) c1.1 c1.1 (.inl rfl)
  refine ⟨_, _, ⟨y0, y1, A, by omega, fun t' ht' => ?_⟩, fun k hk => ?_⟩
  · have a := c0.2 ((i-3)%4) (by omega); have b := c1.2 ((i-3)%4) (by omega)
    have b1 := c1.1; unfold Cub at b1
    have e : sw A (cu ((i-3)%4) 1 0) A (cu ((i-3)%4) 1 0) A = cu ((i-3)%4) 1 0 := if_pos rfl
    rw [e]; unfold sw; split
    · intro e; rw [e, b] at a; simp at a
    · omega
  · by_cases hd : kd k = true
    · rw [lt_dig y0 hd, lt_dig y1 hd]
      have hd := of_decide_eq_true hd
      unfold sw; split
      · rw [c0.2 _ (by omega), c1.2 _ (by omega), if_neg (by omega), if_neg (by omega)]
      · rfl
    · have hd : ¬ (3 ≤ k ∧ (k-3)%4 ≠ 3) := fun h => hd (decide_eq_true h)
      unfold lt' lc; split
      · rfl
      · rw [if_pos (by omega), if_pos (by omega)]

/-- 두 숫자의 합(q = 1)이나 차(q = -1)와 나머지 글자가 모두 같은 두 입력 -/
theorem two_apart {i j} (hi : kd i = true) (hj : kd j = true) (li : i < 355) (lj : j < 355) (hne : i ≠ j) {q : Int} (hq : q = 1 ∨ q = -1) :
    ∃ y y', Apart y y' ∧ lt' y i + q * lt' y j = lt' y' i + q * lt' y' j ∧ ∀ k, k ≠ i → k ≠ j → lt' y k = lt' y' k := by
  have h := of_decide_eq_true hi; have h' := of_decide_eq_true hj
  obtain ⟨b, b', hb, hb', hs⟩ : ∃ b b' : Nat, b < 2 ∧ b' < 2 ∧ (2 * (0:Nat) + q * (2 * (b:Nat)) : Int) = 2 * (1:Nat) + q * (2 * (b':Nat)) := by
    rcases hq with rfl | rfl
    · exact ⟨1, 0, by omega, by omega, by decide⟩
    · exact ⟨0, 1, by omega, by omega, by decide⟩
  generalize hA : (i-3)/4 = A
  generalize hB : (j-3)/4 = B
  generalize hp : (i-3)%4 = p
  generalize hr : (j-3)%4 = r
  have hcon : ∀ {y y'} k, ¬ kd k = true → lt' y k = lt' y' k := fun k hd => by
    have hd : ¬ (3 ≤ k ∧ (k-3)%4 ≠ 3) := fun h => hd (decide_eq_true h)
    unfold lt' lc; split
    · rfl
    · rw [if_pos (by omega), if_pos (by omega)]
  by_cases hAB : A = B
  · subst hAB
    have hpr : p ≠ r := by omega
    have c0 := cu2_ok p (by omega) r (by omega) 0 (by omega) b hb
    have c1 := cu2_ok p (by omega) r (by omega) 1 (by omega) b' hb'
    have y0 := sw_y (A := A) (B := A) c0.1 c0.1 (.inl rfl)
    have y1 := sw_y (A := A) (B := A) c1.1 c1.1 (.inl rfl)
    have s0 : sw A (cu2 p r 0 b) A (cu2 p r 0 b) A = cu2 p r 0 b := if_pos rfl
    have s1 : sw A (cu2 p r 1 b') A (cu2 p r 1 b') A = cu2 p r 1 b' := if_pos rfl
    refine ⟨_, _, ⟨y0, y1, A, by omega, fun t' ht' => ?_⟩, ?_, fun k k1 k2 => ?_⟩
    · have a := c0.2 p (by omega); have b := c1.2 p (by omega)
      have b1 := c1.1; unfold Cub at b1
      rw [s1]; unfold sw; split
      · intro e; rw [e, b] at a; simp at a
      · omega
    · rw [lt_dig y0 hi, lt_dig y0 hj, lt_dig y1 hi, lt_dig y1 hj, hA, hB, hp, hr, s0, s1, c0.2 p (by omega), c0.2 r (by omega), c1.2 p (by omega), c1.2 r (by omega),
        if_pos rfl, if_pos rfl, if_neg (Ne.symm hpr), if_neg (Ne.symm hpr), if_pos rfl, if_pos rfl]
      rcases hq with rfl | rfl <;> push_cast <;> omega
    · by_cases hd : kd k = true
      · rw [lt_dig y0 hd, lt_dig y1 hd]
        have hd := of_decide_eq_true hd
        unfold sw; split
        · rw [c0.2 _ (by omega), c1.2 _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · rfl
      · exact hcon k hd
  · -- 다른 수에 있는 두 숫자
    have c0 := cu_ok p (by omega) 0 (by omega) 0 (by omega)
    have c1 := cu_ok p (by omega) 1 (by omega) 0 (by omega)
    have d0 := cu_ok r (by omega) b hb 1 (by omega)
    have d1 := cu_ok r (by omega) b' hb' 1 (by omega)
    have hne : ∀ {e e'}, (∀ p' < 3, dgt (cu p e 0) p' = 1 + 2 * (if p' = p then e else 0)) → (∀ p' < 3, dgt (cu r e' 1) p' = 1 + 2 * (if p' = r then e' else 1)) → cu p e 0 ≠ cu r e' 1 := by
      intro e e' h1 h2 h3
      obtain ⟨x, x1, x2, x3⟩ : ∃ x, x < 3 ∧ x ≠ p ∧ x ≠ r := by
        by_cases a : p ≠ 0 ∧ r ≠ 0
        · exact ⟨0, by omega, by omega, by omega⟩
        · by_cases a' : p ≠ 1 ∧ r ≠ 1
          · exact ⟨1, by omega, by omega, by omega⟩
          · exact ⟨2, by omega, by omega, by omega⟩
      have a := h1 x x1; have b := h2 x x1
      rw [h3, b, if_neg x2, if_neg x3] at a; omega
    have y0 := sw_y (A := A) (B := B) c0.1 d0.1 (.inr (hne c0.2 d0.2))
    have y1 := sw_y (A := A) (B := B) c1.1 d1.1 (.inr (hne c1.2 d1.2))
    have s0 : sw A (cu p 0 0) B (cu r b 1) A = cu p 0 0 := if_pos rfl
    have s1 : sw A (cu p 1 0) B (cu r b' 1) A = cu p 1 0 := if_pos rfl
    have t0 : sw A (cu p 0 0) B (cu r b 1) B = cu r b 1 := by unfold sw; rw [if_neg (Ne.symm hAB), if_pos rfl]
    have t1 : sw A (cu p 1 0) B (cu r b' 1) B = cu r b' 1 := by unfold sw; rw [if_neg (Ne.symm hAB), if_pos rfl]
    refine ⟨_, _, ⟨y0, y1, A, by omega, fun t' ht' => ?_⟩, ?_, fun k k1 k2 => ?_⟩
    · have a := c0.2 p (by omega); have b := c1.2 p (by omega)
      have b1 := c1.1; unfold Cub at b1
      rw [s1]; unfold sw; split
      · intro e; rw [e, b] at a; simp at a
      · split
        · exact Ne.symm (hne c1.2 d0.2)
        · omega
    · rw [lt_dig y0 hi, lt_dig y0 hj, lt_dig y1 hi, lt_dig y1 hj, hA, hB, hp, hr, s0, s1, t0, t1, c0.2 p (by omega), d0.2 r (by omega), c1.2 p (by omega), d1.2 r (by omega),
        if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
      rcases hq with rfl | rfl <;> push_cast <;> omega
    · by_cases hd : kd k = true
      · rw [lt_dig y0 hd, lt_dig y1 hd]
        have hd := of_decide_eq_true hd
        unfold sw; split
        · rw [c0.2 _ (by omega), c1.2 _ (by omega), if_neg (by omega), if_neg (by omega)]
        · split
          · rw [d0.2 _ (by omega), d1.2 _ (by omega), if_neg (by omega), if_neg (by omega)]
          · rfl
      · exact hcon k hd

/-! ### 첫 출력은 숫자 하나로 정해지지 않는다 -/

theorem srt_min : ∀ (l : List Int), l ≠ [] → ∃ h r, sort l = h :: r ∧ h ∈ l ∧ ∀ x ∈ l, h ≤ x := by
  intro l; induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    by_cases h0 : l = []
    · subst h0; exact ⟨a, [], rfl, by simp, by simp⟩
    · obtain ⟨h, r, e, h1, h2⟩ := ih h0
      show ∃ h' r', insertSorted a (sort l) = _ ∧ _
      rw [e]; unfold insertSorted
      by_cases ha : a ≤ h
      · rw [if_pos ha]; exact ⟨a, _, rfl, by simp, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; have := h2 x hx; omega⟩
      · rw [if_neg ha]; exact ⟨h, _, rfl, by simp [h1], fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact h2 x hx⟩
theorem ys_first {y T d} (h : Yy y) (ha : Accept (ysOf y) T) (hd : ∀ t, t < 88 → d ≤ dgt (y t) 0) (he : ∃ t, t < 88 ∧ dgt (y t) 0 = d) : ∃ r, T = digit d :: r := by
  obtain ⟨v, hv⟩ := acc ha
  obtain ⟨m, r, e, h1, h2⟩ := srt_min (ysOf y) (by simp [ysOf])
  obtain ⟨t, t1, rfl⟩ := ys_mem.1 h1
  obtain ⟨t', t2, rfl⟩ := he
  have h3 := h2 _ (ys_mem.2 ⟨t', t2, rfl⟩)
  have h4 := hd t t1
  have h5 : dgt (y t) 0 = dgt (y t') 0 := by
    have a1 := h.1 t; have a2 := h.1 t'
    unfold num dgt at h3; unfold dgt at h4 ⊢
    simp only [if_true, Nat.one_ne_zero, if_false, show (2:Nat) ≠ 0 by decide, show (2:Nat) ≠ 1 by decide] at h3 h4 ⊢; omega
  rw [e, text_cons', show showInt ((num (y t) : Nat) : Int) = showNat (num (y t)) from rfl, num_dig (h.1 t), h5] at hv
  cases T with
  | nil => cases v <;> simp [nlv] at hv
  | cons c T => simp only [List.cons_append, List.cons.injEq] at hv; exact ⟨T, by rw [hv.1]⟩
/-- 어느 글자 하나를 정해도, 첫 출력이 `1` 인 입력과 `3` 인 입력이 모두 있다. -/
theorem first_two (i : Nat) : ∃ y y', Yy y ∧ Yy y' ∧ lt' y i = lt' y' i ∧ (∀ T, Accept (ysOf y) T → ∃ r, T = '1' :: r) ∧ ∀ T, Accept (ysOf y') T → ∃ r, T = '3' :: r := by
  generalize hA : (i-3)/4 = A
  obtain ⟨B, hB, hAB⟩ : ∃ B, B < 88 ∧ A ≠ B := by by_cases h : A = 0; exact ⟨1, by omega, by omega⟩; exact ⟨0, by omega, h⟩
  have y0 : Yy (sw A 31 B 0) := sw_y (by unfold Cub; decide) (by unfold Cub; decide) (.inr (by decide))
  have y1 : Yy (sw A 31 B 25) := sw_y (by unfold Cub; decide) (by unfold Cub; decide) (.inr (by decide))
  refine ⟨_, _, y0, y1, ?_, fun T h => ?_, fun T h => ?_⟩
  · unfold lt' lc
    rw [hA, show sw A 31 B 0 A = 31 from if_pos rfl, show sw A 31 B 25 A = 31 from if_pos rfl]
  · exact ys_first (d := 1) y0 h (fun t _ => by unfold dgt; simp) ⟨B, hB, by unfold sw; rw [if_neg (Ne.symm hAB), if_pos rfl]; rfl⟩
  · refine ys_first (d := 3) y1 h (fun t ht => ?_) ⟨B, hB, by unfold sw; rw [if_neg (Ne.symm hAB), if_pos rfl]; rfl⟩
    unfold sw dgt; rw [if_pos rfl]; split
    · decide
    · split
      · decide
      · omega

end Aheui
#print axioms Aheui.two_apart
#print axioms Aheui.first_two
