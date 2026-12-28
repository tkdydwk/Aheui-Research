import StackD
/-! # 정리 S (7): 입력으로 쓰는 문장 -/
namespace Aheui

theorem show3 {m : Nat} (h1 : 100 ≤ m) (h2 : m < 1000) : showNat m = [digit (m / 100), digit (m / 10 % 10), digit (m % 10)] := by
  obtain ⟨k, e⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  subst e
  unfold showNat
  have a1 : ¬ (k + 3 < 10) := by omega
  have a2 : ¬ ((k + 3) / 10 < 10) := by omega
  have a3 : (k + 3) / 100 < 10 := by omega
  have a4 : (k + 3) / 10 / 10 = (k + 3) / 100 := by omega
  simp only [showNatAux, if_neg a1, if_neg a2, a4, if_pos a3]; simp

theorem digit_inj {a b : Nat} (ha : a < 10) (hb : b < 10) (h : digit a = digit b) : a = b := by
  have : ∀ a < 10, ∀ b < 10, digit a = digit b → a = b := by decide
  exact this a ha b hb h

theorem show3_inj {m m' : Nat} (h1 : 100 ≤ m) (h2 : m < 1000) (h1' : 100 ≤ m') (h2' : m' < 1000) (h : showNat m = showNat m') : m = m' := by
  rw [show3 h1 h2, show3 h1' h2'] at h
  simp only [List.cons.injEq, and_true] at h
  have a := digit_inj (by omega) (by omega) h.1
  have b := digit_inj (by omega) (by omega) h.2.1
  have c := digit_inj (by omega) (by omega) h.2.2
  omega

def DA (v : Int) : Prop := -999 ≤ v ∧ v ≤ -100
def DB (v : Int) : Prop := 100 ≤ v ∧ v ≤ 999

theorem showA {v : Int} (h : DA v) : ∃ m : Nat, v = -(m : Int) ∧ 100 ≤ m ∧ m < 1000 ∧ showInt v = '-' :: showNat m := by
  obtain ⟨h1, h2⟩ := h
  cases v with
  | ofNat n => simp at h2; omega
  | negSucc n => exact ⟨n+1, by omega, by omega, by omega, rfl⟩

theorem showB {v : Int} (h : DB v) : ∃ m : Nat, v = (m : Int) ∧ 100 ≤ m ∧ m < 1000 ∧ showInt v = showNat m := by
  obtain ⟨h1, h2⟩ := h
  cases v with
  | ofNat n => exact ⟨n, rfl, by simp at h1; omega, by simp at h2; omega, rfl⟩
  | negSucc n => omega

structure Dom (D : Int → Prop) (c : Nat) : Prop where
  len : ∀ v, D v → (showInt v).length = c
  inj : ∀ v v', D v → D v' → showInt v = showInt v' → v = v'

theorem domA : Dom DA 4 := by
  constructor
  · intro v h; obtain ⟨m, _, a, b, e⟩ := showA h; rw [e, show3 a b]; rfl
  · intro v v' h h' e
    obtain ⟨m, e0, a, b, e1⟩ := showA h; obtain ⟨m', e0', a', b', e1'⟩ := showA h'
    rw [e1, e1'] at e; simp only [List.cons.injEq, true_and] at e
    rw [e0, e0', show3_inj a b a' b' e]

theorem domB : Dom DB 3 := by
  constructor
  · intro v h; obtain ⟨m, _, a, b, e⟩ := showB h; rw [e, show3 a b]; rfl
  · intro v v' h h' e
    obtain ⟨m, e0, a, b, e1⟩ := showB h; obtain ⟨m', e0', a', b', e1'⟩ := showB h'
    rw [e1, e1'] at e
    rw [e0, e0', show3_inj a b a' b' e]

theorem text_cons' (y : Int) (ys : List Int) : text (y :: ys) = showInt y ++ '\n' :: text ys := by simp [text]
theorem text_app (a b : List Int) : text (a ++ b) = text a ++ text b := by simp [text]

theorem Dom.text_len {D c} (d : Dom D c) : ∀ xs : List Int, (∀ x ∈ xs, D x) → (text xs).length = xs.length * (c+1) := by
  intro xs
  induction xs with
  | nil => intro _; simp [text]
  | cons x xs ih =>
    intro h
    rw [text_cons', List.length_append, List.length_cons, ih (fun y hy => h y (by simp [hy])), d.len x (h x (by simp)), List.length_cons, Nat.add_mul]
    omega

theorem Dom.text_inj {D c} (d : Dom D c) : ∀ xs ys : List Int, xs.length = ys.length → (∀ x ∈ xs, D x) → (∀ x ∈ ys, D x) → text xs = text ys → xs = ys := by
  intro xs
  induction xs with
  | nil => intro ys h _ _ _; cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    intro ys h hx hy e
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [text_cons', text_cons'] at e
      have dx := hx x (by simp); have dy := hy y (by simp)
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [d.len x dx, d.len y dy])
      rw [d.inj x y dx dy e1, ih ys (by simpa using h) (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) (by simpa using e2)]

theorem text_nl (l : List Int) : NL (text l) := by
  rcases List.eq_nil_or_concat l with e | ⟨l', x, e⟩
  · subst e; exact .inl rfl
  · subst e; right; refine ⟨text l' ++ showInt x, ?_⟩; simp [text]

/-! ### 숫자가 다섯 개 이어지지 않는다 -/

theorem d4_nil : D4 [] := by intro j h; rw [List.suffix_nil.1 h]; simp [takeDigits]

theorem d4_line {p i : List Char} (hp : p.length ≤ 4) (h : D4 i) : D4 (p ++ '\n' :: i) := by
  induction p with
  | nil =>
    intro j hj
    rcases List.suffix_cons_iff.1 hj with e | e
    · subst e; have := (td []); simp [takeDigits]
    · exact h j e
  | cons c p ih =>
    intro j hj
    rcases List.suffix_cons_iff.1 hj with e | e
    · subst e
      obtain ⟨a, b, _, h2, h3⟩ := td (c :: p)
      show (takeDigits (c :: p ++ '\n' :: i)).1.length ≤ 4
      rw [h3 i]; simp only at h2 ⊢; omega
    · exact ih (by simp at hp; omega) j e

theorem d4_text {D c} (d : Dom D c) (hc : c ≤ 4) {i} (h : D4 i) : ∀ xs : List Int, (∀ x ∈ xs, D x) → D4 (text xs ++ i) := by
  intro xs
  induction xs with
  | nil => intro _; simpa [text] using h
  | cons x xs ih =>
    intro hx
    rw [text_cons', List.append_assoc]
    exact d4_line (by rw [d.len x (hx x (by simp))]; exact hc) (ih (fun y hy => hx y (by simp [hy])))

/-! ### 두 수열 -/

def bit (a i : Nat) : Int := if a.testBit i then 1 else 0
def aL (a : Nat) : List Int := (List.range 450).map fun i : Nat => -999 + 2 * (i : Int) + bit a i
def bL (b : Nat) : List Int := (List.range 450).map fun i : Nat => 100 + 2 * (i : Int) + bit b i

theorem bit01 (a i) : bit a i = 0 ∨ bit a i = 1 := by unfold bit; split <;> simp

theorem aL_dom (a) : ∀ x ∈ aL a, DA x := by
  intro x hx; obtain ⟨i, hi, e⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hi; have := bit01 a i; unfold DA; omega
theorem bL_dom (a) : ∀ x ∈ bL a, DB x := by
  intro x hx; obtain ⟨i, hi, e⟩ := List.mem_map.1 hx
  have := List.mem_range.1 hi; have := bit01 a i; unfold DB; omega

theorem bits_inj {a a' : Nat} (h : a < 2^450) (h' : a' < 2^450) (e : ∀ i < 450, bit a i = bit a' i) : a = a' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 450
  · have := e i hi; unfold bit at this
    cases h1 : a.testBit i <;> cases h2 : a'.testBit i <;> simp [h1, h2] at this <;> rfl
  · have p : 2^450 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h p), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h' p)]

theorem aL_inj {a a' : Nat} (h : a < 2^450) (h' : a' < 2^450) (e : aL a = aL a') : a = a' := by
  refine bits_inj h h' (fun i hi => ?_)
  have := congrArg (·[i]?) e
  simp [aL, hi] at this; omega
theorem bL_inj {a a' : Nat} (h : a < 2^450) (h' : a' < 2^450) (e : bL a = bL a') : a = a' := by
  refine bits_inj h h' (fun i hi => ?_)
  have := congrArg (·[i]?) e
  simp [bL, hi] at this; omega

theorem mono_pw (c : Int) (a : Nat) : ((List.range 450).map fun i : Nat => c + 2 * (i : Int) + bit a i).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro i j hij
  have := bit01 a i; have := bit01 a j; omega

theorem ab_pw (a b) : (aL a ++ bL b).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨mono_pw _ a, mono_pw _ b, ?_⟩
  intro x hx y hy
  have h1 := aL_dom a x hx; have h2 := bL_dom b y hy
  unfold DA at h1; unfold DB at h2; omega

theorem sort_pw : ∀ l : List Int, l.Pairwise (· < ·) → sort l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [sort, ih h2]
    cases l with
    | nil => rfl
    | cons y l => simp only [insertSorted]; rw [if_pos (Int.le_of_lt (h1 y (by simp)))]

theorem sort_last : ∀ (l : List Int) (m : Int), l.Pairwise (· < ·) → (∀ x ∈ l, m < x) → sort (l ++ [m]) = m :: l := by
  intro l m
  induction l with
  | nil => intro _ _; rfl
  | cons x l ih =>
    intro h hm
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have hx := hm x (by simp)
    simp only [List.cons_append, sort, ih h2 (fun y hy => hm y (by simp [hy])), insertSorted]
    rw [if_neg (by omega)]
    cases l with
    | nil => rfl
    | cons y l => simp only [insertSorted]; rw [if_pos (Int.le_of_lt (h1 y (by simp)))]

theorem ab_mem {a b x} (h : x ∈ aL a ++ bL b) : -1000 < x ∧ x < 1000 := by
  rcases List.mem_append.1 h with h | h
  · have := aL_dom a x h; unfold DA at this; omega
  · have := bL_dom b x h; unfold DB at this; omega

theorem ab_len (a b) : (aL a ++ bL b).length = 900 := by simp [aL, bL]

theorem valid_ab (a b : Nat) (z : Int) (hz : z = 1000 ∨ z = -1000) : Valid (aL a ++ bL b ++ [z]) := by
  refine ⟨by simp; omega, by rw [List.length_append, ab_len]; simp, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · have := ab_mem h; omega
    · simp at h; omega
  · rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact (ab_pw a b).imp (fun h => by omega)
    · intro x hx y hy; have := ab_mem hx; simp at hy; omega

def pre (a : Nat) : List Char := ['9', '0', '1', '\n'] ++ text (aL a)
def fin1 : List Char := ['1', '0', '0', '0', '\n']
def fin2 : List Char := ['-', '1', '0', '0', '0', '\n']

theorem input1 (a b) : inputText (aL a ++ bL b ++ [1000]) = pre a ++ (text (bL b) ++ fin1) := by
  have h : (aL a ++ bL b ++ [1000]).length = 901 := by rw [List.length_append, ab_len]; rfl
  have t : text [1000] = fin1 := by decide
  have s : showNat 901 = ['9', '0', '1'] := by decide
  unfold inputText; rw [h, text_app, text_app, t, s]; simp [pre]
theorem input2 (a b) : inputText (aL a ++ bL b ++ [-1000]) = pre a ++ (text (bL b) ++ fin2) := by
  have h : (aL a ++ bL b ++ [-1000]).length = 901 := by rw [List.length_append, ab_len]; rfl
  have t : text [-1000] = fin2 := by decide
  have s : showNat 901 = ['9', '0', '1'] := by decide
  unfold inputText; rw [h, text_app, text_app, t, s]; simp [pre]

theorem sort1 (a b) : text (sort (aL a ++ bL b ++ [1000])) = text (aL a) ++ text (bL b) ++ fin1 := by
  have t : text [1000] = fin1 := by decide
  rw [sort_pw, text_app, text_app, t]
  rw [List.pairwise_append]
  exact ⟨ab_pw a b, by simp, fun x hx y hy => by have := ab_mem hx; simp at hy; omega⟩
theorem sort2 (a b) : text (sort (aL a ++ bL b ++ [-1000])) = '-' :: '1' :: (['0', '0', '0', '\n'] ++ text (aL a ++ bL b)) := by
  rw [sort_last _ _ (ab_pw a b) (fun x hx => (ab_mem hx).1), text_cons']
  have : showInt (-1000) = ['-', '1', '0', '0', '0'] := by decide
  rw [this]; rfl

theorem textA_head (a) : ∃ r, text (aL a) = '-' :: '9' :: r := by
  have : aL a = (-999 + bit a 0) :: ((List.range 449).map fun i : Nat => -999 + 2 * ((i+1 : Nat) : Int) + bit a (i+1)) := by
    unfold aL; rw [List.range_succ_eq_map]; simp [Function.comp_def]
  rw [this, text_cons']
  rcases bit01 a 0 with h | h <;> rw [h]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem lenA (a) : (text (aL a)).length = 2250 := by rw [domA.text_len _ (aL_dom a)]; simp [aL]
theorem lenB (a) : (text (bL a)).length = 1800 := by rw [domB.text_len _ (bL_dom a)]; simp [bL]

end Aheui
