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

def fin1 : List Char := ['1', '0', '0', '0', '\n']
def fin2 : List Char := ['-', '1', '0', '0', '0', '\n']

/-! ### 입력 6^444 가지: 네 수마다 두 개를 고른다 -/

def bs (i : Nat) : Int := -999 + 4 * (i : Int) + (if i < 225 then 0 else 199)
def pq : Nat → Int × Int
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | _ => (2, 3)
def bl : Nat → Nat → Nat → List Int
  | 0, _, _ => []
  | n+1, i, a => (bs i + (pq (a % 6)).1) :: (bs i + (pq (a % 6)).2) :: bl n (i+1) (a / 6)

def D2 (v : Int) : Prop := DA v ∨ DB v

theorem pq_r (j) : 0 ≤ (pq j).1 ∧ (pq j).1 < (pq j).2 ∧ (pq j).2 ≤ 3 := by
  unfold pq; split <;> decide
theorem pq_inj {a b} (ha : a < 6) (hb : b < 6) (h : pq a = pq b) : a = b := by
  have : ∀ a < 6, ∀ b < 6, pq a = pq b → a = b := by decide
  exact this a ha b hb h

theorem bs_d {i : Nat} (h : i < 450) {p : Int} (h0 : 0 ≤ p) (h3 : p ≤ 3) : D2 (bs i + p) := by
  unfold D2 DA DB bs; split
  · left; omega
  · right; omega
theorem bs_lt (i : Nat) : bs i + 4 ≤ bs (i+1) := by unfold bs; split <;> split <;> omega

theorem bl_len : ∀ n i a, (bl n i a).length = 2 * n := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih => intro i a; simp only [bl, List.length_cons, ih]; omega

theorem bl_mem : ∀ n i a, i + n ≤ 450 → ∀ x ∈ bl n i a, bs i ≤ x ∧ D2 x := by
  intro n; induction n with
  | zero => intro i a _ x h; cases h
  | succ n ih =>
    intro i a h x hx
    have hp := pq_r (a % 6)
    simp only [bl, List.mem_cons] at hx
    rcases hx with e | e | e
    · subst e; exact ⟨by omega, bs_d (by omega) (by omega) (by omega)⟩
    · subst e; exact ⟨by omega, bs_d (by omega) (by omega) (by omega)⟩
    · have := ih (i+1) (a/6) (by omega) x e
      have h2 := bs_lt i
      exact ⟨by omega, this.2⟩

theorem bl_pw : ∀ n i a, i + n ≤ 450 → (bl n i a).Pairwise (· < ·) := by
  intro n; induction n with
  | zero => intros; exact List.Pairwise.nil
  | succ n ih =>
    intro i a h
    have hp := pq_r (a % 6)
    have h2 := bs_lt i
    have hm := bl_mem n (i+1) (a/6) (by omega)
    simp only [bl]
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, ih _ _ (by omega)⟩⟩
    · intro x hx
      rcases List.mem_cons.1 hx with e | e
      · subst e; omega
      · have := (hm x e).1; omega
    · intro x hx; have := (hm x hx).1; omega

theorem bl_inj : ∀ n i a a', a < 6^n → a' < 6^n → bl n i a = bl n i a' → a = a' := by
  intro n; induction n with
  | zero => intro i a a' h h' _; simp at h h'; omega
  | succ n ih =>
    intro i a a' h h' e
    simp only [bl, List.cons.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    rw [Nat.pow_succ] at h h'
    have := ih _ _ _ (by omega) (by omega) e3
    have := pq_inj (a := a % 6) (b := a' % 6) (by omega) (by omega) (Prod.ext (by omega) (by omega))
    omega

theorem line_inj {x y : Int} {r r' : List Char} (hx : D2 x) (hy : D2 y) (h : showInt x ++ '\n' :: r = showInt y ++ '\n' :: r') : x = y ∧ r = r' := by
  have same : ∀ {D c}, Dom D c → D x → D y → x = y ∧ r = r' := by
    intro D c d a b
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [d.len _ a, d.len _ b])
    exact ⟨d.inj _ _ a b h1, by simpa using h2⟩
  have diff : ∀ {x y : Int} {r r' : List Char}, DA x → DB y → showInt x ++ '\n' :: r = showInt y ++ '\n' :: r' → False := by
    intro x y r r' a b h
    obtain ⟨m, _, _, _, e⟩ := showA a
    obtain ⟨m', _, h1, h2, e'⟩ := showB b
    rw [e, e', show3 h1 h2] at h
    simp only [List.cons_append, List.cons.injEq] at h
    have : ∀ j < 10, '-' ≠ digit j := by decide
    exact this _ (by omega) h.1
  rcases hx with a | a <;> rcases hy with b | b
  · exact same domA a b
  · exact (diff a b h).elim
  · exact (diff b a h.symm).elim
  · exact same domB a b

theorem text_inj2 : ∀ xs ys : List Int, (∀ x ∈ xs, D2 x) → (∀ x ∈ ys, D2 x) → text xs = text ys → xs = ys := by
  intro xs; induction xs with
  | nil =>
    intro ys _ _ h
    cases ys with
    | nil => rfl
    | cons y ys => rw [text_cons'] at h; simp [text] at h
  | cons x xs ih =>
    intro ys h1 h2 h
    cases ys with
    | nil => rw [text_cons'] at h; simp [text] at h
    | cons y ys =>
      rw [text_cons', text_cons'] at h
      obtain ⟨a, b⟩ := line_inj (h1 x (by simp)) (h2 y (by simp)) h
      rw [a, ih ys (fun v hv => h1 v (by simp [hv])) (fun v hv => h2 v (by simp [hv])) b]

abbrev ba (a : Nat) : List Int := bl 450 0 a

theorem ba_mem {a x} (h : x ∈ ba a) : -1000 < x ∧ x < 1000 ∧ D2 x := by
  have := (bl_mem 450 0 a (by omega) x h).2
  refine ⟨?_, ?_, this⟩ <;> rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega

theorem valid_ba (a : Nat) (z : Int) (hz : z = 1000 ∨ z = -1000) : Valid (ba a ++ [z]) := by
  refine ⟨by simp [bl_len], by simp [bl_len], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · have := ba_mem h; omega
    · simp at h; omega
  · rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact (bl_pw 450 0 a (by omega)).imp (fun h => by omega)
    · intro x hx y hy; have := ba_mem hx; simp at hy; omega

theorem bl_app : ∀ n m i a, bl (n + m) i a = bl n i a ++ bl m (i + n) (a / 6^n) := by
  intro n; induction n with
  | zero => intro m i a; simp [bl]
  | succ n ih =>
    intro m i a
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [bl, ih, List.cons_append]
    rw [show i + 1 + n = i + (n + 1) by omega, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 6]

/-- 마지막 여섯 묶음은 고정한다. -/
def yy : List Char := text (bl 6 444 0)
theorem ba_split {a} (h : a < 6^444) : text (ba a) = text (bl 444 0 a) ++ yy := by
  show text (bl (444 + 6) 0 a) = _
  rw [bl_app, text_app, Nat.div_eq_of_lt h]; rfl
theorem yy_len : yy.length = 48 := by decide

def hd9 : List Char := ['9', '0', '1', '\n']
theorem inp1 (a) : inputText (ba a ++ [1000]) = (hd9 ++ text (ba a)) ++ fin1 := by
  have h : (ba a ++ [1000]).length = 901 := by simp [bl_len]
  have t : text [1000] = fin1 := by decide
  have s : showNat 901 = ['9', '0', '1'] := by decide
  unfold inputText; rw [h, text_app, t, s]; simp [hd9]
theorem inp2 (a) : inputText (ba a ++ [-1000]) = (hd9 ++ text (ba a)) ++ fin2 := by
  have h : (ba a ++ [-1000]).length = 901 := by simp [bl_len]
  have t : text [-1000] = fin2 := by decide
  have s : showNat 901 = ['9', '0', '1'] := by decide
  unfold inputText; rw [h, text_app, t, s]; simp [hd9]

theorem srt1 (a) : text (sort (ba a ++ [1000])) = text (ba a) ++ fin1 := by
  have t : text [1000] = fin1 := by decide
  rw [sort_pw, text_app, t]
  rw [List.pairwise_append]
  exact ⟨bl_pw _ _ _ (by omega), by simp, fun x hx y hy => by have := ba_mem hx; simp at hy; omega⟩
theorem srt2 (a) : ∃ r, text (sort (ba a ++ [-1000])) = '-' :: '1' :: '0' :: r := by
  rw [sort_last _ _ (bl_pw _ _ _ (by omega)) (fun x hx => (ba_mem hx).1), text_cons']
  have : showInt (-1000) = ['-', '1', '0', '0', '0'] := by decide
  rw [this]; exact ⟨_, rfl⟩

theorem ba_head (a) : ∃ r, text (ba a) = '-' :: '9' :: r := by
  have hp := pq_r (a % 6)
  have e : ba a = (bs 0 + (pq (a % 6)).1) :: (bs 0 + (pq (a % 6)).2) :: bl 449 1 (a / 6) := rfl
  have h0 : bs 0 = -999 := by decide
  rw [e, text_cons']
  obtain ⟨m, h1, h2, h3, h4⟩ := showA (v := bs 0 + (pq (a % 6)).1) (by unfold DA; omega)
  rw [h4, show3 h2 h3, show m / 100 = 9 by omega]
  exact ⟨_, rfl⟩

def nlv (v : Bool) : List Char := if v then [] else ['\n']
theorem acc {xs T} (h : Accept xs T) : ∃ v, T ++ nlv v = text (sort xs) := by
  rcases h with h | h
  · exact ⟨true, by simpa [nlv] using h⟩
  · exact ⟨false, h⟩

theorem two_heads {T v v' r r'} {x y : Char} {T2 : List Char} (h1 : T ++ nlv v = '-' :: '9' :: x :: r) (h2 : T2 ++ nlv v' = '-' :: '1' :: y :: r') :
    (∃ t, T = '-' :: '9' :: t) ∧ ∃ t, T2 = '-' :: '1' :: t := by
  have key : ∀ {T : List Char} {v} {c d e : Char} {r}, T ++ nlv v = c :: d :: e :: r → ∃ t, T = c :: d :: t := by
    intro T v c d e r h
    rcases T with _ | ⟨a, _ | ⟨b, T⟩⟩
    · unfold nlv at h; split at h <;> simp at h
    · unfold nlv at h; split at h <;> simp at h
    · simp at h; exact ⟨T, by rw [h.1, h.2.1]⟩
  exact ⟨key h1, key h2⟩

/-! ### 입력을 앞뒤로 나누기 -/

abbrev NA : Nat := 6^225
abbrev NB : Nat := 6^219
def tA (x : Nat) : List Char := text (bl 225 0 x)
def tB (x : Nat) : List Char := text (bl 219 225 x)

theorem bl_mod : ∀ n i a, bl n i (a % 6^n) = bl n i a := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i a
    have h1 : a % 6^(n+1) % 6 = a % 6 := Nat.mod_mod_of_dvd _ ⟨6^n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h2 : a % 6^(n+1) / 6 = a / 6 % 6^n := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    simp only [bl, h1, h2, ih]

theorem text_ab (x : Nat) : text (bl 444 0 x) = tA (x % NA) ++ tB (x / NA) := by
  show text (bl (225 + 219) 0 x) = _
  rw [bl_app, text_app]; unfold tA tB; rw [bl_mod]

theorem mA {x v} (h : v ∈ bl 225 0 x) : DA v := by
  have key : ∀ n i a, i + n ≤ 225 → ∀ v ∈ bl n i a, DA v := by
    intro n; induction n with
    | zero => intro i a _ v h; cases h
    | succ n ih =>
      intro i a h v hv
      have hp := pq_r (a % 6)
      have hb : bs i = -999 + 4 * (i : Int) := by unfold bs; rw [if_pos (by omega)]; omega
      simp only [bl, List.mem_cons] at hv
      rcases hv with e | e | e
      · subst e; unfold DA; omega
      · subst e; unfold DA; omega
      · exact ih _ _ (by omega) v e
  exact key 225 0 x (by omega) v h
theorem mB {n i x v} (hi : 225 ≤ i) (hn : i + n ≤ 450) (h : v ∈ bl n i x) : DB v := by
  have := bl_mem n i x hn v h
  have hb : 100 ≤ bs i := by unfold bs; rw [if_neg (by omega)]; omega
  rcases this.2 with h | h
  · have := h.2; omega
  · exact h

theorem len_tA (x) : (tA x).length = 2250 := by unfold tA; rw [domA.text_len _ (fun v hv => mA hv), bl_len]
theorem len_tB (x) : (tB x).length = 1752 := by unfold tB; rw [domB.text_len _ (fun v hv => mB (by omega) (by omega) hv), bl_len]

theorem tA_inj {a a'} (h : a < NA) (h' : a' < NA) (e : tA a = tA a') : a = a' :=
  bl_inj 225 0 a a' h h' (text_inj2 _ _ (fun _ hv => .inl (mA hv)) (fun _ hv => .inl (mA hv)) e)
theorem tB_inj {a a'} (h : a < NB) (h' : a' < NB) (e : tB a = tB a') : a = a' :=
  bl_inj 219 225 a a' h h' (text_inj2 _ _ (fun _ hv => .inr (mB (by omega) (by omega) hv)) (fun _ hv => .inr (mB (by omega) (by omega) hv)) e)

theorem tA_head (a) : ∃ r, tA a = '-' :: '9' :: r := by
  have hp := pq_r (a % 6)
  have e : bl 225 0 a = (bs 0 + (pq (a % 6)).1) :: (bs 0 + (pq (a % 6)).2) :: bl 224 1 (a / 6) := rfl
  have h0 : bs 0 = -999 := by decide
  unfold tA
  rw [e, text_cons']
  obtain ⟨m, h1, h2, h3, h4⟩ := showA (v := bs 0 + (pq (a % 6)).1) (by unfold DA; omega)
  rw [h4, show3 h2 h3, show m / 100 = 9 by omega]
  exact ⟨_, rfl⟩

def F1 : List Char := yy ++ fin1
def F2 : List Char := yy ++ fin2
def pA (a : Nat) : List Char := hd9 ++ tA a
theorem F1_len : F1.length = 53 := by decide

end Aheui
