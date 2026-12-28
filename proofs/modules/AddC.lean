import AddB
/-! # `다` 만 쓰는 코드 (3): 세는 데 쓰는 입력과 큐의 가짓수 -/
namespace Aheui

/-! ### 입력의 글자는 모두 양수 -/

theorem digit_pos (k) : 1 ≤ (digit k).toNat := by unfold digit; split <;> decide
theorem show_pos : ∀ f n, ∀ c ∈ showNatAux f n, 1 ≤ c.toNat := by
  intro f; induction f with
  | zero => intro n c h; simp [showNatAux] at h; subst h; exact digit_pos _
  | succ f ih =>
    intro n c h; simp only [showNatAux] at h; split at h
    · simp at h; subst h; exact digit_pos _
    · rcases List.mem_append.1 h with h | h
      · exact ih _ c h
      · simp at h; subst h; exact digit_pos _
theorem showInt_pos (v : Int) : ∀ c ∈ showInt v, 1 ≤ c.toNat := by
  intro c h
  cases v with
  | ofNat n => exact show_pos _ _ c h
  | negSucc n =>
    rcases List.mem_cons.1 h with e | e
    · subst e; decide
    · exact show_pos _ _ c e
theorem text_pos (xs : List Int) : ∀ c ∈ text xs, 1 ≤ c.toNat := by
  intro c h
  obtain ⟨y, _, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h
  · exact showInt_pos y c h
  · simp at h; subst h; decide
theorem input_pos (xs : List Int) : ∀ c ∈ inputText xs, P1 (c.toNat : Int) := by
  intro c h
  have h1 : 1 ≤ c.toNat := by
    unfold inputText at h
    rcases List.mem_append.1 h with h | h
    · exact show_pos _ _ c h
    · rcases List.mem_cons.1 h with e | e
      · subst e; decide
      · exact text_pos _ c e
  have h2 : c.toNat < 4294967296 := c.val.toNat_lt
  unfold P1 VB; omega

/-! ### 큐의 가짓수 -/

def ec (K : Nat) : List Int → Nat
  | [] => 0
  | v :: l => v.toNat + K * ec K l

theorem card_lists (n : Nat) : Card (fun l : List Int => l.length ≤ n ∧ ∀ v ∈ l, P1 v) ((2^63)^n) := by
  have hP : ∀ v, P1 v → 1 ≤ v.toNat ∧ v.toNat < 2^63 := by intro v h; unfold P1 VB at h; omega
  generalize (2^63 : Nat) = K at *
  have hK : ∀ l : List Int, (∀ v ∈ l, P1 v) → ∀ n, l.length ≤ n → ec K l < K^n ∨ K = 0 := by
    intro l; induction l with
    | nil => intro _ n _; by_cases h : K = 0
             · exact .inr h
             · exact .inl (Nat.pow_pos (by omega))
    | cons v l ih =>
      intro h n hn
      have hv := hP v (h v (by simp))
      cases n with
      | zero => simp at hn
      | succ n =>
        rcases ih (fun x hx => h x (by simp [hx])) n (by simp at hn; omega) with h1 | h1
        · left
          have : K * (ec K l + 1) ≤ K * K^n := Nat.mul_le_mul_left _ h1
          rw [Nat.pow_succ, Nat.mul_comm (K^n)]
          simp only [ec, Nat.mul_add] at this ⊢; omega
        · exact .inr h1
  have hinj : ∀ l l' : List Int, (∀ v ∈ l, P1 v) → (∀ v ∈ l', P1 v) → ec K l = ec K l' → l = l' := by
    intro l; induction l with
    | nil =>
      intro l' _ h e
      cases l' with
      | nil => rfl
      | cons v l' => have := hP v (h v (by simp)); simp only [ec] at e; omega
    | cons v l ih =>
      intro l' h h' e
      have hv := hP v (h v (by simp))
      cases l' with
      | nil => simp only [ec] at e; omega
      | cons v' l' =>
        have hv' := hP v' (h' v' (by simp))
        simp only [ec] at e
        have e1 : (v.toNat + K * ec K l) % K = v.toNat := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv.2]
        have e2 : (v'.toNat + K * ec K l') % K = v'.toNat := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv'.2]
        have e3 : v.toNat = v'.toNat := by rw [← e1, ← e2, e]
        have e4 : ec K l = ec K l' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) (by omega)
        rw [ih l' (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) e4, show v = v' by omega]
  refine ⟨ec K, ?_, fun a b ha hb e => hinj a b ha.2 hb.2 e⟩
  rintro l ⟨h1, h2⟩
  rcases hK l h2 n h1 with h | h
  · exact h
  · cases l with
    | nil => subst h; cases n with
             | zero => simp [ec]
             | succ n => exfalso; have := hP 1 (by unfold P1 VB; omega); omega
    | cons v l => have := hP v (h2 v (by simp)); omega

/-! ### 결론 -/

/-- 입력이 남아 있는 동안에는 64비트 넘침이 일어나지 않는다. -/
def NoOv (src : List Char) : Prop := ∀ xs, Valid xs → QA (rows src) start 0 [] (inputText xs)

abbrev Cd := Bool × Bool × Ctl × Bool × List Int
def ob (b : Bool) : List Char := if b then [] else ['-']
def sb (b : Bool) : Nat := if b then 0 else 21
def VC (src : List Char) (c : Cd) : Prop := (fun _ => True) c.1 ∧ (fun _ => True) c.2.1 ∧ AK (rows src) c.2.2.1 ∧ (fun _ => True) c.2.2.2.1 ∧
  (fun l : List Int => l.length ≤ 18 ∧ ∀ v ∈ l, P1 v) c.2.2.2.2
def RC (src : List Char) (a : Nat) (c : Cd) : Prop := VC src c ∧
  ∃ n T', veval wrap64 (rows src) n c.2.2.1 (sb c.2.2.2.1) c.2.2.2.2 (yy ++ fin1) = some T' ∧ ob c.2.1 ++ T' ++ nlv c.1 = text (ba a) ++ fin1

variable {src : List Char}

theorem rc_inj {a a' c} (ha : a < 6^444) (ha' : a' < 6^444) (h : RC src a c) (h' : RC src a' c) : a = a' := by
  obtain ⟨_, n, T, h1, h2⟩ := h
  obtain ⟨_, n', T', h1', h2'⟩ := h'
  have := veval_det _ _ _ _ _ _ _ _ h1 h1'; subst this
  rw [h2] at h2'
  have := text_inj2 _ _ (fun x hx => (ba_mem hx).2.2) (fun x hx => (ba_mem hx).2.2) (List.append_cancel_right h2')
  have hp : (6:Nat)^444 ≤ 6^450 := Nat.pow_le_pow_right (by decide) (by decide)
  exact bl_inj 450 0 a a' (Nat.lt_of_lt_of_le ha hp) (Nat.lt_of_lt_of_le ha' hp) this

theorem card_vc (hc : hangulCount src ≤ 7) : Card (VC src) (2 * (2 * (168 * (2 * (2^63)^18)))) :=
  card_bool.prod (card_bool.prod (((card_ak src).mono (by omega : hangulCount src * (4*3) * 2 ≤ 168)).prod (card_bool.prod (card_lists 18))))

end Aheui
