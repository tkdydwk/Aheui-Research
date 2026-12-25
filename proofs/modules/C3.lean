import C2
/-!
  # 실례의 정당성 (3) — 입력 해석과 정렬에 관한 보조정리
-/
namespace Aheui

/-! ## 십진 표기의 왕복 -/

theorem digit_spec : ∀ k, k < 10 → (digit k).isDigit = true ∧ (digit k).toNat - 48 = k := by
  intro k hk
  match k, hk with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
  | 5, _ => decide | 6, _ => decide | 7, _ => decide | 8, _ => decide | 9, _ => decide
  | n+10, h => exact absurd h (by omega)

theorem digitsVal_snoc (l : List Char) (c : Char) : digitsVal (l ++ [c]) = 10 * digitsVal l + (c.toNat - 48) := by
  simp [digitsVal, List.foldl_append]

theorem showNatAux_spec : ∀ f n, n ≤ f →
    (∀ c ∈ showNatAux f n, c.isDigit = true) ∧ digitsVal (showNatAux f n) = n ∧ showNatAux f n ≠ [] := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    refine ⟨?_, ?_, ?_⟩ <;> decide
  | succ f ih =>
    intro n hn
    unfold showNatAux
    split
    · rename_i h
      have := digit_spec n h
      refine ⟨?_, ?_, by simp⟩
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact this.1
      · simp only [digitsVal, List.foldl]; omega
    · rename_i h
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨h1, h2, _⟩ := ih (n / 10) (by omega)
      have hd := digit_spec (n % 10) (Nat.mod_lt _ (by omega))
      refine ⟨?_, ?_, by simp⟩
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h1 c hc
        · simp only [List.mem_singleton] at hc; subst hc; exact hd.1
      · rw [digitsVal_snoc, h2, hd.2]; omega

theorem takeDigits_app (ds : List Char) (h : ∀ c ∈ ds, c.isDigit = true) (rest : List Char) :
    takeDigits (ds ++ '\n' :: rest) = (ds, '\n' :: rest) := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
    have h1 := h c List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, takeDigits, h1, if_true, h2]

theorem parse_digits (n : Nat) (rest : List Char) :
    takeDigits (showNat n ++ '\n' :: rest) = (showNat n, '\n' :: rest) ∧ showNat n ≠ [] ∧ digitsVal (showNat n) = n := by
  obtain ⟨h1, h2, h3⟩ := showNatAux_spec n n (Nat.le_refl _)
  exact ⟨takeDigits_app _ h1 rest, h3, h2⟩

theorem parseNum_show (v : Int) (rest : List Char) :
    parseNum (showInt v ++ '\n' :: rest) = some (v, rest) := by
  cases v with
  | ofNat n =>
    obtain ⟨h1, h2, h3⟩ := parse_digits n rest
    have hne : ∀ r, showNat n ++ '\n' :: rest ≠ '-' :: r := by
      intro r e
      have hd := (showNatAux_spec n n (Nat.le_refl _)).1
      cases hs : showNat n with
      | nil => exact h2 hs
      | cons c cs =>
        rw [hs] at e
        simp only [List.cons_append, List.cons.injEq] at e
        have := hd c (by show c ∈ showNat n; rw [hs]; exact List.mem_cons_self)
        rw [e.1] at this
        exact absurd this (by decide)
    show parseNum (showNat n ++ '\n' :: rest) = _
    unfold parseNum
    split
    rename_i neg r heq
    split at heq
    · rename_i r' he; exact absurd he (hne r')
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp [h1, h2, h3, skipWs]
  | negSucc n =>
    obtain ⟨h1, h2, h3⟩ := parse_digits (n+1) rest
    show parseNum ('-' :: (showNat (n+1) ++ '\n' :: rest)) = _
    unfold parseNum
    simp only [h1, h2, h3, skipWs]
    simp
    omega

theorem text_cons (y : Int) (ys : List Int) : text (y :: ys) = showInt y ++ '\n' :: text ys := by
  simp [text]

/-! ## 삽입 정렬 함수의 성질 -/

theorem ins_comm (x y : Int) (l : List Int) :
    insertSorted x (insertSorted y l) = insertSorted y (insertSorted x l) := by
  induction l with
  | nil =>
    simp only [insertSorted]
    by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x <;> simp [h1, h2]
    · omega
    · omega
  | cons z l ih =>
    simp only [insertSorted]
    by_cases h1 : y ≤ z <;> by_cases h2 : x ≤ z <;> by_cases h3 : x ≤ y <;> by_cases h4 : y ≤ x <;>
      simp [insertSorted, h1, h2, h3, h4, ih] <;> omega

theorem sort_perm {l l' : List Int} (h : l.Perm l') : sort l = sort l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sort, ih]
  | swap x y l => simp only [sort]; exact ins_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem mem_insertSorted {x y : Int} {l : List Int} : x ∈ insertSorted y l → x = y ∨ x ∈ l := by
  induction l with
  | nil => intro h; simpa [insertSorted] using h
  | cons z l ih =>
    intro h
    unfold insertSorted at h
    split at h
    · simpa using h
    · rcases List.mem_cons.1 h with h | h
      · right; simp [h]
      · rcases ih h with h | h
        · left; exact h
        · right; simp [h]

theorem mem_sort {x : Int} {l : List Int} (h : x ∈ sort l) : x ∈ l := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    rcases mem_insertSorted h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem insertSorted_min {m : Int} {l : List Int} (h : ∀ x ∈ l, m ≤ x) : insertSorted m l = m :: l := by
  cases l with
  | nil => rfl
  | cons y l => simp only [insertSorted, if_pos (h y List.mem_cons_self)]

/-- 최솟값 m 을 뽑아낸 나머지 Q 를 정렬하면 전체를 정렬한 것과 같다. -/
theorem sort_min {m : Int} {Q l : List Int} (hp : (m :: Q).Perm l) (hm : ∀ x ∈ l, m ≤ x) :
    sort l = m :: sort Q.reverse := by
  rw [← sort_perm hp, sort_perm (List.reverse_perm Q)]
  show insertSorted m (sort Q) = _
  exact insertSorted_min (fun x hx => hm x (hp.mem_iff.1 (List.mem_cons_of_mem _ (mem_sort hx))))

end Aheui
