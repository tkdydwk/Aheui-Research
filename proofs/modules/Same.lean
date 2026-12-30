import Early
/-! # 출력이 같으면 수의 모임도 같다 -/
namespace Aheui

theorem mem_ins' {x y : Int} : ∀ {l}, x ∈ insertSorted y l ↔ x = y ∨ x ∈ l := by
  intro l; induction l with
  | nil => simp [insertSorted]
  | cons a l ih =>
    unfold insertSorted; split
    · simp
    · rw [List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
theorem mem_srt {x : Int} : ∀ {l}, x ∈ sort l ↔ x ∈ l := by
  intro l; induction l with
  | nil => simp [sort]
  | cons a l ih => unfold sort; rw [mem_ins', ih, List.mem_cons]
theorem len_ins (y : Int) : ∀ l, (insertSorted y l).length = l.length + 1 := by
  intro l; induction l with
  | nil => rfl
  | cons a l ih => unfold insertSorted; split <;> simp [ih]
theorem len_srt : ∀ l, (sort l).length = l.length := by
  intro l; induction l with
  | nil => rfl
  | cons a l ih => unfold sort; rw [len_ins, ih]; rfl
/-- 가장 작은 수가 맨 앞에 온다 -/
theorem srt_head {m : Int} : ∀ {l}, m ∈ l → (∀ x ∈ l, m ≤ x) → ∃ r, sort l = m :: r := by
  intro l; induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h hm
    unfold sort
    by_cases hl : m ∈ l
    · obtain ⟨r, e⟩ := ih hl (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      rw [e]; unfold insertSorted
      split
      · have := hm a (by simp); have e : a = m := by omega
        subst e; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · have e : m = a := by rcases List.mem_cons.1 h with h | h; exact h; exact absurd h hl
      subst e
      cases hs : sort l with
      | nil => exact ⟨[], rfl⟩
      | cons b r =>
        have : m ≤ b := hm b (List.mem_cons_of_mem _ (mem_srt.1 (by rw [hs]; simp)))
        unfold insertSorted; rw [if_pos this]; exact ⟨_, rfl⟩

theorem nl_text : ∀ l, nl (text l) = l.length := by
  intro l; induction l with
  | nil => rfl
  | cons a l ih =>
    rw [text_cons', nl_append, nl_showInt]
    show 0 + nl (['\n'] ++ text l) = _
    rw [nl_append, ih, show nl ['\n'] = 1 from rfl, List.length_cons]; omega

theorem nl_zero {l : List Char} (h : nl l = 0) : '\n' ∉ l := List.count_eq_zero.1 h
theorem split_nl : ∀ {a b r r' : List Char}, '\n' ∉ a → '\n' ∉ b → a ++ '\n' :: r = b ++ '\n' :: r' → a = b ∧ r = r' := by
  intro a; induction a with
  | nil =>
    intro b r r' _ hb h
    cases b with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons c b => exact absurd (by rw [← (List.cons.inj h).1]; simp) hb
  | cons c a ih =>
    intro b r r' ha hb h
    cases b with
    | nil => exact absurd (by rw [(List.cons.inj h).1]; simp) ha
    | cons c' b =>
      obtain ⟨e1, e2⟩ := List.cons.inj h
      obtain ⟨e3, e4⟩ := ih (fun h => ha (List.mem_cons_of_mem _ h)) (fun h => hb (List.mem_cons_of_mem _ h)) e2
      exact ⟨by rw [e1, e3], e4⟩

/-- 수의 표기를 되읽는다 -/
def back (l : List Char) : Int := match l with
  | '-' :: l => -(l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat)
  | l => (l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat)
theorem back_show {v : Int} (h1 : -1000 ≤ v) (h2 : v ≤ 1000) : back (showInt v) = v := by
  have key : ∀ i : Nat, i < 2001 → back (showInt ((i : Int) - 1000)) = (i : Int) - 1000 := by decide +kernel
  have := key (v + 1000).toNat (by omega)
  rw [show ((v + 1000).toNat : Int) - 1000 = v by omega] at this; exact this

theorem text_all : ∀ l l' : List Int, (∀ v ∈ l, -1000 ≤ v ∧ v ≤ 1000) → (∀ v ∈ l', -1000 ≤ v ∧ v ≤ 1000) → text l = text l' → l = l' := by
  intro l; induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons a l' => have := congrArg nl h; rw [nl_text, nl_text] at this; cases this
  | cons a l ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => have := congrArg nl h; rw [nl_text, nl_text] at this; cases this
    | cons b l' =>
      rw [text_cons', text_cons'] at h
      obtain ⟨e1, e2⟩ := split_nl (nl_zero (nl_showInt a)) (nl_zero (nl_showInt b)) h
      have ha := h1 a (by simp); have hb := h2 b (by simp)
      have : a = b := by rw [← back_show ha.1 ha.2, ← back_show hb.1 hb.2, e1]
      rw [this, ih l' (fun v h => h1 v (List.mem_cons_of_mem _ h)) (fun v h => h2 v (List.mem_cons_of_mem _ h)) e2]

/-- 두 입력에 같은 출력이 옳으면 수의 모임이 같다 -/
theorem accept_mem {xs ys T} (h1 : Accept xs T) (h2 : Accept ys T) (hx : ∀ v ∈ xs, -1000 ≤ v ∧ v ≤ 1000) (hy : ∀ v ∈ ys, -1000 ≤ v ∧ v ≤ 1000)
    (hl : xs.length = ys.length) : ∀ v, v ∈ xs → v ∈ ys := by
  obtain ⟨a, ha⟩ := acc h1
  obtain ⟨b, hb⟩ := acc h2
  have e : a = b := by
    have n1 := congrArg nl ha
    have n2 := congrArg nl hb
    rw [nl_append, nl_text, len_srt] at n1 n2
    cases a <;> cases b <;> simp only [nlv, if_true, Bool.false_eq_true, if_false] at n1 n2 ⊢ <;>
      rw [show nl ['\n'] = 1 from rfl, show nl [] = 0 from rfl] at * <;> omega
  subst e
  have := text_all _ _ (fun v h => hx v (mem_srt.1 h)) (fun v h => hy v (mem_srt.1 h)) (ha.symm.trans hb)
  intro v hv
  exact mem_srt.1 (this ▸ mem_srt.2 hv)

theorem chr_eq {v : Int} {c : Char} (hc : c ≠ '\uFFFD') (h : chr v = c) : v = c.toNat := by
  unfold chr at h; split at h
  · rename_i hv
    have : (Char.ofNat v.toNat).toNat = c.toNat := by rw [h]
    rw [toNat_ofNat hv.2] at this
    omega
  · exact absurd h.symm hc

end Aheui
#print axioms Aheui.accept_mem
