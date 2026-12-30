import AddF
import NoSub
import Real
/-! # 입력 고르기 (다)
  `상` 을 일찍 만나는 입력을 고른다. `early_sel` 보다 두 가지를 더 바란다.
  - 증명서에 쓰는 수(`resv`)와 그 음수는 하나도 쓰지 않는다.
  - `상` 을 처음 66묶음(132줄) 안에서 만난다. `상` 을 만나면 그때까지 읽은 글자를 모두 버리므로, 그보다 늦게 만나는 입력은 앞부분만 다른 것들이
    같은 상태가 되어 몇 가지 안 된다. -/
namespace Aheui

/-- 증명서의 입력에 쓰는 수 -/
def resv : List Nat := [153, 155, 353, 377, 513, 515, 533, 551, 553, 555, 557, 559, 571, 573, 575, 593, 595, 715, 735, 737, 751, 753, 755, 797, 935, 953, 955]
def Rv (v : Int) : Bool := resv.contains v.natAbs

/-- 묶음 i 에서 j 번째 선택의 두 수가 모두 비워 둔 수가 아니다 -/
def okj (i j : Nat) : Bool := !Rv (bs i + (pq j).1) && !Rv (bs i + (pq j).2)
/-- 그런 선택 -/
def slj (i : Nat) : Nat := ((List.range 6).find? (okj i)).getD 0
def heldR (i : Nat) : Bool := !((List.range 6).all (okj i))

theorem slj_ok : ∀ i < 450, slj i < 6 ∧ okj i (slj i) = true := by decide +kernel

/-- 비워 둔 수가 든 묶음의 선택은 정해 두고, 나머지 묶음의 선택만 a 로 정한다 -/
def padR : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, i, a => if heldR i then slj i + 6 * padR n (i+1) a else a % 6 + 6 * padR n (i+1) (a / 6)
def leftR : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => if heldR i then leftR n (i+1) else leftR n (i+1) + 1

theorem padR_lt : ∀ n i a, i + n ≤ 450 → padR n i a < 6^n := by
  intro n; induction n with
  | zero => intros; exact Nat.zero_lt_one
  | succ n ih =>
    intro i a hi
    have h1 := ih (i+1) a (by omega)
    have h2 := ih (i+1) (a/6) (by omega)
    have h3 := (slj_ok i (by omega)).1
    unfold padR; rw [Nat.pow_succ]; split <;> omega
theorem padR_inj : ∀ n i a a', a < 6^(leftR n i) → a' < 6^(leftR n i) → padR n i a = padR n i a' → a = a' := by
  intro n; induction n with
  | zero => intro i a a' h h' _; simp [leftR] at h h'; omega
  | succ n ih =>
    intro i a a' h h' e
    unfold padR at e; unfold leftR at h h'
    split at e
    · rename_i hh; rw [if_pos hh] at h h'; exact ih _ _ _ h h' (by omega)
    · rename_i hh; rw [if_neg hh, Nat.pow_succ] at h h'
      have := ih _ _ _ (by omega) (by omega) (by omega : padR n (i+1) (a/6) = padR n (i+1) (a'/6))
      omega
theorem padR_res : ∀ n i a, i + n ≤ 450 → ∀ v ∈ bl n i (padR n i a), Rv v = false := by
  intro n; induction n with
  | zero => intro i a _ v h; cases h
  | succ n ih =>
    intro i a hi v h
    obtain ⟨s1, s2⟩ := slj_ok i (by omega)
    have two : ∀ j, okj i j = true → ∀ v, v = bs i + (pq j).1 ∨ v = bs i + (pq j).2 → Rv v = false := fun j hj v hv => by
      unfold okj at hj; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj
      rcases hv with rfl | rfl; exact hj.1; exact hj.2
    unfold padR at h
    split at h
    · unfold bl at h
      rw [show (slj i + 6 * padR n (i+1) a) % 6 = slj i by omega, show (slj i + 6 * padR n (i+1) a) / 6 = padR n (i+1) a by omega] at h
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact two _ s2 v (.inl h)
      · exact two _ s2 v (.inr h)
      · exact ih _ _ (by omega) v h
    · rename_i hh
      unfold bl at h
      rw [show (a % 6 + 6 * padR n (i+1) (a/6)) % 6 = a % 6 by omega, show (a % 6 + 6 * padR n (i+1) (a/6)) / 6 = padR n (i+1) (a/6) by omega] at h
      have hh : (List.range 6).all (okj i) = true := by unfold heldR at hh; simpa using hh
      have hj := List.all_eq_true.1 hh (a % 6) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
      simp only [List.mem_cons] at h
      rcases h with h | h | h
      · exact two _ hj v (.inl h)
      · exact two _ hj v (.inr h)
      · exact ih _ _ (by omega) v h

theorem leftR_val : 390 ≤ leftR 444 0 := by decide +kernel
theorem last_resR : ∀ v ∈ bl 6 444 0, Rv v = false := by decide +kernel
theorem ba_app2 {a} (h : a < 6^444) : ba a = bl 444 0 a ++ bl 6 444 0 := by
  show bl (444 + 6) 0 a = _
  rw [bl_app, Nat.div_eq_of_lt h]

variable {src : List Char}

/-- 66번째 묶음부터의 글자를 모두 남긴 채 `상` 을 만난다 -/
def Soon (src : List Char) (a : Nat) : Prop := ∃ o k w, o.length ≤ 1 ∧ 1 ≤ k.s ∧ k.s ≤ 2 ∧ (w ++ text (bl 378 66 (a / 6^66))) <:+ hd9 ++ text (bl 444 0 a) ∧
  Rch (rows src) (inputText (ba a ++ [1000])) k 21 [] ((w ++ text (bl 378 66 (a / 6^66))) ++ (yy ++ fin1)) ∧
  ∀ z n T, veval wrap64 (rows src) n start 0 [] ((hd9 ++ text (bl 444 0 a)) ++ z) = some T →
    ∃ m T', veval wrap64 (rows src) m k 21 [] ((w ++ text (bl 378 66 (a / 6^66))) ++ z) = some T' ∧ T = o ++ T'

theorem suf_or {x a b : List Char} (h : x <:+ a ++ b) : x <:+ b ∨ ∃ w, x = w ++ b := by
  rcases List.suffix_or_suffix_of_suffix h (List.suffix_append a b) with h | ⟨w, h⟩
  · exact .inl h
  · exact .inr ⟨w, h.symm⟩
theorem bl_cut (a : Nat) : bl 444 0 a = bl 66 0 a ++ bl 378 66 (a / 6^66) := bl_app 66 378 0 a
theorem land_s {g : List (List Char)} {k k'} (h : Land g k k') : k'.s = k.s := by
  induction h with
  | here _ => rfl
  | more hb _ ih => rw [ih, blank_next hb]

/-- 늦게 만나는 입력을 정하는 것: 앞의 출력, 처음 닿는 글자, 남은 글자 수, 뒤의 묶음들 -/
abbrev LW := Bool × Ctl × Nat × Nat
def VL (src : List Char) (c : LW) : Prop := (fun _ => True) c.1 ∧ LK (rows src) c.2.1 ∧ c.2.2.1 < 4060 ∧ c.2.2.2 < 6^378
def RL (src : List Char) (a : Nat) (c : LW) : Prop := a / 6^66 = c.2.2.2 ∧ ∃ x n T' T, x <:+ text (bl 378 66 c.2.2.2) ∧ x.length = c.2.2.1 ∧
  veval wrap64 (rows src) n c.2.1 21 [] (x ++ (yy ++ fin1)) = some T' ∧ T = ob c.1 ++ T' ∧ Accept (ba a ++ [1000]) T

set_option exponentiation.threshold 2000 in
theorem two_same {a a' T} (h : a < 6^444) (h' : a' < 6^444) (ha : Accept (ba a ++ [1000]) T) (ha' : Accept (ba a' ++ [1000]) T) : a = a' := by
  have e := accept_mem ha ha' (valid_ba a 1000 (.inl rfl)).2.2.1 (valid_ba a' 1000 (.inl rfl)).2.2.1 (by simp [bl_len])
  obtain ⟨v, hv⟩ := acc ha
  obtain ⟨v', hv'⟩ := acc ha'
  rw [srt1] at hv hv'
  have hc : v = v' := by
    have h1 := congrArg nl hv; have h2 := congrArg nl hv'
    simp only [nl_append, nl_text, bl_len] at h1 h2
    cases v <;> cases v' <;> simp [nlv, nl] at h1 h2 ⊢ <;> omega
  subst hc
  have := text_inj2 _ _ (fun x hx => (ba_mem hx).2.2) (fun x hx => (ba_mem hx).2.2) (List.append_cancel_right (hv.symm.trans hv'))
  have hp : (6:Nat)^444 ≤ 6^450 := Nat.pow_le_pow_right (by decide) (by decide)
  exact bl_inj 450 0 a a' (Nat.lt_of_lt_of_le h hp) (Nat.lt_of_lt_of_le h' hp) this

set_option exponentiation.threshold 2000 in
theorem rl_inj {a a' c} (h : a < 6^444) (h' : a' < 6^444) (r : RL src a c) (r' : RL src a' c) : a = a' := by
  obtain ⟨_, x, n, T1, T, a1, a2, a3, rfl, a5⟩ := r
  obtain ⟨_, x', n', T1', T', b1, b2, b3, rfl, b5⟩ := r'
  have := suf_eq a1 b1 (a2.trans b2.symm); subst this
  have := veval_det _ _ _ _ _ _ _ _ a3 b3; subst this
  exact two_same h h' a5 b5

set_option exponentiation.threshold 2000 in
theorem card_late (h : Solves wrap64 src) (hc : hangulCount src ≤ 7) (hnn : ∀ r c ch, cellAt (rows src) r c = some ch → isHangul ch = true → opOf ch ≠ .nop) {A} (hok : ∀ k, Okay A (fetch (rows src) k)) :
    Card (fun a => a < 6^444 ∧ Early src a ∧ ¬ Soon src a) (2 * (7 * (4 * 3) * (4060 * 6^378))) := by
  have cv : Card (VL src) (2 * (7 * (4 * 3) * (4060 * 6^378))) :=
    card_bool.prod (((card_lk src).mono (Nat.mul_le_mul_right _ hc)).prod ((Card.nat 4060).prod (Card.nat (6^378))))
  refine cv.rel (R := RL src) (fun a ⟨hlt, he, hs⟩ => ?_) (fun a a' c hx hy r r' => rl_inj hx.1 hy.1 r r')
  obtain ⟨o, k, x, hx1, hx2, ho, k1, k2, hR, hz⟩ := he
  obtain ⟨n, T, e, ha⟩ := solve_veval h hok _ (valid_ba a 1000 (.inl rfl))
  obtain ⟨n2, T2, e2, ha2⟩ := solve_veval h hok _ (valid_ba a (-1000) (.inr rfl))
  obtain ⟨_, _, ⟨t1, ht1⟩, _⟩ := two_runs ha ha2
  rw [inp1, inp_split hlt] at e
  obtain ⟨m, T1, f1, f2⟩ := hz _ _ _ e
  have hb : ∃ b, o = ob b := by
    rcases o with _ | ⟨c1, _ | ⟨c2, o⟩⟩
    · exact ⟨true, rfl⟩
    · refine ⟨false, ?_⟩; rw [f2] at ht1; simp at ht1; rw [ht1.1]; rfl
    · simp at ho
  obtain ⟨b, rfl⟩ := hb
  have cut : hd9 ++ text (bl 444 0 a) = (hd9 ++ text (bl 66 0 a)) ++ text (bl 378 66 (a / 6^66)) := by rw [bl_cut a, text_app, List.append_assoc]
  rcases suf_or (cut ▸ hx2) with hx | ⟨w, rfl⟩
  · obtain ⟨k', hl⟩ := veval_land f1
    obtain ⟨n', _, f3⟩ := land_to (w := wrap64) hl _ _ _ _ f1
    obtain ⟨ch, g1, g2⟩ := land_hg hl
    refine ⟨(b, k', x.length, a / 6^66), ⟨trivial, ?_, ?_, ?_⟩, rfl, x, n', T1, T, hx, rfl, f3, f2, ha⟩
    · exact ⟨by unfold fetch; rw [g1]; exact hnn _ _ _ g1 g2, by rw [land_s hl]; exact k2⟩
    · have h1 := hx2.length_le
      have h2 : (hd9 ++ text (bl 444 0 a)).length ≤ 4059 := by
        have := len_inp a
        rw [inp1, inp_split hlt, List.length_append] at this; omega
      show x.length < 4060; omega
    · show a / 6^66 < 6^378
      have : (6:Nat)^444 = 6^66 * 6^378 := by rw [← Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (this ▸ hlt)
  · exact absurd ⟨ob b, k, w, ho, k1, k2, hx2, hR, hz⟩ hs

set_option exponentiation.threshold 2000 in
theorem numPick : (nS + (nX * 6^219 + 6^225 * nK nW)) + 2 * (7 * (4 * 3) * (4060 * 6^378)) < 6^390 := by decide +kernel

set_option exponentiation.threshold 2000 in
/-- **비워 둔 수를 쓰지 않고 `상` 을 처음 66묶음 안에서 만나는 입력이 있다.** -/
theorem soon_pick {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 7) (hnn : ∀ r c ch, cellAt (rows src) r c = some ch → isHangul ch = true → opOf ch ≠ .nop) (hok : ∀ k, Okay A (fetch (rows src) k)) :
    ∃ a, a < 6^444 ∧ Soon src a ∧ ∀ v ∈ ba a, Rv v = false := by
  classical
  apply Classical.byContradiction
  intro hno
  have cd0 : Card (fun a : Nat => a < 6^444 ∧ ¬ Soon src a) ((nS + (nX * NB + NA * nK nW)) + 2 * (7 * (4 * 3) * (4060 * 6^378))) :=
    Card.union (A := fun a => ¬ Early src a) (B := Early src) ((late_card h (Nat.le_trans hc (by decide)) hok).sub fun a ha => ⟨ha.1.1, ha.2⟩) ((card_late h hc hnn hok).sub fun a ha => ⟨ha.1.1, ha.2, ha.1.2⟩)
      (fun a _ => (Classical.em (Early src a)).symm)
  have cd : Card (fun a : Nat => a < 6^(leftR 444 0)) ((nS + (nX * NB + NA * nK nW)) + 2 * (7 * (4 * 3) * (4060 * 6^378))) :=
    cd0.comap (padR 444 0) (fun a _ => ⟨padR_lt _ _ _ (by omega), fun he => hno ⟨_, padR_lt _ _ _ (by omega), he, fun v hv => by
      rw [ba_app2 (padR_lt _ _ _ (by omega))] at hv
      rcases List.mem_append.1 hv with h | h
      · exact padR_res 444 0 a (by omega) v h
      · exact last_resR v h⟩⟩) (fun a a' h h' e => padR_inj 444 0 a a' h h' e)
  have := cd.len (List.range (6^(leftR 444 0))) List.nodup_range (fun a ha => List.mem_range.1 ha)
  rw [List.length_range] at this
  have h6 : (6:Nat)^390 ≤ 6^(leftR 444 0) := Nat.pow_le_pow_right (by decide) leftR_val
  exact absurd (Nat.lt_of_lt_of_le numPick h6) (Nat.not_lt.2 this)

end Aheui
#print axioms Aheui.soon_pick
