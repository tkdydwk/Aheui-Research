import Late
import Spare
import Same
import Real
import Seven
/-! # 입력 고르기
  `상` 을 일찍 만나는 입력을 고른다. `early_sel` 보다 두 가지를 더 바란다.
  - 이어 붙일 입력에 쓸 수들(P)은 하나도 쓰지 않는다.
  - `상` 을 처음 66묶음(132줄) 안에서 만난다. `상` 을 만나면 그때까지 읽은 글자를 모두 버리므로, 그보다 늦게 만나는 입력은 앞부분만 다른 것들이
    같은 상태가 되어 몇 가지 안 된다. -/
namespace Aheui

/-- 나머지 자리를 채우는 수들 -/
def rst : List Int := (List.range 1177).map fun i : Nat => if i < 601 then (i : Int) - 700 else (i : Int) - 177
/-- 비워 둘 수의 모임 P 가 갖추어야 할 것 -/
structure Rsv (P : Int → Bool) : Prop where
  fre : Fre P
  left : 390 ≤ leftR P 444 0
  even : ∀ v : Int, v % 2 = 0 → P v = false
  small : ∀ v : Int, -99 ≤ v → v ≤ 99 → P v = false
  rng : ∀ v : Int, P v = true → -1000 < v ∧ v < 1000
  rst : 892 ≤ (rst.filter fun v => !(P v)).length

variable {P : Int → Bool}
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
theorem soon_pick {A} (hP : Rsv P) (h : Solves wrap64 src) (hc : hangulCount src ≤ 7) (hnn : ∀ r c ch, cellAt (rows src) r c = some ch → isHangul ch = true → opOf ch ≠ .nop) (hok : ∀ k, Okay A (fetch (rows src) k)) :
    ∃ a, a < 6^444 ∧ Soon src a ∧ ∀ v ∈ ba a, P v = false := by
  have cd : Card (fun a : Nat => a < 6^444 ∧ ¬ Soon src a) ((nS + (nX * NB + NA * nK nW)) + 2 * (7 * (4 * 3) * (4060 * 6^378))) :=
    Card.union (A := fun a => ¬ Early src a) (B := Early src) ((late_card h (Nat.le_trans hc (by decide)) hok).sub fun a ha => ⟨ha.1.1, ha.2⟩) ((card_late h hc hnn hok).sub fun a ha => ⟨ha.1.1, ha.2, ha.1.2⟩)
      (fun a _ => (Classical.em (Early src a)).symm)
  exact free_pick hP.fre cd (Nat.lt_of_lt_of_le numPick (Nat.pow_le_pow_right (by decide) hP.left))

end Aheui
#print axioms Aheui.soon_pick
