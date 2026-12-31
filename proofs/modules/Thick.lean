import Early
import Same
import Fork
/-! # 첫 출력 전에 저장 공간이 거의 비는 입력은 드물다
  첫 출력 전에 값이 하나 이하로 줄면 그때까지 읽은 것을 거의 다 잊는다. 그 뒤의 출력은 자리, 값 하나, 남은 입력만으로 정해지므로 이런 입력은 몇 가지 안 된다.
  값이 둘 이상이면 어떤 명령도 모자라서 뒤집히지 않는다. 그래서 두 낱말 정리를 쓸 수 있다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

/-! ### 첫 출력까지의 실행 -/

/-- 자리, 고른 저장 공간, 그 내용, 남은 입력 -/
abbrev Conf := Ctl × Nat × List Int × List Char
/-- 아무것도 찍지 않는 한 걸음 -/
def qst (g : List (List Char)) (x : Conf) : Option Conf :=
  match vexec wrap64 (fetch g x.1) x.2.1 x.2.2.1 x.2.2.2 with
  | .ok f [] s l i => some (next g x.1 f, s, l, i)
  | _ => none
theorem qst_inv {x y : Conf} (h : qst g x = some y) : ∃ f, vexec wrap64 (fetch g x.1) x.2.1 x.2.2.1 x.2.2.2 = .ok f [] y.2.1 y.2.2.1 y.2.2.2 ∧ y.1 = next g x.1 f := by
  unfold qst at h
  split at h
  · rename_i f s l i e; cases h; exact ⟨f, e, rfl⟩
  · cases h
theorem qst_of {x : Conf} {f s l i} (h : vexec wrap64 (fetch g x.1) x.2.1 x.2.2.1 x.2.2.2 = .ok f [] s l i) : qst g x = some (next g x.1 f, s, l, i) := by
  unfold qst; rw [h]

/-- R 은 입력 I 를 넣은 실행이고, N 걸음 뒤에 처음으로 찍는다. -/
structure Quiet (g : List (List Char)) (I : List Char) (N : Nat) (R : Nat → Conf) : Prop where
  st : R 0 = (start, 0, [], I)
  go : ∀ n, n < N → qst g (R n) = some (R (n+1))
  out : fetch g (R N).1 = .printChr ∧ (R N).2.2.1 ≠ []

abbrev OutT (g : List (List Char)) (x : Conf) (T : List Char) : Prop := ∃ m, veval wrap64 g m x.1 x.2.1 x.2.2.1 x.2.2.2 = some T

theorem quiet_of {A} (hok : ∀ k, Okay A (fetch g k)) : ∀ n (x : Conf) T, veval wrap64 g n x.1 x.2.1 x.2.2.1 x.2.2.2 = some T → T ≠ [] →
    ∃ (N : Nat) (R : Nat → Conf), R 0 = x ∧ (∀ n, n < N → qst g (R n) = some (R (n+1))) ∧ fetch g (R N).1 = .printChr ∧ (R N).2.2.1 ≠ [] := by
  intro n; induction n with
  | zero => intro x T h; cases h
  | succ n ih =>
    intro x T h hT
    cases e : vexec wrap64 (fetch g x.1) x.2.1 x.2.2.1 x.2.2.2 with
    | halt => simp only [veval, e] at h; cases h; exact absurd rfl hT
    | stuck => simp [veval, e] at h
    | ok f o s l i =>
      obtain ⟨T', h1, h2⟩ := veval_ok e h
      cases o with
      | nil =>
        obtain ⟨N, R, r0, r1, r2⟩ := ih (next g x.1 f, s, l, i) T' h1 (by rw [h2] at hT; exact hT)
        refine ⟨N+1, fun j => match j with | 0 => x | j+1 => R j, rfl, fun j hj => ?_, r2⟩
        cases j with
        | zero => show qst g x = some (R 0); rw [r0]; exact qst_of e
        | succ j => exact r1 j (by omega)
      | cons a o =>
        refine ⟨0, fun _ => x, rfl, fun j hj => absurd hj (by omega), ?_⟩
        rcases hok x.1 with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
        · rw [h] at e; cases e
        · rw [h] at e; cases e
        · refine ⟨h, fun h0 => ?_⟩; rw [h, h0] at e; cases e
        · rw [h] at e; unfold vexec at e; simp only at e; split at e <;> cases e
        · rw [h] at e; unfold vexec at e; simp only at e; split at e <;> cases e
        · rw [h] at e; unfold vexec at e; simp only at e; split at e <;> cases e
        · rw [h] at e; unfold vexec at e; simp only at e; split at e <;> cases e
        · rw [h] at e; cases e
        · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
          rw [vexec_bin hp] at e; unfold vbin at e
          split at e
          · split at e <;> cases e
          · cases e
        · rw [h] at e; unfold vexec at e; simp only at e; split at e <;> cases e

theorem Quiet.left {I N R T} (Q : Quiet g I N R) (h : OutT g (R 0) T) : ∀ n, n ≤ N → OutT g (R n) T := by
  intro n; induction n with
  | zero => intro _; exact h
  | succ n ih =>
    intro hn
    obtain ⟨m, hm⟩ := ih (by omega)
    obtain ⟨f, e, hk⟩ := qst_inv (Q.go n (by omega))
    obtain ⟨m', T', h1, h2⟩ := vstep hm e
    rw [List.nil_append] at h2; subst h2
    exact ⟨m', by rw [hk]; exact h1⟩

/-- 실행하는 동안 늘 맞는 것 -/
structure Gst (I : List Char) (x : Conf) : Prop where
  s : x.2.1 = 0 ∨ x.2.1 = 21
  l : ∀ v ∈ x.2.2.1, VB v
  k : x.1.s ≤ 2
  i : x.2.2.2 <:+ I

theorem vb_ch (c : Char) : VB (c.toNat : Int) := by
  have : c.toNat < 1114112 := by
    show c.val.toNat < 1114112
    rcases c.valid with h | h
    · exact Nat.lt_trans h (by decide)
    · exact h.2
  unfold VB; omega
theorem Gst.step {A I x y} (hok : ∀ k, Okay A (fetch g k)) (G : Gst I x) (h : qst g x = some y) : Gst I y := by
  obtain ⟨k, s, l, i⟩ := x
  obtain ⟨k', s', l', i'⟩ := y
  obtain ⟨f, e, hk⟩ := qst_inv h
  obtain ⟨g1, g2, g3, g4⟩ := G
  simp only at e hk g1 g2 g3 g4
  have hi := (suf_ex (hok k) e).trans g4
  have key : (s' = 0 ∨ s' = 21) ∧ ∀ v ∈ l', VB v := by
    have ins_vb : ∀ {v : Int} {l : List Int}, VB v → (∀ x ∈ l, VB x) → ∀ x ∈ ins s v l, VB x := fun h1 h2 x hx => by
      rcases mem_ins hx with e | e
      · exact e ▸ h1
      · exact h2 x e
    rcases hok k with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
    · rw [h] at e; cases e; exact ⟨g1, g2⟩
    · rw [h] at e; cases e
    · rw [h] at e; cases l <;> cases e; exact ⟨g1, g2⟩
    · rw [h] at e; cases l <;> cases e
      · exact ⟨g1, g2⟩
      · exact ⟨g1, fun v hv => g2 v (List.mem_cons_of_mem _ hv)⟩
    · rw [h] at e; cases l <;> cases e
      · exact ⟨g1, g2⟩
      · exact ⟨g1, fun v hv => g2 v (List.mem_cons_of_mem _ hv)⟩
    · rw [h] at e; cases i <;> cases e
      · exact ⟨g1, ins_vb (by unfold VB; omega) g2⟩
      · exact ⟨g1, ins_vb (vb_ch _) g2⟩
    · rw [h] at e; cases l <;> cases e
      · exact ⟨g1, g2⟩
      · exact ⟨g1, fun v hv => by
          rcases List.mem_cons.1 hv with rfl | hv
          · exact g2 _ (List.mem_cons_self ..)
          · exact g2 v hv⟩
    · rw [h] at e; cases e
      refine ⟨.inr rfl, fun v hv => ?_⟩
      split at hv
      · exact g2 v hv
      · cases hv
    · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
      rw [vexec_bin hp] at e; unfold vbin at e
      split at e
      · split at e
        · cases e
        · rename_i hv; cases e
          exact ⟨g1, ins_vb (bin_vb hp hv) fun x hx => g2 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))⟩
      · cases e; exact ⟨g1, g2⟩
    · rw [h] at e; cases l <;> cases e
      · exact ⟨g1, g2⟩
      · refine ⟨g1, fun v hv => ?_⟩
        split at hv
        · exact g2 v hv
        · exact g2 v (List.mem_cons_of_mem _ hv)
  exact ⟨key.1, key.2, by simp only; rw [hk]; exact next_s g3, hi⟩
theorem Quiet.good {A I N R} (hok : ∀ k, Okay A (fetch g k)) (Q : Quiet g I N R) : ∀ n, n ≤ N → Gst I (R n) := by
  intro n; induction n with
  | zero => intro _; rw [Q.st]; exact ⟨.inl rfl, (fun _ h => nomatch h), (show (1:Nat) ≤ 2 by decide), List.suffix_refl _⟩
  | succ n ih => intro hn; exact (ih (by omega)).step hok (Q.go n (by omega))

/-! ### 입력 6^225 가지: 모두 양수이고, 부호는 맨 끝의 수를 읽어야 안다 -/

abbrev pb (a : Nat) : List Int := bl 225 225 a
def hd4 : List Char := ['4', '5', '1', '\n']
/-- 앞의 66묶음을 뺀 나머지 -/
def tl (b : Nat) : List Char := text (bl 159 291 b) ++ fin1

theorem pb_mem {a x} (h : x ∈ pb a) : DB x := mB (by omega) (by omega) h
theorem valid_pb (a : Nat) (z : Int) (hz : z = 1000 ∨ z = -1000) : Valid (pb a ++ [z]) := by
  refine ⟨by simp [bl_len], by simp [bl_len], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · have := pb_mem h; unfold DB at this; omega
    · simp at h; omega
  · rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact (bl_pw 225 225 a (by omega)).imp (fun h => by omega)
    · intro x hx y hy; have := pb_mem hx; unfold DB at this; simp at hy; omega
theorem inp_pb (a z) : inputText (pb a ++ [z]) = (hd4 ++ text (pb a)) ++ text [z] := by
  have h : (pb a ++ [z]).length = 451 := by simp [bl_len]
  have s : showNat 451 = ['4', '5', '1'] := by decide
  unfold inputText; rw [h, text_app, s]; simp [hd4]
theorem tl_len (b) : (tl b).length = 1277 := by
  unfold tl; rw [List.length_append, domB.text_len _ (fun v hv => mB (by omega) (by omega) hv), bl_len]; decide
theorem inp_tl (a) : inputText (pb a ++ [1000]) = (hd4 ++ text (bl 66 225 a)) ++ tl (a / 6^66) := by
  have : text [1000] = fin1 := by decide
  rw [inp_pb, this, show pb a = bl 66 225 a ++ bl 159 291 (a / 6^66) from bl_app 66 159 225 a, text_app]
  unfold tl; simp only [List.append_assoc]
theorem srt_pb (a) : text (sort (pb a ++ [1000])) = text (pb a) ++ fin1 := by
  have t : text [1000] = fin1 := by decide
  rw [sort_pw, text_app, t]
  rw [List.pairwise_append]
  exact ⟨bl_pw _ _ _ (by omega), by simp, fun x hx y hy => by have := pb_mem hx; unfold DB at this; simp at hy; omega⟩
theorem pb_inj {a a' T} (h : a < 6^225) (h' : a' < 6^225) (ha : Accept (pb a ++ [1000]) T) (ha' : Accept (pb a' ++ [1000]) T) : a = a' := by
  obtain ⟨v, hv⟩ := acc ha
  obtain ⟨v', hv'⟩ := acc ha'
  rw [srt_pb] at hv hv'
  have hc : v = v' := by
    have h1 := congrArg nl hv; have h2 := congrArg nl hv'
    simp only [nl_append, nl_text, bl_len] at h1 h2
    cases v <;> cases v' <;> simp [nlv, nl] at h1 h2 ⊢ <;> omega
  subst hc
  exact bl_inj 225 225 a a' h h' (text_inj2 _ _ (fun x hx => .inr (pb_mem hx)) (fun x hx => .inr (pb_mem hx)) (List.append_cancel_right (hv.symm.trans hv')))

/-! ### 세기 -/

/-- 입력 a 에서, 앞의 66묶음을 읽은 뒤 처음 찍을 때까지 명령마다 값이 둘 이상 있다. -/
def Thick (g : List (List Char)) (a : Nat) : Prop := ∀ N R, Quiet g (inputText (pb a ++ [1000])) N R → ∀ n, n ≤ N → (R n).2.2.2.length ≤ 1277 → fetch g (R n).1 ≠ .nop → 2 ≤ (R n).2.2.1.length

abbrev TC := Ctl × Bool × List Int × Nat × Nat
def VT (src : List Char) (c : TC) : Prop := LK (rows src) c.1 ∧ (fun _ => True) c.2.1 ∧ (c.2.2.1.length ≤ 1 ∧ ∀ v ∈ c.2.2.1, VB v) ∧ c.2.2.2.1 < 1278 ∧ c.2.2.2.2 < 6^159
def RT (src : List Char) (a : Nat) (c : TC) : Prop := a / 6^66 = c.2.2.2.2 ∧ ∃ i m T, i <:+ tl c.2.2.2.2 ∧ i.length = c.2.2.2.1 ∧
  veval wrap64 (rows src) m c.1 (if c.2.1 then 21 else 0) c.2.2.1 i = some T ∧ Accept (pb a ++ [1000]) T
def nT : Nat := 2^20 * (4 * 3) * (2 * ((2^64 + 1) * (1278 * 6^159)))

theorem card_1 : Card (fun Q : List Int => Q.length ≤ 1 ∧ ∀ v ∈ Q, VB v) (2^64 + 1) := by
  refine (Card.nat (2^64+1)).comap (fun Q => match Q with | [] => 0 | a :: _ => (a + 9223372036854775808).toNat + 1) (fun Q h => ?_) (fun Q Q' h h' e => ?_)
  · cases Q with
    | nil => simp
    | cons a t => have := h.2 a (List.mem_cons_self ..); unfold VB at this; simp only; omega
  · rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩
    · cases Q' with | nil => rfl | cons _ _ => simp at e
    · rcases Q' with _ | ⟨a', _ | ⟨b', t'⟩⟩
      · simp at e
      · have h1 := h.2 a (List.mem_cons_self ..); have h2 := h'.2 a' (List.mem_cons_self ..)
        unfold VB at h1 h2; simp only [Nat.add_right_cancel_iff] at e
        rw [show a = a' by omega]
      · have := h'.1; simp at this
    · have := h.1; simp at this

/-- **거의 비는 입력은 드물다.** -/
theorem thin_card (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) {A} (hok : ∀ k, Okay A (fetch (rows src) k)) :
    Card (fun a => a < 6^225 ∧ ¬ Thick (rows src) a) nT := by
  classical
  have cv : Card (VT src) nT := ((card_lk src).mono (Nat.mul_le_mul_right _ hc)).prod (card_bool.prod (card_1.prod ((Card.nat 1278).prod (Card.nat (6^159)))))
  refine cv.rel (R := RT src) (fun a ⟨hlt, ht⟩ => ?_) (fun a a' c hx hy r r' => ?_)
  · simp only [Thick, Classical.not_forall] at ht
    obtain ⟨N, R, Q, n, hn, h1, h2, h3⟩ := ht
    obtain ⟨n0, T, e, ha⟩ := solve_veval h hok _ (valid_pb a 1000 (.inl rfl))
    obtain ⟨m, hm⟩ := Q.left (T := T) ⟨n0, by rw [Q.st]; exact e⟩ n hn
    have G := Q.good hok n hn
    have hs : (R n).2.2.2 <:+ tl (a / 6^66) := by
      have := G.i; rw [inp_tl] at this
      exact List.suffix_of_suffix_length_le this (List.suffix_append _ _) (by rw [tl_len]; exact h1)
    refine ⟨((R n).1, decide ((R n).2.1 = 21), (R n).2.2.1, (R n).2.2.2.length, a / 6^66), ⟨⟨h2, G.k⟩, trivial, ⟨by show (R n).2.2.1.length ≤ 1; omega, G.l⟩, by show (R n).2.2.2.length < 1278; omega, ?_⟩, rfl, _, m, T, hs, rfl, ?_, ha⟩
    · show a / 6^66 < 6^159
      have : (6:Nat)^225 = 6^66 * 6^159 := by rw [← Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (this ▸ hlt)
    · have : (if decide ((R n).2.1 = 21) = true then 21 else 0) = (R n).2.1 := by
        rcases G.s with e | e <;> rw [e] <;> rfl
      simp only [this]; exact hm
  · obtain ⟨_, x, n, T, a1, a2, a3, a4⟩ := r
    obtain ⟨_, x', n', T', b1, b2, b3, b4⟩ := r'
    have := suf_eq a1 b1 (a2.trans b2.symm); subst this
    have := veval_det _ _ _ _ _ _ _ _ a3 b3; subst this
    exact pb_inj hx.1 hy.1 a4 b4

theorem numThin : nT < 6^225 := by decide +kernel
theorem thick_ex (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) {A} (hok : ∀ k, Okay A (fetch (rows src) k)) : ∃ a, a < 6^225 ∧ Thick (rows src) a := by
  classical
  apply Classical.byContradiction
  intro hno
  have cd : Card (fun a : Nat => a < 6^225) nT := (thin_card h hc hok).sub fun a ha => ⟨ha, fun he => hno ⟨a, ha, he⟩⟩
  exact absurd numThin (Nat.not_lt.2 cd.le)

end Aheui
#print axioms Aheui.thick_ex
