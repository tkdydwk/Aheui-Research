import NoTa
import OneWord
/-! # 큐가 자라지 않거나 되풀이해 읽지 못하면 풀이가 없다
  처음 찍을 때는 입력을 거의 다 읽었다(`end_len`). 그때 값이 몇 개 안 되면 상태의 수가 입력의 수보다 적어서, 답이 다른 두 입력이 같은 상태가 된다.
  값의 수는 `밯` 과 `ㅃ` 이 하나 늘리고 `마`, `ㅊ`, 산술이 하나 줄인다. 그래서 처음 찍기 전에 지나는 바퀴가 어느 것도 값을 늘리지 않으면 값의 수는 늘 작다.
  값이 모자라 뒤집힌 뒤에는 값이 하나 이하이므로 처음부터 다시 잰다.
  산술의 종류, `ㅊ` 의 수와 모음, 배치에 조건이 없다. -/
namespace Aheui

/-- 명령이 늘리는 값의 수 -/
def up : Op → Nat | .readChr => 1 | .dup => 1 | _ => 0
/-- 명령이 줄이는 값의 수 -/
def dn (o : Op) : Nat := if o = .pop ∨ o = .br ∨ o ∈ arith then 1 else 0

/-- 이 자리에서 뒤집히지 않고 `맣` 에 닿을 수 있다. 두 쪽으로 나가는 것은 `ㅊ` 뿐이다. -/
inductive ToPr (g : List (List Char)) : Ctl → Prop where
  | pr {k} : fetch g k = .printChr → ToPr g k
  | go {k f} : fetch g k ≠ .halt → (f = false → fetch g k = .br) → ToPr g (next g k f) → ToPr g k

/-- 큐가 자라지 않는다: ψ 는 이 자리부터 값이 더 늘 수 있는 양이고 B 이하이다.
  처음 찍기 전에 갈 수 있고 뒤집히지 않고 `맣` 에 닿을 수 있는 자리에서만 따진다. -/
structure Flat (g : List (List Char)) (B : Nat) (ψ : Ctl → Nat) : Prop where
  le : ∀ k, ψ k ≤ B
  go : ∀ k f, Reach g k → ToPr g (next g k f) → fetch g k ≠ .halt → fetch g k ≠ .printChr → (f = false → fetch g k = .br) →
    ψ (next g k f) + up (fetch g k) ≤ ψ k + dn (fetch g k)

variable {src : List Char} {g : List (List Char)}

theorem flat_step {A B ψ} (hok : ∀ k, Okay A (fetch g k)) (K : Flat g B ψ) {x y : Conf} (hr : Reach g x.1) (ht : ToPr g y.1) (hq : qst g x = some y)
    (hx : ToPr g x.1 → x.2.2.1.length + ψ x.1 ≤ B + 1) : y.2.2.1.length + ψ y.1 ≤ B + 1 := by
  obtain ⟨k, s, l, i⟩ := x
  obtain ⟨k', s', l', i'⟩ := y
  obtain ⟨f, e, hk⟩ := qst_inv hq
  simp only at hr ht hx e hk ⊢; subst hk
  have b := K.le (next g k f)
  have go := K.go k f hr ht
  have hx := fun h h' => hx (.go h h' ht)
  have hn : fetch g k ≠ .halt := (pass_of e).1
  have li : ∀ v (l : List Int), (ins s v l).length = l.length + 1 := fun v l => by unfold ins; split <;> simp
  rcases hok k with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · rw [h] at e go; cases e
    have := go (by decide) (by decide) (by decide); have hx := hx (by rw [h]; decide) (fun h => nomatch h); simp [up, dn, arith] at this; omega
  · exact absurd h hn
  · rw [h] at e; cases l <;> cases e; simp; omega
  · rw [h] at e go; cases l <;> cases e
    · simp; omega
    · have := go (by decide) (by decide) (by decide); have hx := hx (by rw [h]; decide) (fun h => nomatch h); simp [up, dn] at this hx ⊢; omega
  · rw [h] at e go; cases l <;> cases e
    · simp; omega
    · have := go (by decide) (by decide) (fun _ => rfl); have hx := hx (by rw [h]; decide) (fun _ => h); simp [up, dn] at this hx ⊢; omega
  · rw [h] at e go; cases i <;> cases e <;>
    · have := go (by decide) (by decide) (by decide); have hx := hx (by rw [h]; decide) (fun h => nomatch h); simp [up, dn, arith] at this; rw [li]; omega
  · rw [h] at e go; cases l <;> cases e
    · simp; omega
    · have := go (by decide) (by decide) (by decide); have hx := hx (by rw [h]; decide) (fun h => nomatch h); simp [up, dn, arith] at this hx ⊢; omega
  · rw [h] at e go; cases e
    have := go (by decide) (by decide) (by decide); have hx := hx (by rw [h]; decide) (fun h => nomatch h); simp [up, dn, arith] at this
    split <;> simp <;> omega
  · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
    have hd : dn (fetch g k) = 1 := by unfold dn; rw [if_pos (.inr (.inr h))]
    rw [vexec_bin hp] at e; unfold vbin at e
    split at e
    · split at e
      · cases e
      · cases e
        have := go hn (fun h' => absurd (h' ▸ ‹fetch g k ∈ arith›) (by decide)) (fun h => nomatch h)
        have hx := hx hn (fun h => nomatch h)
        rw [hd] at this; rw [li]; simp at hx; omega
    · rename_i hs; cases e
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp; omega
      · simp; omega
      · exact absurd rfl (hs a b l)
  · rw [h] at e go; cases l <;> cases e
    · simp; omega
    · have := go (by decide) (by decide) (by decide); have hx := hx (by rw [h]; decide) (fun h => nomatch h); simp [up, dn, arith] at this hx
      split <;> simp <;> omega

theorem Quiet.reach {I N R} (Q : Quiet g I N R) : ∀ n, n ≤ N → Reach g (R n).1 := by
  intro n; induction n with
  | zero => intro _; rw [Q.st]; exact .st
  | succ n ih =>
    intro hn
    obtain ⟨f, e, hk⟩ := qst_inv (Q.go n (by omega))
    rw [hk]; exact .go (ih (by omega)) (pass_of e)
theorem acc_ne {a T} (ha : Accept (pb a ++ [1000]) T) : T ≠ [] := fun h0 => by
  obtain ⟨v, hv⟩ := acc ha
  obtain ⟨r, hr⟩ := head_pb a
  have := congrArg List.length hv
  have l1 := nlv_len v
  have l2 : fin1.length ≥ 4 := by decide
  rw [srt_pb, hr, h0] at this; simp at this; omega

/-- 처음 찍을 때까지 값은 B + 1 개를 넘지 않는다. -/
theorem flat_len {A B ψ I N R} (hok : ∀ k, Okay A (fetch g k)) (K : Flat g B ψ) (Q : Quiet g I N R) : (R N).2.2.1.length ≤ B + 1 := by
  have key : ∀ n, n ≤ N → ToPr g (R n).1 → (R n).2.2.1.length + ψ (R n).1 ≤ B + 1 := by
    intro n; induction n with
    | zero => intro _ _; rw [Q.st]; have := K.le start; show 0 + ψ start ≤ _; omega
    | succ n ih => intro hn ht; exact flat_step hok K (Q.reach n (by omega)) ht (Q.go n (by omega)) (ih (by omega))
  have := key N (Nat.le_refl _) (.pr Q.out.1); omega

/-- 값이 n 개 이하인 저장 공간의 수 -/
theorem card_len : ∀ n, Card (fun Q : List Int => Q.length ≤ n ∧ ∀ v ∈ Q, VB v) ((2^64 + 1)^n) := by
  intro n; induction n with
  | zero => exact (Card.nat 1).comap (fun _ => 0) (fun _ _ => Nat.zero_lt_one) fun Q Q' h h' _ =>
    (List.length_eq_zero_iff.1 (Nat.le_zero.1 h.1)).trans (List.length_eq_zero_iff.1 (Nat.le_zero.1 h'.1)).symm
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    refine (card_1.prod ih).comap (fun Q => (Q.take 1, Q.drop 1)) (fun Q h => ⟨⟨by simp; omega, fun v hv => h.2 v (List.mem_of_mem_take hv)⟩, by simp; omega, fun v hv => h.2 v (List.mem_of_mem_drop hv)⟩) fun Q Q' _ _ e => ?_
    simp only [Prod.mk.injEq] at e
    rw [← List.take_append_drop 1 Q, e.1, e.2, List.take_append_drop]

abbrev TG := Ctl × Bool × List Int × Nat
def VG (src : List Char) (c : TG) : Prop := LK (rows src) c.1 ∧ (fun _ => True) c.2.1 ∧ (c.2.2.1.length ≤ 8 ∧ ∀ v ∈ c.2.2.1, VB v) ∧ c.2.2.2 < 5
def RG (src : List Char) (a : Nat) (c : TG) : Prop := ∃ i m T, i <:+ fin1 ∧ i.length = c.2.2.2 ∧
  veval wrap64 (rows src) m c.1 (if c.2.1 then 21 else 0) c.2.2.1 i = some T ∧ Accept (pb a ++ [1000]) T
theorem numG : 2^20 * (4 * 3) * (2 * ((2^64 + 1)^8 * 5)) < 6^225 := by decide +kernel

/-- **처음 찍기 전에 큐가 자라지 않으면 풀이가 없다.** 산술 `A` 는 무엇이든 섞어 써도 되고, `ㅊ` 의 수와 배치에 조건이 없다. -/
theorem no_grow {A B ψ} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay A (fetch (rows src) k)) (K : Flat (rows src) B ψ) (hB : B ≤ 7) : False := by
  have cv : Card (VG src) _ := ((card_lk src).mono (Nat.mul_le_mul_right _ hc)).prod (card_bool.prod ((card_len 8).prod (Card.nat 5)))
  have cd : Card (fun a : Nat => a < 6^225) _ := cv.rel (R := RG src) (fun a _ => ?_) (fun a a' c hx hy r r' => ?_)
  · exact absurd numG (Nat.not_lt.2 cd.le)
  · obtain ⟨n0, T, e, ha⟩ := solve_veval h hok _ (valid_pb a 1000 (.inl rfl))
    obtain ⟨N, R, r0, r1, r2⟩ := quiet_of hok n0 (start, 0, [], ina a) T e (acc_ne ha)
    have Q : Quiet (rows src) (ina a) N R := ⟨r0, r1, r2⟩
    obtain ⟨m, hm⟩ := Q.left (T := T) ⟨n0, by rw [Q.st]; exact e⟩ N (Nat.le_refl _)
    have G := Q.good hok N (Nat.le_refl _)
    have l4 := end_len h hok Q
    have hs : (R N).2.2.2 <:+ fin1 := by
      have := G.i; rw [ina1] at this
      exact List.suffix_of_suffix_length_le this (List.suffix_append _ _) (Nat.le_trans l4 (by decide))
    refine ⟨((R N).1, decide ((R N).2.1 = 21), (R N).2.2.1, (R N).2.2.2.length), ⟨⟨by rw [r2.1]; decide, G.k⟩, trivial, ⟨by have := flat_len hok K Q; show (R N).2.2.1.length ≤ 8; omega, G.l⟩, by show (R N).2.2.2.length < 5; omega⟩, _, m, T, hs, rfl, ?_, ha⟩
    have : (if decide ((R N).2.1 = 21) = true then 21 else 0) = (R N).2.1 := by
      rcases G.s with e | e <;> rw [e] <;> rfl
    simp only [this]; exact hm
  · obtain ⟨x, n, T, a1, a2, a3, a4⟩ := r
    obtain ⟨x', n', T', b1, b2, b3, b4⟩ := r'
    have := suf_eq a1 b1 (a2.trans b2.symm); subst this
    have := veval_det _ _ _ _ _ _ _ _ a3 b3; subst this
    exact pb_inj hx hy a4 b4

/-! ### 읽는 바퀴 -/

/-- 되풀이해 읽지 못한다: ρ 는 이 자리부터 더 읽을 수 있는 글자 수이고 B 이하이다. -/
structure Starve (g : List (List Char)) (B : Nat) (ρ : Ctl → Nat) : Prop where
  le : ∀ k, ρ k ≤ B
  go : ∀ k f, Reach g k → ToPr g (next g k f) → fetch g k ≠ .halt → fetch g k ≠ .printChr → (f = false → fetch g k = .br) →
    ρ (next g k f) + (if fetch g k = .readChr then 1 else 0) ≤ ρ k

/-- **처음 찍기 전에 읽는 바퀴가 없으면 풀이가 없다.** -/
theorem no_feed {A B ρ} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay A (fetch (rows src) k)) (K : Starve (rows src) B ρ) (hB : B ≤ 1272) : False := by
  obtain ⟨a, _, ht⟩ := thick_ex h hc hok
  obtain ⟨n0, T, e, ha⟩ := solve_veval h hok _ (valid_pb a 1000 (.inl rfl))
  obtain ⟨N, R, r0, r1, r2⟩ := quiet_of hok n0 (start, 0, [], ina a) T e (acc_ne ha)
  have Q : Quiet (rows src) (ina a) N R := ⟨r0, r1, r2⟩
  have l4 := end_len h hok Q
  have dec : ∀ n, n < N → (R (n+1)).2.2.2.length ≤ (R n).2.2.2.length := fun n hn => (len_step hok (r1 n hn)).1
  -- 남은 입력이 1277 글자인 때
  obtain ⟨t, t1, t2⟩ : ∃ t, t ≤ N ∧ (R t).2.2.2.length = 1277 := by
    refine ivt (f := fun n => (R n).2.2.2.length) (L := 1277) (N := N) (fun n hn => ?_) ?_ (by simp only; omega)
    · have := (len_step hok (r1 n hn)).2; simp only; split at this <;> omega
    · simp only [Q.st]; rw [show ina a = _ from inp_tl a, List.length_append, tl_len]; omega
  have low : ∀ j, t + j ≤ N → (R (t+j)).2.2.2.length ≤ 1277 := by
    intro j; induction j with
    | zero => intro _; exact Nat.le_of_eq t2
    | succ j ih => intro hj; exact Nat.le_trans (dec (t+j) (by omega)) (ih (by omega))
  -- 그 뒤로는 뒤집히지 않는다
  have fw : ∀ j f, t + j < N → vexec wrap64 (fetch (rows src) (R (t+j)).1) (R (t+j)).2.1 (R (t+j)).2.2.1 (R (t+j)).2.2.2 = .ok f [] (R (t+j+1)).2.1 (R (t+j+1)).2.2.1 (R (t+j+1)).2.2.2 →
      f = false → fetch (rows src) (R (t+j)).1 = .br := fun j f hj e hf => Classical.byContradiction fun hb => by
    have := fwd_of (hok _) (ht N R Q (t+j) (by omega) (low j (by omega))) hb e; rw [hf] at this; cases this
  have pr : ∀ i j, t + j + i = N → ToPr (rows src) (R (t+j)).1 := by
    intro i; induction i with
    | zero => intro j hj; rw [show t + j = N by omega]; exact .pr r2.1
    | succ i ih =>
      intro j hj
      obtain ⟨f, e, hk⟩ := qst_inv (r1 (t+j) (by omega))
      exact .go (pass_of e).1 (fw j f (by omega) e) (hk ▸ ih (j+1) (by omega))
  have key : ∀ j, t + j ≤ N → (R (t+j)).2.2.2.length ≤ 1277 ∧ 1277 + ρ (R (t+j)).1 ≤ (R (t+j)).2.2.2.length + B := by
    intro j; induction j with
    | zero => intro _; have := K.le (R t).1; rw [Nat.add_zero, t2]; omega
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hq := r1 (t+j) (by omega)
      have l := len_step hok hq
      obtain ⟨f, e, hk⟩ := qst_inv hq
      have th := ht N R Q (t+j) (by omega) i1
      have := K.go (R (t+j)).1 f (Q.reach (t+j) (by omega)) (hk ▸ pr (N - (t+j+1)) (j+1) (by omega)) (pass_of e).1
        (fun hp => by have := th (by rw [hp]; decide); rw [hp] at e; exact nopr_of this e)
        (fw j f (by omega) e)
      rw [← hk] at this
      rw [← Nat.add_assoc]
      exact ⟨by omega, by split at this <;> simp_all <;> omega⟩
  have := (key (N - t) (by omega)).2
  rw [show t + (N - t) = N by omega] at this; omega

end Aheui
#print axioms Aheui.no_grow
#print axioms Aheui.no_feed
