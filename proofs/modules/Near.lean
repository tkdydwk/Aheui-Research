import Same
import Reach
/-! # `상` 을 처음 40개의 수 안에서 만나는 입력
  `상` 을 지나면 큐가 비므로 그 앞에서 읽은 것을 모두 잃는다. 뒤쪽 입력이 같으면 답도 몇 가지 안 되므로, `상` 을 늦게 만나는 입력은 적다.
  그래서 `early_sel` 의 `상` 을 처음 40개의 수 안에서 만나는 것으로 고를 수 있다(`near_sel`). 그 뒤의 입력은 마음대로 바꾸어도 된다. -/
namespace Aheui
variable {src : List Char}

/-- `상` 까지 읽은 것이 c 이면, 뒤에 무엇이 오든 k 에서 빈 큐로 시작한다. -/
def Cuts (g : List (List Char)) (c o : List Char) (k : Ctl) (s : Nat) (l : List Int) : Prop :=
  ∀ w n T, veval wrap64 g n start 0 [] (c ++ w) = some T → ∃ m T', veval wrap64 g m k s l w = some T' ∧ T = o ++ T'

theorem bl_up : ∀ n i a, ∀ x ∈ bl n i a, x < bs (i + n) := by
  intro n; induction n with
  | zero => intro i a x h; cases h
  | succ n ih =>
    intro i a x hx
    have hp := pq_r (a % 6)
    have mono : ∀ j, bs (i + 1) ≤ bs (i + 1 + j) := by
      intro j; induction j with
      | zero => exact Int.le_refl _
      | succ j ih => have := bs_lt (i+1+j); rw [show i+1+(j+1) = i+1+j+1 by omega]; omega
    have h2 := bs_lt i; have h3 := mono n
    rw [show i + (n+1) = i + 1 + n by omega]
    simp only [bl, List.mem_cons] at hx
    rcases hx with e | e | e
    · omega
    · omega
    · exact ih _ _ x e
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
theorem acc_min {xs T} (h : Accept xs T) (h0 : xs ≠ []) : ∃ a v r, a ∈ xs ∧ (∀ x ∈ xs, a ≤ x) ∧ T ++ nlv v = showInt a ++ '\n' :: r := by
  obtain ⟨v, hv⟩ := acc h
  obtain ⟨a, r, e, h1, h2⟩ := srt_min xs h0
  exact ⟨a, v, _, h1, h2, by rw [hv, e, text_cons']⟩

theorem nlv_len (v) : (nlv v).length ≤ 1 := by cases v <;> decide
theorem cut_two {T l : List Char} {v a b} (h : T ++ nlv v = a :: b :: l) (hl : 2 ≤ l.length) : ∃ r, T = a :: b :: r := by
  rcases T with _ | ⟨x, _ | ⟨z, T⟩⟩
  · have := congrArg List.length h; have := nlv_len v; simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
  · have := congrArg List.length h; have := nlv_len v; simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
  · simp at h; exact ⟨T, by rw [h.1, h.2.1]⟩

theorem rch_cuts {A g} (hok : ∀ k, Okw A (fetch g k)) {I0 k s l i} (h : Rch g I0 k s l i) : ∃ c o, I0 = c ++ i ∧ Cuts g c o k s l := by
  induction h with
  | st => exact ⟨[], [], rfl, fun w n T h => ⟨n, T, h, rfl⟩⟩
  | @go k s l i f out s' l' i' _ hi e ih =>
    obtain ⟨c, o, h1, h2⟩ := ih
    by_cases hr : fetch g k = .readChr
    · cases i with
      | nil => exact absurd rfl hi
      | cons a i =>
        have e' : ∀ w, vexec wrap64 (fetch g k) s l (a :: w) = .ok f out s' l' w ∧ i' = i := fun w => by rw [hr] at e ⊢; cases e; exact ⟨rfl, rfl⟩
        refine ⟨c ++ [a], o ++ out, by rw [h1, (e' []).2]; simp, fun w n T h => ?_⟩
        rw [List.append_assoc] at h
        obtain ⟨m, T1, a1, a2⟩ := h2 _ n T h
        obtain ⟨m', T2, b1, b2⟩ := vstep a1 (e' w).1
        exact ⟨m', T2, b1, by rw [a2, b2, List.append_assoc]⟩
    · obtain ⟨a, b⟩ := ex_inpn (hok k) hr e
      refine ⟨c, o ++ out, by rw [a]; exact h1, fun w n T h => ?_⟩
      obtain ⟨m, T1, a1, a2⟩ := h2 _ n T h
      obtain ⟨m', T2, b1, b2⟩ := vstep a1 (b w)
      exact ⟨m', T2, b1, by rw [a2, b2, List.append_assoc]⟩

theorem rch_reach {g I0 k s l i} (h : Rch g I0 k s l i) : Reach g k := by
  induction h with
  | st => exact .st
  | go _ _ e ih => exact .go ih (pass_of e)

/-- 빈칸을 건너뛰면 명령이 있는 자리이다. -/
theorem skip_nop {g l i} : ∀ n k T, k.s ≤ 2 → veval wrap64 g n k 21 l i = some T → ∃ k' m, LK g k' ∧ veval wrap64 g m k' 21 l i = some T := by
  intro n; induction n with
  | zero => intro k T _ h; cases h
  | succ n ih =>
    intro k T hk h
    by_cases hn : fetch g k = .nop
    · obtain ⟨T1, h1, rfl⟩ := veval_ok (show vexec wrap64 (fetch g k) 21 l i = .ok true [] 21 l i by rw [hn]; rfl) h
      exact ih _ _ (next_s hk) h1
    · exact ⟨k, n+1, ⟨hn, hk⟩, h⟩

/-- `상` 을 처음 40개의 수보다 뒤에서 만난다. 뒤쪽 수가 같으면 출력은 c 로 정해진다. -/
def Far (src : List Char) (a : Nat) : Prop := ∃ x k n T, x <:+ text (bl 424 20 (a / 6^20)) ∧ LK (rows src) k ∧ veval wrap64 (rows src) n k 21 [] (x ++ (yy ++ fin1)) = some T ∧
  ∃ b v, ob b ++ T ++ nlv v = text (ba a) ++ fin1

abbrev FarC := Bool × Bool × Ctl × Nat × Nat
def VFar (src : List Char) (c : FarC) : Prop := (fun _ => True) c.1 ∧ (fun _ => True) c.2.1 ∧ LK (rows src) c.2.2.1 ∧ c.2.2.2.1 < 4060 ∧ c.2.2.2.2 < 6^424
def RFar (src : List Char) (a : Nat) (c : FarC) : Prop := a / 6^20 = c.2.2.2.2 ∧ ∃ x n T, x <:+ text (bl 424 20 (a / 6^20)) ∧ x.length = c.2.2.2.1 ∧
  veval wrap64 (rows src) n c.2.2.1 21 [] (x ++ (yy ++ fin1)) = some T ∧ ob c.1 ++ T ++ nlv c.2.1 = text (ba a) ++ fin1

theorem split20 {a} : text (bl 444 0 a) = text (bl 20 0 a) ++ text (bl 424 20 (a / 6^20)) := by
  rw [← text_app]; exact congrArg text (bl_app 20 424 0 a)

set_option exponentiation.threshold 2000 in
theorem far_card (hc : hangulCount src ≤ 2^20) : Card (fun a => a < 6^444 ∧ Far src a) (2 * (2 * (2^20 * (4 * 3) * (4060 * 6^424)))) := by
  have cv : Card (VFar src) _ := card_bool.prod (card_bool.prod (((card_lk src).mono (Nat.mul_le_mul_right _ hc)).prod ((Card.nat 4060).prod (Card.nat (6^424)))))
  refine cv.rel (R := RFar src) ?_ ?_
  · rintro a ⟨ha, x, k, n, T, h1, h2, h3, b, v, h4⟩
    refine ⟨(b, v, k, x.length, a / 6^20), ⟨trivial, trivial, h2, ?_, Nat.div_lt_of_lt_mul ?_⟩, rfl, x, n, T, h1, rfl, h3, h4⟩
    · have l1 := h1.length_le
      have l2 := congrArg List.length (inp1 a)
      rw [len_inp, ba_split ha, split20] at l2
      simp only [List.length_append] at l2
      show x.length < 4060; omega
    · rw [← Nat.pow_add]; exact ha
  · rintro a a' c ⟨ha, _⟩ ⟨ha', _⟩ ⟨e, x, n, T, h1, h2, h3, h4⟩ ⟨e', x', n', T', h1', h2', h3', h4'⟩
    rw [e'.trans e.symm] at h1'
    have := suf_eq h1 h1' (by rw [h2, h2']); subst this
    have := veval_det _ _ _ _ _ _ _ _ h3 h3'; subst this
    rw [h4] at h4'
    have := text_inj2 _ _ (fun x hx => (ba_mem hx).2.2) (fun x hx => (ba_mem hx).2.2) (List.append_cancel_right h4')
    have hp : (6:Nat)^444 ≤ 6^450 := Nat.pow_le_pow_right (by decide) (by decide)
    exact bl_inj 450 0 a a' (Nat.lt_of_lt_of_le ha hp) (Nat.lt_of_lt_of_le ha' hp) this

set_option exponentiation.threshold 2000 in
theorem numNear : nS + (nX * 6^219 + 6^225 * nK nW) + 2 * (2 * (2^20 * (4 * 3) * (4060 * 6^424))) < 6^444 := by decide +kernel

set_option exponentiation.threshold 2000 in
/-- **모든 풀이는 `상` 을 처음 40개의 수 안에서 만난다.** 어떤 입력에서 c 까지 읽고 `상` 을 지나며, c 뒤의 입력을 무엇으로 바꾸어도 그렇다. -/
theorem near_selw {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okw A (fetch (rows src) k)) :
    ∃ a c o k r, r ≠ [] ∧ c ++ r = hd9 ++ text (bl 20 0 a) ∧ k.s ≤ 2 ∧ Reach (rows src) k ∧ Cuts (rows src) c o k 21 [] := by
  classical
  apply Classical.byContradiction
  intro hno
  have tot : ∀ a, a < 6^444 → ¬ Early src a ∨ Far src a := by
    intro a ha
    by_cases he : Early src a
    · right
      obtain ⟨o, k, x, x0, x1, ho, _, k2, hR, hz⟩ := he
      have x2 : x <:+ text (bl 424 20 (a / 6^20)) := by
        rw [split20, ← List.append_assoc] at x1
        obtain ⟨c0, x1⟩ := x1
        rcases List.append_eq_append_iff.1 x1 with ⟨t, t1, rfl⟩ | ⟨t, _, h⟩
        · by_cases t0 : t = []
          · subst t0; rw [List.nil_append]; exact List.suffix_rfl
          · exfalso
            obtain ⟨c, o', c1, c2⟩ := rch_cuts hok hR
            refine hno ⟨a, c, o', k, t, t0, ?_, k2, rch_reach hR, c2⟩
            rw [inp1, inp_split ha, split20] at c1
            have : (hd9 ++ text (bl 20 0 a)) ++ (text (bl 424 20 (a / 6^20)) ++ (yy ++ fin1)) = (c ++ t) ++ (text (bl 424 20 (a / 6^20)) ++ (yy ++ fin1)) := by
              simpa [List.append_assoc] using c1
            exact (List.append_cancel_right this).symm
        · exact ⟨t, h.symm⟩
      obtain ⟨n, T, e, hA⟩ := solve_vevalw h hok _ (valid_ba a 1000 (.inl rfl))
      rw [inp1, inp_split ha] at e
      obtain ⟨m, T', e1, e2⟩ := hz _ n T e
      obtain ⟨k', m', q1, q2⟩ := skip_nop _ _ _ k2 e1
      obtain ⟨v, hv⟩ := acc hA
      rw [srt1] at hv
      obtain ⟨r, hr⟩ := ba_head a
      obtain ⟨b, hb⟩ : ∃ b, o = ob b := by
        rcases o with _ | ⟨y, _ | ⟨z, o⟩⟩
        · exact ⟨true, rfl⟩
        · rw [e2, hr] at hv; simp at hv; exact ⟨false, by rw [hv.1]; rfl⟩
        · simp at ho
      exact ⟨x, k', m', T', x2, q1, q2, b, v, by rw [← hb, ← e2]; exact hv⟩
    · exact .inl he
  have cd := Card.union (P := fun a => a < 6^444) ((late_card h hc hok).sub fun a ha => ha) (far_card hc) tot
  exact absurd numNear (Nat.not_lt.2 cd.le)
theorem near_seln {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okn A (fetch (rows src) k)) :
    ∃ a c o k r, r ≠ [] ∧ c ++ r = hd9 ++ text (bl 20 0 a) ∧ k.s ≤ 2 ∧ Reach (rows src) k ∧ Cuts (rows src) c o k 21 [] := near_selw h hc fun k => .inl (hok k)
theorem near_sel {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay A (fetch (rows src) k)) :
    ∃ a c o k r, r ≠ [] ∧ c ++ r = hd9 ++ text (bl 20 0 a) ∧ k.s ≤ 2 ∧ Reach (rows src) k ∧ Cuts (rows src) c o k 21 [] := near_seln h hc fun k => .inl (hok k)

end Aheui
#print axioms Aheui.near_sel
