import Thick
/-! # 방향이 있는 `ㅊ` 하나인 풀이는 낱말 하나로 읽는다
  두 낱말 정리(`fork_one`)와 거의 비는 입력이 드물다는 것(`thick_ex`)을 잇는다.
  그런 풀이가 있다면, 앞의 66묶음을 읽은 뒤부터 마지막 `ㅊ` 까지 자리의 움직임은 값과 상관없는 한 가지 되풀이이고, 그때 남은 글자는 12·(글자 수) + 4 개 이하이다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

abbrev ina (a : Nat) : List Char := inputText (pb a ++ [1000])

/-! ### 한 걸음의 성질 -/

/-- 값이 모자라지 않으면 `ㅊ` 말고는 뒤집히지 않는다. -/
theorem fwd_of {A o s l i f s' l' i'} (ho : Okay A o) (hl : o ≠ .nop → 2 ≤ l.length) (hb : o ≠ .br) (h : vexec wrap64 o s l i = .ok f [] s' l' i') : f = true := by
  rcases ho with e | e | e | e | e | e | e | e | ⟨_, e⟩ | e
  · subst e; cases h; rfl
  · subst e; cases h
  · subst e; cases l <;> cases h; simp at hl
  · subst e; cases l <;> cases h
    · simp at hl
    · rfl
  · exact absurd e hb
  · subst e; cases i <;> cases h <;> rfl
  · subst e; cases l <;> cases h
    · simp at hl
    · rfl
  · subst e; cases h; rfl
  · have h2 := hl (fun h0 => by rw [h0] at e; simp [arith] at e)
    obtain ⟨p, hp⟩ := arith_bin (w := wrap64) e
    rw [vexec_bin hp] at h; unfold vbin at h
    split at h
    · split at h <;> cases h; rfl
    · rename_i hn
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp at h2
      · simp at h2
      · exact absurd rfl (hn a b l)
  · subst e; cases l <;> cases h
    · simp at hl
    · rfl
theorem nopr_of {s l i f s' l' i'} (hl : 2 ≤ l.length) (h : vexec wrap64 .printChr s l i = .ok f [] s' l' i') : False := by
  cases l with
  | nil => simp at hl
  | cons a l => cases h
theorem len_step {A} (hok : ∀ k, Okay A (fetch g k)) {x y : Conf} (h : qst g x = some y) :
    y.2.2.2.length ≤ x.2.2.2.length ∧ x.2.2.2.length ≤ y.2.2.2.length + (if fetch g x.1 = .readChr then 1 else 0) := by
  obtain ⟨f, e, _⟩ := qst_inv h
  refine ⟨(suf_ex (hok _) e).length_le, ?_⟩
  by_cases hr : fetch g x.1 = .readChr
  · rw [if_pos hr]; rw [hr] at e
    cases hi : x.2.2.2 with
    | nil => simp
    | cons c r => rw [hi] at e; injection e with _ _ _ _ e; rw [← e]; simp
  · rw [if_neg hr, (ex_inp (hok _) hr e).1]; exact Nat.le_refl _

/-- 실행 하나의 `ㅊ` 방향 -/
noncomputable def dirs {I N R} (Q : Quiet g I N R) (t : Nat) : Bool := if h : t < N then (qst_inv (Q.go t h)).choose else true
theorem dirs_ok {I N R} (Q : Quiet g I N R) {t} (h : t < N) :
    vexec wrap64 (fetch g (R t).1) (R t).2.1 (R t).2.2.1 (R t).2.2.2 = .ok (dirs Q t) [] (R (t+1)).2.1 (R (t+1)).2.2.1 (R (t+1)).2.2.2 ∧ (R (t+1)).1 = next g (R t).1 (dirs Q t) := by
  unfold dirs; rw [dif_pos h]; exact (qst_inv (Q.go t h)).choose_spec

/-- 값이 둘 이상인 동안의 실행은 두 낱말 정리의 조건에 맞는다. -/
theorem walk_of {A I N R t0} (hok : ∀ k, Okay A (fetch g k)) (Q : Quiet g I N R) (ht : ∀ n, t0 ≤ n → n ≤ N → fetch g (R n).1 ≠ .nop → 2 ≤ (R n).2.2.1.length) :
    Walk1 g (fun k => fetch g k = .printChr) (fun t => (R t).1) (dirs Q) t0 N where
  step t _ h := (dirs_ok Q h).2
  fwd t h0 h hb := fwd_of (hok _) (ht t h0 (by omega)) hb (dirs_ok Q h).1
  pre t h0 h hp := by
    have e := (dirs_ok Q h).1
    have := ht t h0 (by omega) (by rw [hp]; decide)
    rw [hp] at e; exact nopr_of this e
  hit := Q.out.1

/-! ### 처음 찍을 때에는 입력이 4글자 이하로 남았다 -/

theorem head_pb (a : Nat) : ∃ r, text (pb a) = '1' :: r := by
  have hp := pq_r (a % 6)
  have h0 : bs 225 = 100 := by decide
  show ∃ r, text (bl (224+1) 225 a) = _
  rw [bl, text_cons']
  obtain ⟨m, h1, h2, h3, h4⟩ := showB (v := bs 225 + (pq (a % 6)).1) (by unfold DB; omega)
  rw [h4, show3 h2 h3, show m / 100 = 1 by omega]
  exact ⟨_, rfl⟩
theorem hd1 {a c T} (h : Accept (pb a ++ [1000]) (c :: T)) : c = '1' := by
  obtain ⟨v, hv⟩ := acc h
  obtain ⟨r, hr⟩ := head_pb a
  rw [srt_pb, hr] at hv
  simp only [List.cons_append, List.cons.injEq] at hv; exact hv.1
theorem hd2 {a c T} (h : Accept (pb a ++ [-1000]) (c :: T)) : c = '-' := by
  obtain ⟨v, hv⟩ := acc h
  rw [sort_last _ _ (bl_pw 225 225 a (by omega)) (fun x hx => by have := pb_mem hx; unfold DB at this; omega), text_cons', show showInt (-1000) = ['-', '1', '0', '0', '0'] by decide] at hv
  simp only [List.cons_append, List.cons.injEq] at hv; exact hv.1
theorem ina1 (a) : ina a = (hd4 ++ text (pb a)) ++ fin1 := by
  unfold ina; rw [inp_pb]; congr 1
theorem ina2 (a) : inputText (pb a ++ [-1000]) = (hd4 ++ text (pb a)) ++ fin2 := by
  rw [inp_pb]; congr 1

theorem end_len {A a N R} (h : Solves wrap64 src) (hok : ∀ k, Okay A (fetch (rows src) k)) (Q : Quiet (rows src) (ina a) N R) : (R N).2.2.2.length ≤ 4 := by
  obtain ⟨n1, T1, e1, a1⟩ := solve_veval h hok _ (valid_pb a 1000 (.inl rfl))
  obtain ⟨n2, T2, e2, a2⟩ := solve_veval h hok _ (valid_pb a (-1000) (.inr rfl))
  have o1 := Q.left (T := T1) ⟨n1, by rw [Q.st]; exact e1⟩ N (Nat.le_refl _)
  have key : ∀ n, n ≤ N → (R n).2.2.2.length ≤ 4 ∨ ∃ x, (R n).2.2.2 = x ++ fin1 ∧ OutT (rows src) ((R n).1, (R n).2.1, (R n).2.2.1, x ++ fin2) T2 := by
    intro n; induction n with
    | zero => intro _; right; rw [Q.st]; exact ⟨hd4 ++ text (pb a), ina1 a, n2, by rw [ina2] at e2; exact e2⟩
    | succ n ih =>
      intro hn
      have hs := Q.go n (by omega)
      rcases ih (by omega) with h4 | ⟨x, hx, m, hm⟩
      · exact .inl (Nat.le_trans (len_step hok hs).1 h4)
      obtain ⟨f, e, hk⟩ := qst_inv hs
      by_cases hr : fetch (rows src) (R n).1 = .readChr
      · cases x with
        | nil =>
          left; rw [hr, hx] at e
          injection e with _ _ _ _ e; rw [← e]; decide
        | cons c x =>
          right; rw [hr, hx] at e
          injection e with e3 _ e4 e5 e6
          refine ⟨x, e6.symm, ?_⟩
          obtain ⟨m', T', b1, b2⟩ := vstep (f := true) (o := []) (s' := (R n).2.1) (l' := ins (R n).2.1 (c.toNat : Int) (R n).2.2.1) (i' := x ++ fin2) hm (by rw [hr]; rfl)
          rw [List.nil_append] at b2; subst b2
          exact ⟨m', by simp only [hk, ← e3, ← e4, ← e5]; exact b1⟩
      · right
        obtain ⟨b1, b2⟩ := ex_inp (hok _) hr e
        refine ⟨x, by rw [b1, hx], ?_⟩
        obtain ⟨m', T', b3, b4⟩ := vstep hm (b2 (x ++ fin2))
        rw [List.nil_append] at b4; subst b4
        exact ⟨m', by rw [hk]; exact b3⟩
  rcases key N (Nat.le_refl _) with h4 | ⟨x, _, o2⟩
  · exact h4
  · exfalso
    obtain ⟨p1, p2⟩ := Q.out
    cases hl : (R N).2.2.1 with
    | nil => exact p2 hl
    | cons v l =>
      obtain ⟨m1, q1⟩ := o1; obtain ⟨m2, q2⟩ := o2
      obtain ⟨_, T1', _, r1⟩ := vstep q1 (by rw [p1, hl]; rfl)
      obtain ⟨_, T2', _, r2⟩ := vstep q2 (by simp only [p1, hl]; rfl)
      rw [r1] at a1; rw [r2] at a2
      have := (hd1 a1).symm.trans (hd2 a2)
      exact absurd this (by decide)

/-! ### `ㅊ` 을 다시 만나지 않는 동안에는 몇 글자 못 읽는다 -/

/-- u 부터 N 까지 `ㅊ` 이 없으면 같은 자리에 두 번 서지 않는다. -/
theorem Walk1.inj {P : Ctl → Prop} {c d t0 N u} (W : Walk1 g P c d t0 N) (h0 : t0 ≤ u) (hb : ∀ i, u ≤ i → i < N → fetch g (c i) ≠ .br) {n m} (h1 : u ≤ n) (h2 : n < m) (h3 : m ≤ N) : c n ≠ c m := by
  intro e
  have e1 := W.go (t := n) (by omega) (N - m) (by omega) (fun i hi => hb _ (by omega) (by omega))
  have e2 := W.go (t := m) (by omega) (N - m) (by omega) (fun i hi => hb _ (by omega) (by omega))
  rw [e, ← e2, show m + (N - m) = N by omega] at e1
  exact W.pre (n + (N - m)) (by omega) (by omega) (by rw [e1]; exact W.hit)

theorem read_few {A I N R t0 u} (hok : ∀ k, Okay A (fetch (rows src) k)) (Q : Quiet (rows src) I N R) (W : Walk1 (rows src) (fun k => fetch (rows src) k = .printChr) (fun t => (R t).1) (dirs Q) t0 N)
    (h0 : t0 ≤ u) (hu : u ≤ N) (hb : ∀ i, u ≤ i → i < N → fetch (rows src) (R i).1 ≠ .br) : (R u).2.2.2.length ≤ (R N).2.2.2.length + hangulCount src * (4 * 3) := by
  classical
  let L : Nat → List Ctl := fun m => ((List.range m).filter fun j => decide (fetch (rows src) (R (u+j)).1 = .readChr)).map fun j => (R (u+j)).1
  have h1 : ∀ m, u + m ≤ N → (R u).2.2.2.length ≤ (R (u+m)).2.2.2.length + (L m).length := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have a := ih (by omega)
      have b := (len_step hok (Q.go (u+m) (by omega))).2
      have e : (L (m+1)).length = (L m).length + (if fetch (rows src) (R (u+m)).1 = .readChr then 1 else 0) := by
        simp only [L, List.range_succ, List.filter_append, List.map_append, List.length_append]
        by_cases hr : fetch (rows src) (R (u+m)).1 = .readChr <;> simp [hr]
      rw [e]; show _ ≤ (R (u+m+1)).2.2.2.length + _; omega
  have h2 : (L (N-u)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine ((List.pairwise_lt_range (n := N-u)).filter _).imp_of_mem fun {a b} ha hb' hab => ?_
    have := List.mem_range.1 (List.mem_filter.1 hb').1
    exact W.inj h0 hb (n := u+a) (m := u+b) (by omega) (by omega) (by omega)
  have h3 := (card_lk src).len _ h2 (by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    obtain ⟨j1, j2⟩ := List.mem_filter.1 hj
    have j1 := List.mem_range.1 j1
    exact ⟨by rw [of_decide_eq_true j2]; decide, (Q.good hok (u+j) (by omega)).k⟩)
  have := h1 (N-u) (by omega)
  rw [show u + (N-u) = N by omega] at this; omega

/-! ### 합치기 -/

/-- 입력 I 의 실행이 때 t0 부터 t1 까지 낱말 하나를 되풀이한다. t1 은 처음 찍기 전의 마지막 `ㅊ` 이다. -/
structure Solo (g : List (List Char)) (b : Bool) (r : Nat) (I : List Char) (N : Nat) (R : Nat → Conf) (t0 t1 : Nat) : Prop where
  quiet : Quiet g I N R
  le : t0 ≤ t1 ∧ t1 < N
  st : (R t0).2.2.2.length = 1277
  thick : ∀ n, t0 ≤ n → n ≤ N → fetch g (R n).1 ≠ .nop → 2 ≤ (R n).2.2.1.length
  br : fetch g (R t1).1 = .br
  word : ∀ t m, t0 ≤ t → t + m ≤ t1 → (R (t+m)).1 = itb g b m (R t).1
  turn : ∀ t, t0 ≤ t → t < t1 → fetch g (R t).1 = .br → ∃ v l, (R t).2.2.1 = v :: l ∧ decide (v ≠ 0) = b
  rest : (R t1).2.2.2.length ≤ r
  last : ∀ i, t1 < i → i < N → fetch g (R i).1 ≠ .br

theorem ivt {f : Nat → Nat} {L} : ∀ {N}, (∀ n, n < N → f n ≤ f (n+1) + 1) → L ≤ f 0 → f N ≤ L → ∃ n, n ≤ N ∧ f n = L := by
  intro N; induction N with
  | zero => intro _ h1 h2; exact ⟨0, Nat.le_refl _, by omega⟩
  | succ N ih =>
    intro h h1 h2
    by_cases e : f N ≤ L
    · obtain ⟨n, a, b⟩ := ih (fun n hn => h n (by omega)) h1 e; exact ⟨n, by omega, b⟩
    · exact ⟨N+1, Nat.le_refl _, by have := h N (by omega); omega⟩

/-- **낱말 하나로 읽는다.** b 는 코드만으로 정해지고, 거의 비지 않는 입력 모두에 같다. 산술은 어느 것이든 섞어 써도 된다. -/
theorem one_word (h : Solves wrap64 src) (hc : hangulCount src ≤ 100) (hok : ∀ k, Okay arith (fetch (rows src) k)) (hd : OneDir (rows src)) :
    ∃ b, (∃ a, a < 6^225 ∧ Thick (rows src) a) ∧ ∀ a, Thick (rows src) a → ∃ N R t0 t1, Solo (rows src) b (hangulCount src * (4 * 3) + 4) (ina a) N R t0 t1 := by
  obtain ⟨b, hb⟩ := fork_one hd.exit (fun k => fetch (rows src) k = .printChr)
  refine ⟨b, thick_ex h (Nat.le_trans hc (by decide)) hok, fun a ht => ?_⟩
  obtain ⟨n1, T1, e1, a1⟩ := solve_veval h hok _ (valid_pb a 1000 (.inl rfl))
  have hT : T1 ≠ [] := by
    intro e; subst e
    obtain ⟨v, hv⟩ := acc a1
    obtain ⟨r, hr⟩ := head_pb a
    rw [srt_pb, hr] at hv; cases v <;> simp [nlv] at hv
  obtain ⟨N, R, r0, r1, r2⟩ := quiet_of hok n1 (start, 0, [], ina a) T1 e1 hT
  have Q : Quiet (rows src) (ina a) N R := ⟨r0, r1, r2⟩
  have hN := end_len h hok Q
  obtain ⟨t0, ht0, hs⟩ := ivt (f := fun n => (R n).2.2.2.length) (L := 1277) (N := N) (fun n hn => by
      have := (len_step hok (r1 n hn)).2; simp only; split at this <;> omega)
    (by simp only [r0]; unfold ina; rw [inp_tl, List.length_append, tl_len]; omega) (by simp only; omega)
  have mono : ∀ m, t0 + m ≤ N → (R (t0+m)).2.2.2.length ≤ 1277 := by
    intro m; induction m with
    | zero => intro _; exact Nat.le_of_eq hs
    | succ m ih => intro hm; exact Nat.le_trans (len_step hok (r1 (t0+m) (by omega))).1 (ih (by omega))
  have thick : ∀ n, t0 ≤ n → n ≤ N → fetch (rows src) (R n).1 ≠ .nop → 2 ≤ (R n).2.2.1.length := fun n h1 h2 => ht N R Q n h2 (by have := mono (n - t0) (by omega); rwa [show t0 + (n - t0) = n by omega] at this)
  have W := walk_of hok Q thick
  have hex : ∃ i, t0 ≤ i ∧ i < N ∧ fetch (rows src) (R i).1 = .br := by
    apply Classical.byContradiction; intro hno
    have := read_few hok Q W (Nat.le_refl _) ht0 (fun i h1 h2 h3 => hno ⟨i, h1, h2, h3⟩)
    have hs : (R t0).2.2.2.length = 1277 := hs
    omega
  obtain ⟨i, i1, i2, i3⟩ := hex
  obtain ⟨t1, u1, u2, u3, u4⟩ := last_of (Q := fun i => fetch (rows src) (R i).1 = .br) i2 i3
  refine ⟨N, R, t0, t1, Q, ⟨by omega, u2⟩, hs, thick, u3, fun t m h1 h2 => W.iter (hb _ _ _ _ W) u2 u3 h1 m h2, fun t h1 h2 h3 => ?_, ?_, fun i h1 h2 => u4 i h1 h2⟩
  · have e := hb _ _ _ _ W t t1 h1 h2 u2 h3 u3
    have := thick t h1 (by omega) (by rw [h3]; decide)
    have k := (dirs_ok Q (t := t) (by omega)).1
    rw [h3] at k
    cases hl : (R t).2.2.1 with
    | nil => rw [hl] at this; simp at this
    | cons v l => rw [hl] at k; injection k with k; exact ⟨v, l, rfl, k.trans e⟩
  · have h1 := read_few hok Q W (u := t1+1) (by omega) (by omega) (fun i h1 h2 => u4 i (by omega) h2)
    have h2 := (len_step hok (r1 t1 u2)).2
    rw [if_neg (by rw [u3]; decide)] at h2
    omega

/-- 한쪽으로 나가면 다시는 `ㅊ` 을 만나지 않고 곧장 찍는다. 어느 쪽인지는 코드만으로 정해진다. -/
theorem one_exit (h : Solves wrap64 src) (hc : hangulCount src ≤ 100) (hok : ∀ k, Okay arith (fetch (rows src) k)) (hd : OneDir (rows src)) :
    ∃ b, ∀ k, fetch (rows src) k = .br → Hits1 (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k !b) := by
  obtain ⟨_, ⟨a, _, ha⟩, h2⟩ := one_word h hc hok hd
  obtain ⟨N, R, t0, t1, S⟩ := h2 a ha
  have W := walk_of hok S.quiet S.thick
  refine ⟨!(dirs S.quiet t1), fun k hk => ?_⟩
  have := W.hits S.le.1 S.le.2 S.last
  rw [W.step t1 S.le.1 S.le.2, hd.exit _ k _ S.br hk] at this
  rwa [Bool.not_not]

end Aheui
#print axioms Aheui.one_word
