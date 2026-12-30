import Close
import Feed
import Plus
/-! # 7자 풀이에서 되풀이 하나로 (다)
  7자 풀이가 있으면, 정해진 글자 c(없거나 `⏎` 이거나 `9⏎`) 뒤에 숫자가 이어지는 입력들에서 빈 큐로 `밯` 에서 시작해 옳게 끝나는 배치가 있고,
  그 배치는 표에 있는 되풀이를 돈다. -/
namespace Aheui
variable {src : List Char}

/-- 입력을 수로 적은 것 -/
def inpN : List (List Int) := [[955, 553, 377, 737, 797], [155, 553, 377, 737, 797]]

/-- 되풀이를 도는, 아직 살아 있는 시작 -/
structure Lasso (g : List (List Char)) (F : Fz) (tb : Nat → Nat → Bool) (c : List Nat) : Prop where
  ex : ∃ (G : Tile g) (V : View2) (p0 p : Ps) (u v : List Nat), p0.c = 1 ∧ G.Live V F p0 c ∧ Lp G V p0 p u v ∧ (u ++ v).length ≤ 60 ∧ tb (cde u) (cde (u ++ v)) = true

theorem lasso_of {g : List (List Char)} {A : List (List Nat)} (G : Tile g) (hok : ∀ k, Okay [.add] (fetch g k)) {tb} (hT : ∀ W p0 s a, W.Ok → a < 3 → Stt W p0 s a → Out W tb p0) {F : Fz} (hS : ∀ c ∈ A, ∃ b, Src F c b)
    (hA : ∀ c ∈ A, ∀ c', c' <:+ c → c' ∈ A) : ∀ n c k, c.length ≤ n → c ∈ A → LiveE g F k c → ∃ c' ∈ A, c' <:+ c ∧ Lasso g F tb c' := by
  intro n; induction n with
  | zero =>
    intro c k hn hc hl
    exact step c k hc hl fun c' _ h _ _ => by omega
  | succ n ih =>
    intro c k hn hc hl
    exact step c k hc hl fun c' k' h h1 h2 => by
      obtain ⟨c2, a1, a2, a3⟩ := ih c' k' (by omega) (hA c hc c' h1) h2
      exact ⟨c2, a1, a2.trans h1, a3⟩
where
  step (c k) (hc : c ∈ A) (hl : LiveE g F k c) (rec : ∀ c' k', c'.length < c.length → c' <:+ c → LiveE g F k' c' → ∃ c2 ∈ A, c2 <:+ c ∧ Lasso g F tb c2) : ∃ c' ∈ A, c' <:+ c ∧ Lasso g F tb c' := by
    apply Classical.byContradiction
    intro hno
    obtain ⟨b, hs⟩ := hS c hc
    obtain ⟨n, T, h1, h2⟩ := hl.2 b hs.hb
    rcases empty_runA hok _ _ _ _ hl.1 h1 with e | ⟨k', a1, a2, a3⟩
    · subst e
      obtain ⟨_, _, e, _⟩ := F.sg _ _ hs.hb h2
      cases e
    · obtain ⟨V, p0, s, a, ha, hst, he⟩ := G.start a1 a2
      have hc1 : p0.c = 1 := by match a, ha, hst with | 0, _, h => rw [h.2] | 1, _, h => rw [h.2] | 2, _, h => rw [h.2]
      have live : G.Live V F p0 c := fun z hz => by
        obtain ⟨n, T, h1, h2⟩ := hl.2 z hz
        obtain ⟨n', _, h3⟩ := a3 _ _ _ h1
        exact ⟨n', T, (he ..).symm.trans h3, h2⟩
      refine out_false G V hs hc1 live (hT _ _ _ _ (G.wd_ok V) ha hst) (fun u v p h4 h5 h6 => ?_) fun c' k' h4 h5 h6 => hno (rec c' k' h4 h5 h6)
      exact hno ⟨c, hc, List.suffix_refl _, ⟨G, V, p0, p, u, v, hc1, live, h4, h5, h6⟩⟩

def cs3 : List (List Nat) := [[], [10], [57, 10]]

/-- 목록 L 이 갖추어야 할 것: 첫 둘은 첫 숫자만 다르고 1 이 없는 것이 하나 있다 -/
def srcOk (L : List (List Int)) : Bool :=
  L.contains [955, 553, 377, 737, 797] && L.contains [155, 553, 377, 737, 797] && L.all fun ns => (cod ns).all (fun a => decide (1 ≤ a ∧ a ≤ 57)) && decide (17 ≤ (cod ns).length)

theorem Jt.srcs {p c neg A C} (J : Jt p c neg A C) {L} (hL : libOk L = true) (h2 : srcOk L = true) (o ho) : ∀ c ∈ cs3, ∃ b, Src (J.fz hL o ho) c b := by
  intro c hc
  unfold srcOk at h2
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨hx, hy⟩, hall⟩ := h2
  have vc : ∀ a ∈ c, Vk true 0 a := by
    have : ∀ c ∈ cs3, ∀ a ∈ c, 1 ≤ a ∧ a ≤ 57 * 2^0 ∧ (true = true → a % 10 = 0 ∨ 51 ≤ a) := by decide
    exact fun a ha => this c hc a ha
  have vb : ∀ a ∈ cod [955, 553, 377, 737, 797], Vk true 0 a := by
    have : ∀ a ∈ cod [955, 553, 377, 737, 797], 1 ≤ a ∧ a ≤ 57 * 2^0 ∧ (true = true → a % 10 = 0 ∨ 51 ≤ a) := by decide +kernel
    exact this
  refine ⟨cod [955, 553, 377, 737, 797], ⟨⟨_, hx, rfl⟩, fun a ha => ?_, ?_, ⟨57, 49, (cod [955, 553, 377, 737, 797]).tail, by decide, ⟨_, hx, by decide +kernel⟩, ⟨_, hy, by decide +kernel⟩⟩, fun a ha => ?_⟩⟩
  · rcases List.mem_append.1 ha with h | h
    · exact vc a h
    · exact vb a h
  · rintro _ ⟨ns, hn, rfl⟩
    refine ⟨fun a ha => ?_, (hall ns hn).2⟩
    rcases List.mem_append.1 ha with h | h
    · exact ⟨(vc a h).1, (vc a h).2.1, fun e => by cases e⟩
    · have := (hall ns hn).1 a h
      exact ⟨this.1, by simpa using this.2, fun e => by cases e⟩
  · have := (okc_text (C ++ [-1000]) a ha).1
    intro e; rw [e] at this; exact this rfl

theorem suf3 : ∀ c ∈ cs3, ∀ c', c' <:+ c → c' ∈ cs3 := by
  have key : ∀ c ∈ cs3, ∀ k ≤ 2, c.drop k ∈ cs3 := by decide
  have l2 : ∀ c ∈ cs3, c.length ≤ 2 := by decide
  intro c hc c' h
  have := l2 c hc
  rw [List.suffix_iff_eq_drop.1 h]
  exact key c hc _ (by omega)

/-- **7자 풀이가 `다` 를 쓰면, 표에 있는 되풀이를 도는 옳은 실행들이 있다.** 정해진 글자 c 는 없거나 `⏎` 이거나 `9⏎` 이다. -/
theorem plus_lasso (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (hs : Uses src .add) {L} (hL : libOk L = true) (h2 : srcOk L = true) {tb}
    (hT : ∀ W p0 s a, W.Ok → a < 3 → Stt W p0 s a → Out W tb p0) :
    ∃ p c0 neg A C, ∃ J : Jt p c0 neg A C, ∃ o ho, ∃ c ∈ cs3, Lasso (rows src) (J.fz hL o ho) tb c := by
  have B := plus_of h h7 hs
  obtain ⟨a, ha, ⟨o0, k, w, ho, h5, h6, _, hR, hz⟩, hres⟩ := soon_pick h h7 (fun r c ch h h' => B.no_nop h h') B.okay
  obtain ⟨p, o2, e1, hp⟩ := rch_prefix B.okay hR
  have e2 : p ++ (w ++ text (bl 378 66 (a / 6^66))) = hd9 ++ text (bl 444 0 a) := by
    have e3 : (p ++ (w ++ text (bl 378 66 (a / 6^66)))) ++ (yy ++ fin1) = (hd9 ++ text (bl 444 0 a)) ++ (yy ++ fin1) := by
      rw [← inp_split ha, ← inp1, e1]; simp
    exact List.append_cancel_right e3
  obtain ⟨c, neg, A, C, J⟩ := feed_of ha hres (y := w ++ text (bl 378 66 (a / 6^66))) (by
    intro e
    have e := (List.append_eq_nil_iff.1 e).2
    have hl : (bl 378 66 (a / 6^66)).length = 756 := by rw [bl_len]
    cases hb : bl 378 66 (a / 6^66) with
    | nil => rw [hb] at hl; cases hl
    | cons v t => rw [hb, text_cons'] at e; simp at e) e2
  -- 앞부분의 출력은 한 글자 이하이다
  have ho2 : o2.length ≤ 1 := by
    obtain ⟨n, T, e, _⟩ := solve_veval h B.okay _ (valid_ba a 1000 (.inl rfl))
    rw [inp1, inp_split ha] at e
    obtain ⟨m, T', f1, f2⟩ := hz _ _ _ e
    rw [← e2, List.append_assoc] at e
    obtain ⟨m', T2, f3, f4⟩ := hp _ _ _ e
    have := veval_det _ _ _ _ _ _ _ _ f1 f3
    subst this
    rw [← List.append_cancel_right (f2.symm.trans f4)]; exact ho
  obtain ⟨G⟩ := B.tile
  have hc : c ∈ cs3 := by rcases J.c3 with e | e | e <;> rw [e] <;> decide
  have live : LiveE (rows src) (J.fz hL o2 ho2) k c := by
    refine ⟨by omega, ?_⟩
    rintro _ ⟨ns, hn, rfl⟩
    obtain ⟨n, T, e, hacc⟩ := solve_veval h B.okay _ (J.valid hL hn)
    obtain ⟨q1, q2, _, _⟩ := libOk_1 hL hn
    obtain ⟨v, t, rfl⟩ : ∃ v t, ns = v :: t := by cases ns with | nil => cases q1 | cons v t => exact ⟨v, t, rfl⟩
    have e3 := J.eq v t (q2 v (List.mem_cons_self ..)).1 (by simpa using q1)
    unfold nms at e; rw [← e3] at e
    obtain ⟨m, T', f1, f2⟩ := hp _ _ _ e
    exact ⟨m, T', f1, _, hn, rfl, by rw [← f2]; exact hacc⟩
  obtain ⟨c', g1, _, g3⟩ := lasso_of G B.okay hT (J.srcs hL h2 o2 ho2) suf3 c.length c k (Nat.le_refl _) hc live
  exact ⟨p, c, neg, A, C, J, o2, ho2, c', g1, g3⟩

end Aheui
#print axioms Aheui.plus_lasso
