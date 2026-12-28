import StackF
import StackG
/-! # 정리 S (8): 결론 -/
namespace Aheui

def nA : Nat := 2^20 * 36 * (2 * 2^64)
def nU : Nat := 3 * (2^64 * 2^64)
def nG : Nat := nA * 2^64
def nH : Nat := 1 + (nG + 1) * (4059 + 1)
def nX : Nat := 2 * (nA * (nU * 1801))
def nY : Nat := nA * (nU * ((nH + 1) * (6 * 2)))

def tl (v : Bool) : List Char := if v then fin1 else ['1', '0', '0', '0']

theorem accept1 {a b T} (h : Accept (aL a ++ bL b ++ [1000]) T) : ∃ v, T = text (aL a) ++ text (bL b) ++ tl v := by
  rcases h with h | h
  · exact ⟨true, by rw [h, sort1]; rfl⟩
  · refine ⟨false, ?_⟩
    rw [sort1] at h
    have : fin1 = ['1', '0', '0', '0'] ++ ['\n'] := rfl
    rw [this, ← List.append_assoc] at h
    exact List.append_cancel_right h

theorem accept2 {a b T} (h : Accept (aL a ++ bL b ++ [-1000]) T) : ∃ r, T = '-' :: '1' :: r := by
  rcases h with h | h
  · rw [h, sort2]; exact ⟨_, rfl⟩
  · rw [sort2] at h
    rcases T with _ | ⟨x, _ | ⟨y, T⟩⟩
    · simp at h
    · simp at h
    · simp at h; exact ⟨T, by rw [h.1, h.2.1]⟩

theorem head1 {a b v} : ∃ r, text (aL a) ++ text (bL b) ++ tl v = '-' :: '9' :: r := by
  obtain ⟨r, e⟩ := textA_head a; rw [e]; exact ⟨_, rfl⟩

def q00 : Md := ⟨start, 0, 0⟩

section
variable {src : List Char} {t : Nat}

theorem solve_view {xs : List Int} (h : Solves wrap64 src) (ht : t ≠ 21) (ho : ∀ k, OneStack t (fetch (rows src) k)) (hv : Valid xs) :
    ∃ n T, seval wrap64 (rows src) n ⟨q00, [], inputText xs⟩ = some T ∧ Accept xs T := by
  obtain ⟨n, T, e, ha⟩ := h xs hv
  refine ⟨n, T, ?_, ha⟩
  rw [← eval_sview (w := wrap64) ht ho n (mem0 xs) q00 [] (inputText xs) ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩]
  exact e

theorem d4_mid (b : Nat) : D4 (text (bL b) ++ fin1) :=
  d4_text domB (by decide) (d4_line (p := ['1', '0', '0', '0']) (by decide) d4_nil) _ (bL_dom b)

theorem inv0 (a b : Nat) : SInv t ⟨q00, [], pre a ++ (text (bL b) ++ fin1)⟩ := by
  refine ⟨by show (1:Nat) ≤ 2; omega, .inl rfl, by show VB 0; unfold VB; omega, by simp, ?_⟩
  have h := d4_text domA (by decide) (d4_mid b) _ (aL_dom a)
  have := d4_line (p := ['9', '0', '1']) (by decide) h
  simpa [pre] using this

theorem nl_app {x y : List Char} (hx : NL x) (hy : NL y) : NL (x ++ y) := by
  rcases hy with e | ⟨z, e⟩
  · subst e; simpa using hx
  · subst e; exact .inr ⟨x ++ z, by simp⟩

theorem nl_pre (a : Nat) : NL (pre a) := nl_app (.inr ⟨['9', '0', '1'], rfl⟩) (text_nl _)

theorem mk_card (hc : hangulCount src ≤ 2^20) : Card (MK (rows src) t) nA :=
  (card_mk src t).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

theorem clash12 {a b v r} (h : text (aL a) ++ text (bL b) ++ tl v = '-' :: '1' :: r) : False := by
  obtain ⟨r', e⟩ := @head1 a b v
  rw [e] at h; simp at h

/-- a 부분을 막 다 읽은 때: b 와 상관없이 정해진다. -/
theorem first_part (h : Solves wrap64 src) (ht : t ≠ 21) (ho : ∀ k, OneStack t (fetch (rows src) k)) (hc : hangulCount src ≤ 2^20) (a : Nat) :
    ∃ (S : List Int) (q0 : Md) (o0 : List Char) (n0 : Nat), KK (rows src) q0.k ∧ S.length ≤ nH ∧
      ∀ Y, run wrap64 (rows src) n0 ⟨q00, [], pre a ++ Y⟩ = some (o0, ⟨q0, S, Y⟩) := by
  obtain ⟨N, T, e, ha⟩ := solve_view h ht ho (valid_ab a 0 1000 (.inl rfl))
  obtain ⟨v, eT⟩ := accept1 ha
  rw [input1] at e
  have hne : text (bL 0) ++ fin1 ≠ [] := by simp [fin1]
  rcases cross ho N q00 [] (pre a) T (nl_pre a) (by simp [pre]) (inv0 a 0) e with ⟨n, o, c, r1, r2, r3⟩ | r
  · rcases run_app hne (nl_pre a) r1 with ⟨x', _, i1, f⟩ | ⟨_, l⟩
    · rw [r2] at i1
      have hx : x' = [] := by
        have := congrArg List.length i1; simp only [List.length_append] at this
        exact List.length_eq_zero_iff.1 (by omega)
      subst hx
      refine ⟨c.l, c.q, o, n, .inr r3, ?_, fun Y => f Y⟩
      obtain ⟨T', m, _, e2, _⟩ := seval_split r1 e
      have hG : Card (fun x : Md × Int => MH (rows src) t x.1 x.2) nG := (mk_card (t := t) hc).prod card_vb
      refine height (L := 4059) ho hG n _ o c m T' (inv0 a 0) ?_ (.base (by simp)) (by rw [r2]; exact hne) r1 e2
      simp only [pre, List.length_append, lenA, lenB]; decide
    · rw [r2] at l; omega
  · exfalso
    obtain ⟨N', T', e', ha'⟩ := solve_view h ht ho (valid_ab a 0 (-1000) (.inr rfl))
    obtain ⟨r', eT'⟩ := accept2 ha'
    rw [input2] at e'
    have := seval_det (r _) e'
    rw [eT, eT'] at this; exact clash12 this

abbrev CF := List Char × Md × List Int × Nat
abbrev CB := Md × List Int × Nat × Nat × Bool
def UL (u : List Int) : Prop := u.length ≤ 2 ∧ ∀ x ∈ u, VB x
def VF (src : List Char) (t : Nat) (c : CF) : Prop := c.1 ∈ [[], ['-']] ∧ MK (rows src) t c.2.1 ∧ UL c.2.2.1 ∧ c.2.2.2 < 1801
def VK (src : List Char) (t : Nat) (c : CB) : Prop := MK (rows src) t c.1 ∧ UL c.2.1 ∧ c.2.2.1 < nH + 1 ∧ c.2.2.2.1 < 6 ∧ (fun _ => True) c.2.2.2.2

theorem card_vf (hc : hangulCount src ≤ 2^20) : Card (VF src t) nX :=
  (Card.list [[], ['-']]).prod ((mk_card hc).prod (card_u.prod (Card.nat 1801)))
theorem card_vk (hc : hangulCount src ≤ 2^20) : Card (VK src t) nY :=
  (mk_card hc).prod (card_u.prod ((Card.nat (nH+1)).prod ((Card.nat 6).prod card_bool)))

/-- 앞쪽 유형: b 와 코드 c 에서 a 를 읽어 낼 수 있다. -/
def RF (src : List Char) (t a b : Nat) (c : CF) : Prop := VF src t c ∧
  ∃ x A n R, x <:+ text (bL b) ∧ x.length = c.2.2.2 ∧ rel wrap64 (rows src) n ⟨c.2.1, c.2.2.1, x ++ fin1⟩ = some A ∧ c.1 ++ A = text (aL a) ++ R
/-- 뒤쪽 유형: a 와 코드 c 에서 b 를 읽어 낼 수 있다. -/
def RB (src : List Char) (t : Nat) (Sf : Nat → List Int) (a b : Nat) (c : CB) : Prop := VK src t c ∧
  ∃ i N B R, i <:+ fin1 ∧ i.length = c.2.2.2.1 ∧ seval wrap64 (rows src) N ⟨c.1, c.2.1 ++ (Sf a).drop c.2.2.1, i⟩ = some B ∧
    B = R ++ text (bL b) ++ tl c.2.2.2.2

theorem suf_eq {x y z : List Char} (h : x <:+ z) (h' : y <:+ z) (e : x.length = y.length) : x = y := by
  rw [List.suffix_iff_eq_drop.1 h, List.suffix_iff_eq_drop.1 h', e]

theorem rf_inj {a a' b c} (ha : a < 2^450) (ha' : a' < 2^450) (h : RF src t a b c) (h' : RF src t a' b c) : a = a' := by
  obtain ⟨_, x, A, n, R, h1, h2, h3, h4⟩ := h
  obtain ⟨_, x', A', n', R', h1', h2', h3', h4'⟩ := h'
  have := suf_eq h1 h1' (by rw [h2, h2']); subst this
  have := rel_det h3 h3'; subst this
  rw [h4] at h4'
  have := (List.append_inj h4' (by rw [lenA, lenA])).1
  exact aL_inj ha ha' (domA.text_inj _ _ (by simp [aL]) (aL_dom a) (aL_dom a') this)

theorem rb_inj {Sf a b b' c} (hb : b < 2^450) (hb' : b' < 2^450) (h : RB src t Sf a b c) (h' : RB src t Sf a b' c) : b = b' := by
  obtain ⟨_, i, N, B, R, h1, h2, h3, h4⟩ := h
  obtain ⟨_, i', N', B', R', h1', h2', h3', h4'⟩ := h'
  have := suf_eq h1 h1' (by rw [h2, h2']); subst this
  have := seval_det h3 h3'; subst this
  rw [h4] at h4'
  have e1 := List.append_cancel_right h4'
  have := (List.append_inj' e1 (by rw [lenB, lenB])).2
  exact bL_inj hb hb' (domB.text_inj _ _ (by simp [bL]) (bL_dom b) (bL_dom b') this)

theorem total (h : Solves wrap64 src) (ht : t ≠ 21) (ho : ∀ k, OneStack t (fetch (rows src) k)) (Sf : Nat → List Int) (a : Nat)
    (hS : ∃ (q0 : Md) (o0 : List Char) (n0 : Nat), KK (rows src) q0.k ∧ (Sf a).length ≤ nH ∧
      ∀ Y, run wrap64 (rows src) n0 ⟨q00, [], pre a ++ Y⟩ = some (o0, ⟨q0, Sf a, Y⟩)) (b : Nat) :
    (∃ c, RF src t a b c) ∨ (∃ c, RB src t Sf a b c) := by
  obtain ⟨q0, o0, n0, hk, hlen, hrun⟩ := hS
  obtain ⟨N, T, e, hacc⟩ := solve_view h ht ho (valid_ab a b 1000 (.inl rfl))
  obtain ⟨v, eT⟩ := accept1 hacc
  rw [input1] at e
  obtain ⟨N', T', e', hacc'⟩ := solve_view h ht ho (valid_ab a b (-1000) (.inr rfl))
  obtain ⟨r', eT'⟩ := accept2 hacc'
  rw [input2] at e'
  have good : ∀ n o c x, run wrap64 (rows src) n ⟨q00, [], pre a ++ (text (bL b) ++ fin1)⟩ = some (o, c) → c.i = x ++ fin1 → o ∈ [[], ['-']] := by
    intro n o c x hr hi
    rw [← List.append_assoc] at hr
    rcases run_app (by simp [fin1]) (nl_app (nl_pre a) (text_nl _)) hr with ⟨x', _, _, f⟩ | ⟨_, l⟩
    · have f2 := f fin2
      rw [List.append_assoc] at hr f2
      obtain ⟨T1, _, p1, _⟩ := seval_split hr e
      obtain ⟨T2, _, p2, _⟩ := seval_split f2 e'
      obtain ⟨r1, p3⟩ := @head1 a b v
      rw [eT, p3] at p1; rw [eT'] at p2
      rcases o with _ | ⟨x1, _ | ⟨x2, o⟩⟩
      · simp
      · simp at p1; simp [← p1.1]
      · simp at p1 p2; rw [← p1.2.1] at p2; simp at p2
    · rw [hi, List.length_append] at l; omega
  have hr0 := hrun (text (bL b) ++ fin1)
  obtain ⟨T1, m, p1, p2, _⟩ := seval_split hr0 e
  have hTl : 2 ≤ T.length := by obtain ⟨r1, p3⟩ := @head1 a b v; rw [eT, p3]; simp
  obtain ⟨q', u', x', o', A, n', j', m', s1, s2, s3, s4, s5, qr, ur, jr, ir, Nr, B, w1, w2, w3, w4, w5, w6, w7⟩ :=
    split2 ho _ (inv0 (t := t) a b) (Sf a) (text (bL b)) fin1 (by simp [fin1]) T hTl
      (fun n o c x hr hi => by have := good n o c x hr hi; simp at this; rcases this with e | e <;> simp [e])
      m n0 q0 [] 0 (text (bL b)) o0 T1 (by simpa using hr0) (text_nl _) (List.suffix_refl _) (by simp) hk (Nat.zero_le _) (by simpa using p2) p1
  have I1 := (inv0 (t := t) a b).run ho s1
  by_cases hlenA : 2250 ≤ (o' ++ A).length
  · left
    refine ⟨(o', q', u', x'.length), ⟨good _ _ _ _ s1 rfl, ⟨s4, I1.s, I1.p⟩, ⟨s3, fun x hx => I1.l x (by simp [hx])⟩, ?_⟩, x', A, n', ?_⟩
    · have := s2.length_le; rw [lenB] at this; simp only; omega
    · have w8 := w7.symm.trans eT
      rw [List.append_assoc (text (aL a))] at w8
      refine ⟨(o' ++ A).drop 2250, s2, rfl, s5, ?_⟩
      have t1 : (o' ++ A ++ B).take 2250 = (o' ++ A).take 2250 := List.take_append_of_le_length hlenA
      have t2 : (text (aL a) ++ (text (bL b) ++ tl v)).take 2250 = text (aL a) := by
        rw [List.take_append_of_le_length (by rw [lenA]; exact Nat.le_refl _), List.take_of_length_le (by rw [lenA]; exact Nat.le_refl _)]
      rw [w8, t2] at t1
      show o' ++ A = _
      rw [t1, List.take_append_drop]
  · right
    refine ⟨(qr, ur, jr, ir.length, v), ⟨⟨w1, w5.s, w5.p⟩, ⟨w2, fun x hx => w5.l x (by simp [hx])⟩, by simp only; omega,
      by have := w4.length_le; simp only [fin1, List.length_cons, List.length_nil] at this ⊢; omega, trivial⟩, ir, Nr, B, (text (aL a)).drop (o' ++ A).length, w4, rfl, w6, ?_⟩
    have w8 := w7.symm.trans eT
    rw [List.append_assoc (text (aL a))] at w8
    have := congrArg (List.drop (o' ++ A).length) w8
    rw [List.drop_left, List.drop_append_of_le_length (by rw [lenA]; omega)] at this
    rw [this]; simp

theorem numbers : nX * 2^450 + 2^450 * nY < 2^450 * 2^450 := by decide

theorem pairs_list : ∃ L : List (Nat × Nat), L.Nodup ∧ L.length = 2^450 * 2^450 ∧ ∀ x ∈ L, x.1 < 2^450 ∧ x.2 < 2^450 := by
  generalize hK : 2^450 = K
  have hK0 : 0 < K := by rw [← hK]; exact Nat.pow_pos (by decide)
  refine ⟨(List.range (K * K)).map fun n => (n / K, n % K), ?_, by simp, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.pairwise_lt_range.imp ?_
    intro i j hij e
    simp at e
    have h1 := Nat.div_add_mod i K; have h2 := Nat.div_add_mod j K
    rw [e.1, e.2] at h1; omega
  · intro x hx
    obtain ⟨n, hn, e⟩ := List.mem_map.1 hx
    subst e
    exact ⟨Nat.div_lt_of_lt_mul (List.mem_range.1 hn), Nat.mod_lt _ hK0⟩

/-- **정리 S.** 64비트에서, 한글이 2^20 자 이하이고 기본 스택과 스택 t 하나만 고르며(t 는 큐가 아니고, 기본 스택이 아니면 t 로 옮기는 `ㅆ` 이 없다)
  큐를 쓰지 않는 코드는 풀이가 아니다. -/
theorem theorem_S (ht : t ≠ 21) (ho : ∀ k, OneStack t (fetch (rows src) k)) (hc : hangulCount src ≤ 2^20) : ¬ Solves wrap64 src := by
  intro h
  classical
  let Sf : Nat → List Int := fun a => (first_part h ht ho hc a).choose
  have hS : ∀ a, ∃ (q0 : Md) (o0 : List Char) (n0 : Nat), KK (rows src) q0.k ∧ (Sf a).length ≤ nH ∧
      ∀ Y, run wrap64 (rows src) n0 ⟨q00, [], pre a ++ Y⟩ = some (o0, ⟨q0, Sf a, Y⟩) := fun a => (first_part h ht ho hc a).choose_spec
  have tot := fun a b => total h ht ho Sf a (hS a) b
  have c1 : Card (fun x : CF × Nat => VF src t x.1 ∧ x.2 < 2^450) (nX * 2^450) := (card_vf hc).prod (Card.nat _)
  have c2 : Card (fun x : Nat × CB => x.1 < 2^450 ∧ VK src t x.2) (2^450 * nY) := (Card.nat _).prod (card_vk hc)
  let F : Nat × Nat → (CF × Nat) ⊕ (Nat × CB) := fun x =>
    if hx : ∃ c, RF src t x.1 x.2 c then .inl (hx.choose, x.2) else
      .inr (x.1, if hy : ∃ c, RB src t Sf x.1 x.2 c then hy.choose else (q00, [], 0, 0, true))
  have c3 : Card (fun x : Nat × Nat => x.1 < 2^450 ∧ x.2 < 2^450) (nX * 2^450 + 2^450 * nY) := by
    have F1 : ∀ a b (hx : ∃ c, RF src t a b c), F (a, b) = .inl (hx.choose, b) := fun a b hx => dif_pos hx
    have F2 : ∀ a b (hx : ¬ ∃ c, RF src t a b c) (hy : ∃ c, RB src t Sf a b c), F (a, b) = .inr (a, hy.choose) := by
      intro a b hx hy
      refine (dif_neg hx).trans ?_
      exact congrArg (fun z => Sum.inr (a, z)) (dif_pos hy)
    refine (c1.or c2).comap F ?_ ?_
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      by_cases hx : ∃ c, RF src t a b c
      · rw [F1 a b hx]; exact ⟨hx.choose_spec.1, hb⟩
      · have hy := (tot a b).resolve_left hx
        rw [F2 a b hx hy]; exact ⟨ha, hy.choose_spec.1⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩ ⟨ha', hb'⟩ e
      by_cases hx : ∃ c, RF src t a b c <;> by_cases hx' : ∃ c, RF src t a' b' c
      · rw [F1 a b hx, F1 a' b' hx'] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inl.inj e)
        subst e2
        have h1 := hx.choose_spec; rw [e1] at h1
        have e9 : a = a' := rf_inj ha ha' h1 hx'.choose_spec
        rw [e9]
      · rw [F1 a b hx, F2 a' b' hx' ((tot a' b').resolve_left hx')] at e; cases e
      · rw [F1 a' b' hx', F2 a b hx ((tot a b).resolve_left hx)] at e; cases e
      · have hy := (tot a b).resolve_left hx
        have hy' := (tot a' b').resolve_left hx'
        rw [F2 a b hx hy, F2 a' b' hx' hy'] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Sum.inr.inj e)
        subst e1
        have h1 := hy.choose_spec; rw [e2] at h1
        have e9 : b = b' := rb_inj hb hb' h1 hy'.choose_spec
        rw [e9]
  obtain ⟨L, l1, l2, l3⟩ := pairs_list
  have := c3.len L l1 l3
  rw [l2] at this
  exact absurd numbers (Nat.not_lt.2 this)

end
end Aheui
#print axioms Aheui.theorem_S
