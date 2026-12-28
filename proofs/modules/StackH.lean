import StackF
import StackG
/-! # 정리 S (8): 결론

스택 하나로 입력을 읽는 실행의 가짓수를 센다(`one_card`). 스택 실행이 끝난 뒤에 덧붙는 출력(*꼬리*)이 몇 가지 안 된다고만 가정한다.
정리 S 는 꼬리가 없는 경우이고, `상` 을 쓰는 코드(`AddD`)는 `상` 뒤의 출력이 꼬리인 경우이다. -/
namespace Aheui

def nA : Nat := 2^20 * 36 * (2 * 2^64)
def nU : Nat := 3 * (2^64 * 2^64)
def nG : Nat := nA * 2^64
def nH : Nat := 1 + (nG + 1) * (4059 + 1)
def nX : Nat := 2 * (nA * (nU * 1801))
/-- 뒤쪽 유형의 코드 수. `M` 은 꼬리의 가짓수 -/
def nK (M : Nat) : Nat := nA * (nU * ((nH + 1) * (54 * (2 * M))))

def q00 : Md := ⟨start, 0, 0⟩

section
variable {src : List Char} {t : Nat} {γ : Type} {V : γ → Prop} {E : γ → List Char → Prop}

theorem solve_view {xs : List Int} (h : Solves wrap64 src) (ht : t ≠ 21) (ho : ∀ k, OneStack t (fetch (rows src) k)) (hv : Valid xs) :
    ∃ n T, seval wrap64 (rows src) n ⟨q00, [], inputText xs⟩ = some T ∧ Accept xs T := by
  obtain ⟨n, T, e, ha⟩ := h xs hv
  refine ⟨n, T, ?_, ha⟩
  rw [← eval_sview (w := wrap64) ht ho n (mem0 xs) q00 [] (inputText xs) ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩]
  exact e

theorem nl_app {x y : List Char} (hx : NL x) (hy : NL y) : NL (x ++ y) := by
  rcases hy with e | ⟨z, e⟩
  · subst e; simpa using hx
  · subst e; exact .inr ⟨x ++ z, by simp⟩

theorem mk_card (hc : hangulCount src ≤ 2^20) : Card (MK (rows src) t) nA :=
  (card_mk src t).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))

theorem nl_tA (a) : NL (pA a) := nl_app (.inr ⟨['9', '0', '1'], rfl⟩) (text_nl _)
theorem nl_tB (b) : NL (tB b) := text_nl _

theorem d4_mid2 (b : Nat) : D4 (tB b ++ F1) := by
  refine d4_text domB (by decide) ?_ _ (fun v hv => mB (by omega) (by omega) hv)
  refine d4_text domB (by decide) (d4_line (p := ['1', '0', '0', '0']) (by decide) d4_nil) _ (fun v hv => mB (by omega) (by omega) hv)

theorem inv2 (a b : Nat) : SInv t ⟨q00, [], pA a ++ (tB b ++ F1)⟩ := by
  refine ⟨by show (1:Nat) ≤ 2; omega, .inl rfl, by show VB 0; unfold VB; omega, by simp, ?_⟩
  have h := d4_text domA (by decide) (d4_mid2 b) _ (fun v (hv : v ∈ bl 225 0 a) => mA hv)
  have := d4_line (p := ['9', '0', '1']) (by decide) h
  simpa [pA, hd9, tA] using this

/-! ### 관계로 세기 -/

theorem Card.rel {α γ} {P : α → Prop} {V : γ → Prop} {R : α → γ → Prop} {N} (h : Card V N) (tot : ∀ x, P x → ∃ c, V c ∧ R x c)
    (inj : ∀ x y c, P x → P y → R x c → R y c → x = y) : Card P N := by
  classical
  by_cases hP : ∃ x, P x
  · obtain ⟨x0, hx0⟩ := hP
    obtain ⟨c0, _⟩ := tot x0 hx0
    have : ∃ F : α → γ, ∀ x, P x → V (F x) ∧ R x (F x) := by
      refine ⟨fun x => if h : P x then (tot x h).choose else c0, fun x hx => ?_⟩
      have := (tot x hx).choose_spec
      simpa only [dif_pos hx] using this
    obtain ⟨F, hF⟩ := this
    exact h.comap F (fun x hx => (hF x hx).1) (fun x y hx hy e => inj x y (F x) hx hy (hF x hx).2 (e ▸ (hF y hy).2))
  · exact ⟨fun _ => 0, fun x hx => (hP ⟨x, hx⟩).elim, fun x _ hx => (hP ⟨x, hx⟩).elim⟩

theorem Card.union {α} {P A B : α → Prop} {M N} (h1 : Card (fun x => P x ∧ A x) M) (h2 : Card (fun x => P x ∧ B x) N)
    (h : ∀ x, P x → A x ∨ B x) : Card P (M + N) := by
  classical
  refine (h1.or h2).comap (fun x => if A x then .inl x else .inr x) ?_ ?_
  · intro x hx
    by_cases ha : A x
    · simp only [if_pos ha]; exact ⟨hx, ha⟩
    · simp only [if_neg ha]; exact ⟨hx, (h x hx).resolve_left ha⟩
  · intro x y _ _ e
    by_cases ha : A x <;> by_cases hb : A y <;> simp [ha, hb] at e <;> exact e

/-! ### 앞쪽 유형과 뒤쪽 유형 -/

abbrev CF := List Char × Md × List Int × Nat
def UL (u : List Int) : Prop := u.length ≤ 2 ∧ ∀ x ∈ u, VB x
def VF (src : List Char) (t : Nat) (c : CF) : Prop := c.1 ∈ [[], ['-']] ∧ MK (rows src) t c.2.1 ∧ UL c.2.2.1 ∧ c.2.2.2 < 1801
theorem card_vf (hc : hangulCount src ≤ 2^20) : Card (VF src t) nX :=
  (Card.list [[], ['-']]).prod ((mk_card hc).prod (card_u.prod (Card.nat 1801)))

theorem suf_eq {x y z : List Char} (h : x <:+ z) (h' : y <:+ z) (e : x.length = y.length) : x = y := by
  rw [List.suffix_iff_eq_drop.1 h, List.suffix_iff_eq_drop.1 h', e]

/-- 스택 하나로 입력을 다 읽는 갈래 -/
def OneS (src : List Char) (V : γ → Prop) (E : γ → List Char → Prop) (a b : Nat) : Prop :=
  ∃ n o T' v, seval wrap64 (rows src) n ⟨q00, [], pA a ++ (tB b ++ F1)⟩ = some o ∧ 2 ≤ o.length ∧
    (∃ w, V w ∧ E w T') ∧ o ++ T' ++ nlv v = tA a ++ (tB b ++ F1) ∧
    ∃ n2 o2, seval wrap64 (rows src) n2 ⟨q00, [], pA a ++ (tB b ++ F2)⟩ = some o2 ∧ (2 ≤ o2.length → ∃ r, o2 = '-' :: '1' :: r)

theorem head_o {a b o T' v} (h2 : 2 ≤ o.length) (h : o ++ T' ++ nlv v = tA a ++ (tB b ++ F1)) : ∃ r, o = '-' :: '9' :: r := by
  obtain ⟨r, e⟩ := tA_head a
  rw [e] at h
  rcases o with _ | ⟨x, _ | ⟨y, o⟩⟩
  · simp at h2
  · simp at h2
  · simp at h; exact ⟨o, by rw [h.1, h.2.1]⟩


theorem first2 (ho : ∀ k, OneStack t (fetch (rows src) k)) (hc : hangulCount src ≤ 2^20) {a b : Nat} (h : OneS src V E a b) :
    ∃ (S : List Int) (q0 : Md) (o0 : List Char) (n0 : Nat), KK (rows src) q0.k ∧ S.length ≤ nH ∧
      ∀ Y, run wrap64 (rows src) n0 ⟨q00, [], pA a ++ Y⟩ = some (o0, ⟨q0, S, Y⟩) := by
  obtain ⟨N, T, T', v, e, hT, _, eT, N2, T2, e2, hT2⟩ := h
  have hne : tB b ++ F1 ≠ [] := by simp [F1, fin1]
  rcases cross ho N q00 [] (pA a) T (nl_tA a) (by simp [pA, hd9]) (inv2 (t := t) a b) e with ⟨n, o, c, r1, r2, r3⟩ | r
  · rcases run_app hne (nl_tA a) r1 with ⟨x', _, i1, f⟩ | ⟨_, l⟩
    · rw [r2] at i1
      have hx : x' = [] := by
        have := congrArg List.length i1; simp only [List.length_append] at this
        exact List.length_eq_zero_iff.1 (by omega)
      subst hx
      refine ⟨c.l, c.q, o, n, .inr r3, ?_, fun Y => f Y⟩
      obtain ⟨T'', m, _, e3, _⟩ := seval_split r1 e
      have hG : Card (fun x : Md × Int => MH (rows src) t x.1 x.2) nG := (mk_card (t := t) hc).prod card_vb
      refine height (L := 4059) ho hG n _ o c m T'' (inv2 (t := t) a b) ?_ (.base (by simp)) (by rw [r2]; exact hne) r1 e3
      simp only [pA, hd9, List.length_append, len_tA, len_tB, F1_len]; decide
    · rw [r2] at l; omega
  · exfalso
    have := seval_det (r _) e2; subst this
    obtain ⟨r1, h1⟩ := head_o hT eT
    obtain ⟨r2, h2⟩ := hT2 hT
    rw [h1] at h2; simp at h2

/-- 앞쪽 유형 -/
def RF2 (src : List Char) (a b : Nat) (c : CF) : Prop :=
  ∃ x A n R, x <:+ tB b ∧ x.length = c.2.2.2 ∧ rel wrap64 (rows src) n ⟨c.2.1, c.2.2.1, x ++ F1⟩ = some A ∧ c.1 ++ A = tA a ++ R

abbrev CB2 (γ : Type) := Md × List Int × Nat × Nat × Bool × γ
def VK2 (src : List Char) (t : Nat) (V : γ → Prop) (c : CB2 γ) : Prop := MK (rows src) t c.1 ∧ UL c.2.1 ∧ c.2.2.1 < nH + 1 ∧ c.2.2.2.1 < 54 ∧
  (fun _ => True) c.2.2.2.2.1 ∧ V c.2.2.2.2.2
/-- 뒤쪽 유형 -/
def RB2 (src : List Char) (E : γ → List Char → Prop) (Sf : Nat → List Int) (a b : Nat) (c : CB2 γ) : Prop :=
  ∃ i N B R W, i <:+ F1 ∧ i.length = c.2.2.2.1 ∧ seval wrap64 (rows src) N ⟨c.1, c.2.1 ++ (Sf a).drop c.2.2.1, i⟩ = some B ∧
    E c.2.2.2.2.2 W ∧ B ++ W ++ nlv c.2.2.2.2.1 = R ++ (tB b ++ F1)

theorem rf2_inj {a a' b c} (ha : a < NA) (ha' : a' < NA) (h : RF2 src a b c) (h' : RF2 src a' b c) : a = a' := by
  obtain ⟨x, A, n, R, h1, h2, h3, h4⟩ := h
  obtain ⟨x', A', n', R', h1', h2', h3', h4'⟩ := h'
  have := suf_eq h1 h1' (by rw [h2, h2']); subst this
  have := rel_det h3 h3'; subst this
  rw [h4] at h4'
  exact tA_inj ha ha' (List.append_inj h4' (by rw [len_tA, len_tA])).1

theorem rb2_inj (hE : ∀ w T T', E w T → E w T' → T = T') {Sf a b b' c} (hb : b < NB) (hb' : b' < NB) (h : RB2 src E Sf a b c) (h' : RB2 src E Sf a b' c) : b = b' := by
  obtain ⟨i, N, B, R, W, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨i', N', B', R', W', h1', h2', h3', h4', h5'⟩ := h'
  have := suf_eq h1 h1' (by rw [h2, h2']); subst this
  have := seval_det h3 h3'; subst this
  have := hE _ _ _ h4 h4'; subst this
  rw [h5, ← List.append_assoc, ← List.append_assoc] at h5'
  exact tB_inj hb hb' (List.append_inj' (List.append_cancel_right h5') (by rw [len_tB, len_tB])).2

theorem total2 (ho : ∀ k, OneStack t (fetch (rows src) k)) (Sf : Nat → List Int) {a b : Nat} (h : OneS src V E a b)
    (hS : ∃ (q0 : Md) (o0 : List Char) (n0 : Nat), KK (rows src) q0.k ∧ (Sf a).length ≤ nH ∧
      ∀ Y, run wrap64 (rows src) n0 ⟨q00, [], pA a ++ Y⟩ = some (o0, ⟨q0, Sf a, Y⟩)) :
    (∃ c, VF src t c ∧ RF2 src a b c) ∨ (∃ c, VK2 src t V c ∧ RB2 src E Sf a b c) := by
  obtain ⟨q0, o0, n0, hk, hlen, hrun⟩ := hS
  obtain ⟨N, T, W, v, e, hT, ⟨w, hw1, hw2⟩, eT, N2, T2, e2, hT2⟩ := h
  have hF : F1 ≠ [] := by simp [F1, fin1]
  have good : ∀ n o c x, run wrap64 (rows src) n ⟨q00, [], pA a ++ (tB b ++ F1)⟩ = some (o, c) → c.i = x ++ F1 → o ∈ [[], ['-']] := by
    intro n o c x hr hi
    rw [← List.append_assoc] at hr
    rcases run_app hF (nl_app (nl_tA a) (nl_tB b)) hr with ⟨x', _, _, f⟩ | ⟨_, l⟩
    · have f2 := f F2
      rw [List.append_assoc] at hr f2
      obtain ⟨T1, _, p1, _⟩ := seval_split hr e
      obtain ⟨T3, _, p2, _⟩ := seval_split f2 e2
      obtain ⟨r1, p3⟩ := head_o hT eT
      rw [p3] at p1
      rcases o with _ | ⟨x1, _ | ⟨x2, o⟩⟩
      · simp
      · simp at p1; simp [← p1.1]
      · exfalso
        obtain ⟨r2, p4⟩ := hT2 (by rw [p2]; simp)
        rw [p4] at p2
        simp at p1 p2; rw [← p1.2.1] at p2; simp at p2
    · rw [hi, List.length_append] at l; omega
  have hr0 := hrun (tB b ++ F1)
  obtain ⟨T1, m, p1, p2, _⟩ := seval_split hr0 e
  obtain ⟨q', u', x', o', A, n', j', m', s1, s2, s3, s4, s5, qr, ur, jr, ir, Nr, B, w1, w2, w3, w4, w5, w6, w7⟩ :=
    split2 ho _ (inv2 (t := t) a b) (Sf a) (tB b) F1 hF T hT
      (fun n o c x hr hi => by have := good n o c x hr hi; simp at this; rcases this with e | e <;> simp [e])
      m n0 q0 [] 0 (tB b) o0 T1 (by simpa using hr0) (nl_tB _) (List.suffix_refl _) (by simp) hk (Nat.zero_le _) (by simpa using p2) p1
  have I1 := (inv2 (t := t) a b).run ho s1
  have w8 : (o' ++ A) ++ (B ++ W ++ nlv v) = tA a ++ (tB b ++ F1) := by rw [← eT, w7]; simp
  by_cases hlenA : 2250 ≤ (o' ++ A).length
  · left
    refine ⟨(o', q', u', x'.length), ⟨good _ _ _ _ s1 rfl, ⟨s4, I1.s, I1.p⟩, ⟨s3, fun x hx => I1.l x (by simp [hx])⟩, ?_⟩, x', A, n', ?_⟩
    · have := s2.length_le; rw [len_tB] at this; simp only; omega
    · refine ⟨(o' ++ A).drop 2250, s2, rfl, s5, ?_⟩
      have t1 := congrArg (List.take 2250) w8
      have t2 : ((o' ++ A) ++ (B ++ W ++ nlv v)).take 2250 = (o' ++ A).take 2250 := List.take_append_of_le_length hlenA
      have t3 : (tA a ++ (tB b ++ F1)).take 2250 = tA a := by
        rw [List.take_append_of_le_length (by rw [len_tA]; exact Nat.le_refl _), List.take_of_length_le (by rw [len_tA]; exact Nat.le_refl _)]
      rw [t2, t3] at t1
      show o' ++ A = _
      rw [← t1, List.take_append_drop]
  · right
    refine ⟨(qr, ur, jr, ir.length, v, w), ⟨⟨w1, w5.s, w5.p⟩, ⟨w2, fun x hx => w5.l x (by simp [hx])⟩, by simp only; omega,
      by have := w4.length_le; rw [F1_len] at this; simp only; omega, trivial, hw1⟩, ir, Nr, B, (tA a).drop (o' ++ A).length, W, w4, rfl, w6, hw2, ?_⟩
    have := congrArg (List.drop (o' ++ A).length) w8
    rw [List.drop_left, List.drop_append_of_le_length (by rw [len_tA]; omega)] at this
    exact this

/-- **스택 하나로 입력을 다 읽는 실행의 가짓수.** 꼬리가 M 가지뿐이면 6^444 가지 입력을 감당하지 못한다. -/
theorem one_card (ho : ∀ k, OneStack t (fetch (rows src) k)) (hc : hangulCount src ≤ 2^20) {M : Nat} (hV : Card V M)
    (hE : ∀ w T T', E w T → E w T' → T = T') :
    Card (fun x => x < 6^444 ∧ OneS src V E (x % NA) (x / NA)) (nX * NB + NA * nK M) := by
  classical
  -- a 마다 스택의 내용을 고른다
  have hSf : ∃ Sf : Nat → List Int, ∀ a, (∃ b, OneS src V E a b) → ∃ (q0 : Md) (o0 : List Char) (n0 : Nat), KK (rows src) q0.k ∧ (Sf a).length ≤ nH ∧
      ∀ Y, run wrap64 (rows src) n0 ⟨q00, [], pA a ++ Y⟩ = some (o0, ⟨q0, Sf a, Y⟩) := by
    have key : ∀ a, (∃ b, OneS src V E a b) → ∃ S : List Int, ∃ (q0 : Md) (o0 : List Char) (n0 : Nat), KK (rows src) q0.k ∧ S.length ≤ nH ∧
        ∀ Y, run wrap64 (rows src) n0 ⟨q00, [], pA a ++ Y⟩ = some (o0, ⟨q0, S, Y⟩) := fun a ⟨b, hb⟩ => first2 ho hc hb
    refine ⟨fun a => if h : ∃ b, OneS src V E a b then (key a h).choose else [], fun a h => ?_⟩
    have := (key a h).choose_spec
    simpa only [dif_pos h] using this
  obtain ⟨Sf, hSf⟩ := hSf
  have dm : ∀ x, x < 6^444 → x % NA < NA ∧ x / NA < NB := by
    intro x hx
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), Nat.div_lt_of_lt_mul ?_⟩
    rw [← Nat.pow_add]; exact hx
  have back : ∀ x y : Nat, x % NA = y % NA → x / NA = y / NA → x = y := by
    intro x y h1 h2
    have a1 := Nat.div_add_mod x NA; have a2 := Nat.div_add_mod y NA
    rw [h1, h2] at a1; exact a1.symm.trans a2
  have c3 : Card (fun x => x < 6^444 ∧ ∃ c, VF src t c ∧ RF2 src (x % NA) (x / NA) c) (nX * NB) :=
    ((card_vf (t := t) hc).prod (Card.nat NB)).rel (R := fun x c => RF2 src (x % NA) (x / NA) c.1 ∧ x / NA = c.2)
      (fun x hx => by obtain ⟨c, h1, h2⟩ := hx.2; exact ⟨(c, x / NA), ⟨h1, (dm x hx.1).2⟩, h2, rfl⟩)
      (by
        rintro x y c hx hy ⟨h1, h2⟩ ⟨h1', h2'⟩
        have e := h2.trans h2'.symm
        rw [← e] at h1'
        exact back x y (rf2_inj (dm x hx.1).1 (dm y hy.1).1 h1 h1') e)
  have c4 : Card (fun x => x < 6^444 ∧ ∃ c, VK2 src t V c ∧ RB2 src E Sf (x % NA) (x / NA) c) (NA * nK M) :=
    ((Card.nat NA).prod (show Card (VK2 src t V) (nK M) from
        (mk_card hc).prod (card_u.prod ((Card.nat (nH+1)).prod ((Card.nat 54).prod (card_bool.prod hV)))))).rel
      (R := fun x c => RB2 src E Sf (x % NA) (x / NA) c.2 ∧ x % NA = c.1)
      (fun x hx => by obtain ⟨c, h1, h2⟩ := hx.2; exact ⟨(x % NA, c), ⟨(dm x hx.1).1, h1⟩, h2, rfl⟩)
      (by
        rintro x y c hx hy ⟨h1, h2⟩ ⟨h1', h2'⟩
        have e := h2.trans h2'.symm
        rw [← e] at h1'
        exact back x y e (rb2_inj hE (dm x hx.1).2 (dm y hy.1).2 h1 h1'))
  refine Card.union (A := fun x => ∃ c, VF src t c ∧ RF2 src (x % NA) (x / NA) c) (B := fun x => ∃ c, VK2 src t V c ∧ RB2 src E Sf (x % NA) (x / NA) c)
    (c3.sub fun x hx => ⟨hx.1.1, hx.2⟩) (c4.sub fun x hx => ⟨hx.1.1, hx.2⟩) (fun x hx => total2 ho Sf hx.2 (hSf _ ⟨_, hx.2⟩))

set_option exponentiation.threshold 2000 in
theorem numbers : nX * 6^219 + 6^225 * nK 1 < 6^444 := by decide +kernel

/-- **정리 S.** 64비트에서, 한글이 2^20 자 이하이고 기본 스택과 스택 t 하나만 고르며(t 는 큐가 아니고, 기본 스택이 아니면 t 로 옮기는 `ㅆ` 이 없다)
  큐를 쓰지 않는 코드는 풀이가 아니다. -/
theorem theorem_S (ht : t ≠ 21) (ho : ∀ k, OneStack t (fetch (rows src) k)) (hc : hangulCount src ≤ 2^20) : ¬ Solves wrap64 src := by
  intro h
  have c := one_card (V := fun _ : Unit => True) (E := fun _ T => T = []) ho hc (M := 1)
    ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun _ _ _ _ _ => rfl⟩ (fun _ _ _ e e' => e.trans e'.symm)
  have all : ∀ x, x < 6^444 → x < 6^444 ∧ OneS src (fun _ : Unit => True) (fun _ T => T = []) (x % NA) (x / NA) := by
    intro x hx
    obtain ⟨n, T, e, ha⟩ := solve_view h ht ho (valid_ba x 1000 (.inl rfl))
    obtain ⟨n2, T2, e2, ha2⟩ := solve_view h ht ho (valid_ba x (-1000) (.inr rfl))
    obtain ⟨v, hv⟩ := acc ha
    obtain ⟨v2, hv2⟩ := acc ha2
    obtain ⟨r2, hr2⟩ := srt2 x
    obtain ⟨r1, hr1⟩ := ba_head x
    rw [srt1] at hv
    rw [hr2] at hv2
    have hv3 : ∃ y r, T ++ nlv v = '-' :: '9' :: y :: r := by
      rw [hv, hr1]; cases r1 <;> exact ⟨_, _, rfl⟩
    obtain ⟨y, r, hv3⟩ := hv3
    obtain ⟨⟨t1, ht1⟩, t2, ht2⟩ := two_heads hv3 hv2
    have split : ∀ f, (hd9 ++ text (ba x)) ++ f = pA (x % NA) ++ (tB (x / NA) ++ (yy ++ f)) := by
      intro f; rw [ba_split hx, text_ab]; simp [pA]
    rw [inp1, split] at e
    rw [inp2, split] at e2
    exact ⟨hx, n, T, [], v, e, by rw [ht1]; simp, ⟨(), trivial, rfl⟩, by rw [List.append_nil, hv, ba_split hx, text_ab]; simp [F1],
      n2, T2, e2, fun _ => ⟨t2, ht2⟩⟩
  have := (c.sub (P := fun x => x < 6^444) all).len (List.range (6^444)) List.nodup_range (fun a ha => List.mem_range.1 ha)
  rw [List.length_range] at this
  exact absurd numbers (Nat.not_lt.2 this)

end
end Aheui
#print axioms Aheui.theorem_S
