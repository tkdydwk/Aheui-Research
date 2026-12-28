import StackC
/-! # 정리 S (4): 입력과 불변식 -/
namespace Aheui
variable {w : Int → Int} {g : List (List Char)}

/-! ### 읽기 -/

def NL (x : List Char) : Prop := x = [] ∨ ∃ y, x = y ++ ['\n']

theorem NL.suf {x x' : List Char} (h : NL x) (s : x' <:+ x) : NL x' := by
  rcases h with h | ⟨y, h⟩
  · subst h; exact .inl (List.suffix_nil.1 s)
  · subst h
    rcases List.suffix_concat_iff.1 s with h | ⟨t, h, _⟩
    · exact .inl h
    · exact .inr ⟨t, h⟩

theorem td : ∀ y : List Char, ∃ a b, b <:+ y ∧ a.length + b.length = y.length ∧ ∀ Z, takeDigits (y ++ '\n' :: Z) = (a, b ++ '\n' :: Z) := by
  intro y
  induction y with
  | nil => exact ⟨[], [], List.suffix_refl _, rfl, fun Z => by simp [takeDigits]⟩
  | cons c y ih =>
    obtain ⟨a, b, h1, h3, h2⟩ := ih
    by_cases hc : c.isDigit = true
    · exact ⟨c :: a, b, h1.trans (List.suffix_cons _ _), by simp; omega, fun Z => by simp [takeDigits, hc, h2]⟩
    · exact ⟨[], c :: y, List.suffix_refl _, by simp, fun Z => by simp [takeDigits, hc]⟩

theorem td_suf : ∀ y : List Char, (takeDigits y).2 <:+ y ∧ (∀ c ∈ (takeDigits y).1, c.isDigit = true) ∧
    (takeDigits y).1.length + (takeDigits y).2.length = y.length := by
  intro y
  induction y with
  | nil => simp [takeDigits]
  | cons c y ih =>
    by_cases hc : c.isDigit = true
    · simp only [takeDigits, hc, if_true]
      refine ⟨ih.1.trans (List.suffix_cons _ _), ?_, by simp; omega⟩
      intro d hd; rcases List.mem_cons.1 hd with e | e
      · exact e ▸ hc
      · exact ih.2.1 d e
    · simp [takeDigits, hc]

theorem skip_suf (y : List Char) : skipWs y <:+ y := by
  cases y with
  | nil => simp [skipWs]
  | cons c y =>
    by_cases h : c = ' ' ∨ c = '\t' ∨ c = '\n'
    · simp only [skipWs, if_pos h]; exact List.suffix_cons _ _
    · simp only [skipWs, if_neg h]; exact List.suffix_refl _

theorem digits_lt : ∀ (ds : List Char) (a : Nat), (∀ c ∈ ds, c.isDigit = true) →
    ds.foldl (fun a c => 10 * a + (c.toNat - 48)) a < (a + 1) * 10 ^ ds.length := by
  intro ds
  induction ds with
  | nil => intro a _; simp
  | cons c ds ih =>
    intro a h
    have h1 := ih (10 * a + (c.toNat - 48)) (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have h2 := h c List.mem_cons_self
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h2
    have h3 : c.toNat ≤ 57 := h2.2
    simp only [List.foldl_cons, List.length_cons]
    refine Nat.lt_of_lt_of_le h1 ?_
    rw [Nat.pow_succ, Nat.mul_comm (10 ^ ds.length) 10, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- 이어진 숫자가 네 개를 넘지 않는다. -/
def D4 (i : List Char) : Prop := ∀ j, j <:+ i → (takeDigits j).1.length ≤ 4

theorem parse_spec {i v i'} (h : parseNum i = some (v, i')) :
    i' <:+ i ∧ i'.length < i.length ∧ (D4 i → VB v) := by
  have core : ∀ r neg, r <:+ i → (if (takeDigits r).1 = [] then none
      else some (if neg = true then - (digitsVal (takeDigits r).1 : Int) else (digitsVal (takeDigits r).1 : Int), skipWs (takeDigits r).2)) = some (v, i') →
      i' <:+ i ∧ i'.length < i.length ∧ (D4 i → VB v) := by
    intro r neg hr e
    obtain ⟨h1, h2, h3⟩ := td_suf r
    split at e
    · cases e
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have s1 := skip_suf (takeDigits r).2
      have l1 := s1.length_le
      have l2 := hr.length_le
      have l3 : 0 < (takeDigits r).1.length := List.length_pos_iff.2 hne
      refine ⟨by rw [← e2]; exact (s1.trans h1).trans hr, by rw [← e2]; omega, ?_⟩
      intro h4
      have h5 := h4 r hr
      have h6 := digits_lt (takeDigits r).1 0 h2
      have h7 : 10 ^ (takeDigits r).1.length ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) h5
      have h8 : digitsVal (takeDigits r).1 < 10000 := by unfold digitsVal; omega
      unfold VB; rw [← e1]; split <;> omega
  unfold parseNum at h
  split at h
  · rename_i neg r heq
    split at heq
    · cases heq; exact core _ true (List.suffix_cons _ _) (by simpa using h)
    · cases heq; exact core _ false (List.suffix_refl _) (by simpa using h)

theorem read_spec {r : List Char → Option (Int × List Char)} (hr : r = parseNum ∨ r = rchr) {i v i'} (h : r i = some (v, i')) :
    i' <:+ i ∧ (i ≠ [] → i'.length < i.length) ∧ (D4 i → VB v) := by
  rcases hr with e | e <;> subst e
  · obtain ⟨a, b, c⟩ := parse_spec h; exact ⟨a, fun _ => b, c⟩
  · cases i with
    | nil => simp [rchr] at h; obtain ⟨a, b⟩ := h; subst a; subst b; exact ⟨List.suffix_refl _, by simp, fun _ => by unfold VB; omega⟩
    | cons c i =>
      simp [rchr] at h; obtain ⟨a, b⟩ := h; subst a; subst b
      refine ⟨List.suffix_cons _ _, by simp, fun _ => ?_⟩
      have := c.valid
      have h2 : c.toNat < 1114112 := by
        rcases this with h | h
        · have : c.toNat < 55296 := h
          omega
        · exact h.2
      unfold VB; omega

theorem read_app {r : List Char → Option (Int × List Char)} (hr : r = parseNum ∨ r = rchr) {x Y v i'} (hx : NL x) (h0 : x ≠ [])
    (h : r (x ++ Y) = some (v, i')) :
    ∃ x', x' <:+ x ∧ x'.length < x.length ∧ i' = x' ++ Y ∧ ∀ Y', r (x ++ Y') = some (v, x' ++ Y') := by
  rcases hr with e | e <;> subst e
  · obtain ⟨y, e⟩ := hx.resolve_left h0
    subst e
    -- 부호를 뗀 나머지
    have core : ∀ (y0 : List Char) (neg : Bool), ∃ x' d, x' <:+ y0 ++ ['\n'] ∧ (d ≠ [] → x'.length < y0.length + 1) ∧ ∀ Z,
        (if (takeDigits (y0 ++ '\n' :: Z)).1 = [] then none
          else some (if neg = true then - (digitsVal (takeDigits (y0 ++ '\n' :: Z)).1 : Int) else (digitsVal (takeDigits (y0 ++ '\n' :: Z)).1 : Int),
            skipWs (takeDigits (y0 ++ '\n' :: Z)).2)) =
        (if d = [] then none else some (if neg = true then - (digitsVal d : Int) else (digitsVal d : Int), x' ++ Z)) := by
      intro y0 neg
      obtain ⟨a, b, h1, h3, h2⟩ := td y0
      cases b with
      | nil => exact ⟨[], a, List.nil_suffix, by simp, fun Z => by rw [h2]; simp [skipWs]⟩
      | cons c b =>
        simp only [List.length_cons] at h3
        by_cases hc : c = ' ' ∨ c = '\t' ∨ c = '\n'
        · refine ⟨b ++ ['\n'], a, ?_, by simp; omega, fun Z => by rw [h2]; simp [skipWs, hc]⟩
          obtain ⟨p, hp⟩ := h1; exact ⟨p ++ [c], by rw [← hp]; simp⟩
        · refine ⟨c :: b ++ ['\n'], a, ?_, ?_, fun Z => by rw [h2]; simp [skipWs, hc]⟩
          · obtain ⟨p, hp⟩ := h1; exact ⟨p, by rw [← hp]; simp⟩
          · intro ha; have := List.length_pos_iff.2 ha; simp; omega
    have fin : ∀ (y0 : List Char) (neg : Bool), y0 <:+ y → (∀ Z, parseNum (y ++ '\n' :: Z) =
        (if (takeDigits (y0 ++ '\n' :: Z)).1 = [] then none
          else some (if neg = true then - (digitsVal (takeDigits (y0 ++ '\n' :: Z)).1 : Int) else (digitsVal (takeDigits (y0 ++ '\n' :: Z)).1 : Int),
            skipWs (takeDigits (y0 ++ '\n' :: Z)).2))) →
        ∃ x', x' <:+ y ++ ['\n'] ∧ x'.length < (y ++ ['\n']).length ∧ i' = x' ++ Y ∧
          ∀ Y', parseNum (y ++ ['\n'] ++ Y') = some (v, x' ++ Y') := by
      intro y0 neg hs hp
      obtain ⟨x', d, h1, h2, h3⟩ := core y0 neg
      have e1 := (hp Y).trans (h3 Y)
      rw [show y ++ ['\n'] ++ Y = y ++ '\n' :: Y by simp, e1] at h
      have hl := hs.length_le
      split at h
      · cases h
      · rename_i hd
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have := h2 hd
        refine ⟨x', ?_, by simp; omega, h.2.symm, ?_⟩
        · obtain ⟨p, hp⟩ := hs
          exact h1.trans ⟨p, by rw [← hp]; simp⟩
        · intro Y'
          rw [show y ++ ['\n'] ++ Y' = y ++ '\n' :: Y' by simp, (hp Y').trans (h3 Y'), if_neg hd, h.1]
    by_cases hm : ∃ y', y = '-' :: y'
    · obtain ⟨y', e⟩ := hm
      subst e
      exact fin y' true (List.suffix_cons _ _) (fun Z => by simp [parseNum])
    · refine fin y false (List.suffix_refl _) (fun Z => ?_)
      cases y with
      | nil => simp [parseNum]
      | cons c y =>
        have hc : c ≠ '-' := fun e => hm ⟨y, by rw [e]⟩
        unfold parseNum
        split
        rename_i neg r heq
        split at heq
        · rename_i r' e; simp at e; exact absurd e.1 hc
        · cases heq; simp
  · cases x with
    | nil => exact absurd rfl h0
    | cons c x =>
      simp [rchr] at h; obtain ⟨a, b⟩ := h; subst a; subst b
      exact ⟨x, List.suffix_cons _ _, by simp, rfl, fun Y' => by simp [rchr]⟩


/-! ### 상태의 불변식 -/

theorem vb_wrap (v : Int) : VB (wrap64 v) := by
  have h1 := Int.emod_nonneg (v + 9223372036854775808) (b := 18446744073709551616) (by decide)
  have h2 := Int.emod_lt_of_pos (v + 9223372036854775808) (b := 18446744073709551616) (by decide)
  unfold wrap64
  generalize (v + 9223372036854775808) % 18446744073709551616 = m at h1 h2 ⊢
  constructor <;> omega

theorem strokes_le (t : Nat) : strokes.getD t 0 ≤ 9 := by
  have h : ∀ x ∈ strokes, x ≤ 9 := by decide
  rw [List.getD_eq_getElem?_getD]
  cases e : strokes[t]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? e)

theorem opLT_push {l t n : Nat} (h : opLT l t = .push n) : n ≤ 9 := by
  unfold opLT at h
  split at h <;> try (simp only [reduceCtorEq] at h)
  · split at h
    · simp at h
    · split at h <;> simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Op.push.injEq] at h; rw [← h]; exact strokes_le t

theorem opOf_push {ch : Char} {n : Nat} (h : opOf ch = .push n) : n ≤ 9 := by
  have e : ∀ (b : Bool) (l t : Nat), (if b = true then opLT l t else .nop) = Op.push n → n ≤ 9 := by
    intro b l t h
    cases b
    · simp at h
    · exact opLT_push (by simpa using h)
  exact e _ _ _ h

theorem push_le {g : List (List Char)} {k n} (h : fetch g k = .push n) : n ≤ 9 := by
  unfold fetch at h
  split at h
  · simp at h
  · rename_i ch _
    exact opOf_push h

theorem turnV_s (v : Nat) (d : Dir) (s : Nat) (hs : s ≤ 2) : (turnV v d s).2 ≤ 2 := by
  unfold turnV; split <;> simp <;> exact hs

theorem next_s {g : List (List Char)} {k f} (h : k.s ≤ 2) : (next g k f).s ≤ 2 := by
  have ht : ∀ ch d s, s ≤ 2 → (turn ch d s).2 ≤ 2 := by
    intro ch d s hs
    have e : ∀ (b : Bool) (v : Nat), (if b = true then turnV v d s else (d, s)).2 ≤ 2 := by
      intro b v; cases b
      · exact hs
      · exact turnV_s v d s hs
    exact e _ _
  unfold next
  split
  rename_i d s heq
  simp only
  split at heq
  · cases heq; exact h
  · rename_i ch _
    have := ht ch k.d k.s h
    rw [heq] at this; exact this

structure SInv (t : Nat) (c : Cfg) : Prop where
  ks : c.q.k.s ≤ 2
  s : c.q.s = 0 ∨ c.q.s = t
  p : VB c.q.p
  l : ∀ x ∈ c.l, VB x
  i : D4 c.i

theorem bin_vb {o f} (h : binFun wrap64 o = some f) {b a v} (e : f b a = some v) : VB v := by
  cases o <;> simp only [binFun, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> simp only at e
  all_goals first
    | (cases e; exact vb_wrap _)
    | (split at e <;> cases e; exact vb_wrap _)
    | (cases e; split <;> (unfold VB; omega))

theorem SInv.step {t c o c'} (ho : ∀ k, OneStack t (fetch g k)) (I : SInv t c) (h : sstep wrap64 g c = .ok o c') : SInv t c' := by
  obtain ⟨q, l, i⟩ := c
  obtain ⟨h1, h2, h3, h4, h5⟩ := I
  simp only at h1 h2 h3 h4 h5
  have upv : ∀ v, VB v → VB (upP q.s v q.p) := by intro v hv; unfold upP; split; exact hv; exact h3
  have tl : ∀ {a : Int} {l' : List Int}, l = a :: l' → VB a ∧ ∀ x ∈ l', VB x := by
    intro a l' e; subst e; exact ⟨h4 a (by simp), fun x hx => h4 x (by simp [hx])⟩
  have z : ∀ {p u}, act wrap64 (fetch g q.k) q.s q.p = .free p u → VB p → (∀ x ∈ u, VB x) → SInv t c' := by
    intro p u e hp hu
    simp only [sstep, e] at h; cases h
    exact ⟨next_s h1, h2, hp, fun x hx => (List.mem_append.1 hx).elim (hu x) (h4 x), h5⟩
  have on : ∀ {f}, act wrap64 (fetch g q.k) q.s q.p = .one f → (∀ a, VB a → VB (f a).2.2.1 ∧ ∀ x ∈ (f a).2.2.2, VB x) → SInv t c' := by
    intro f e hf
    simp only [sstep, e] at h
    cases l with
    | nil => cases h; exact ⟨next_s h1, h2, h3, by simp, h5⟩
    | cons a l =>
      cases h
      obtain ⟨ha, hl⟩ := tl rfl
      exact ⟨next_s h1, h2, (hf a ha).1, fun x hx => (List.mem_append.1 hx).elim ((hf a ha).2 x) (hl x), h5⟩
  have tw : ∀ {f}, act wrap64 (fetch g q.k) q.s q.p = .two f → (∀ a b u, VB a → VB b → f a b = some u → ∀ x ∈ u, VB x) → SInv t c' := by
    intro f e hf
    simp only [sstep, e] at h
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · cases h; exact ⟨next_s h1, h2, h3, by simp, h5⟩
    · cases h; exact ⟨next_s h1, h2, h3, h4, h5⟩
    · simp only at h
      cases e2 : f a b with
      | none => rw [e2] at h; cases h
      | some u =>
        rw [e2] at h; cases h
        exact ⟨next_s h1, h2, h3, fun x hx => (List.mem_append.1 hx).elim (hf a b u (h4 a (by simp)) (h4 b (by simp)) e2 x) (fun hx => h4 x (by simp [hx])), h5⟩
  have rd : ∀ {r}, act wrap64 (fetch g q.k) q.s q.p = .rd r → (r = parseNum ∨ r = rchr) → SInv t c' := by
    intro r e hr
    simp only [sstep, e] at h
    cases e2 : r i with
    | none => rw [e2] at h; cases h
    | some x =>
      obtain ⟨v, i'⟩ := x
      rw [e2] at h; cases h
      obtain ⟨a, _, b⟩ := read_spec hr e2
      refine ⟨next_s h1, h2, upv v (b h5), fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ b h5) (h4 x), fun j hj => h5 j (hj.trans a)⟩
  have bi : ∀ f, binFun wrap64 (fetch g q.k) = some f → SInv t c' := by
    intro f hf
    refine tw (bin_act hf _ _) ?_
    intro a b u _ _ hu x hx
    cases e : f b a with
    | none => rw [e] at hu; cases hu
    | some v => rw [e] at hu; cases hu; simp at hx; subst hx; exact bin_vb hf e
  cases e : fetch g q.k with
  | nop => exact z (by rw [e]; rfl) h3 (by simp)
  | halt => simp only [sstep, e, act] at h; cases h
  | add => exact bi _ (by rw [e]; rfl)
  | mul => exact bi _ (by rw [e]; rfl)
  | sub => exact bi _ (by rw [e]; rfl)
  | div => exact bi _ (by rw [e]; rfl)
  | mod => exact bi _ (by rw [e]; rfl)
  | cmp => exact bi _ (by rw [e]; rfl)
  | br => exact on (by rw [e]; rfl) (fun a ha => ⟨h3, by simp⟩)
  | pop => exact on (by rw [e]; rfl) (fun a ha => ⟨h3, by simp⟩)
  | printNum => exact on (by rw [e]; rfl) (fun a ha => ⟨h3, by simp⟩)
  | printChr => exact on (by rw [e]; rfl) (fun a ha => ⟨h3, by simp⟩)
  | push n =>
    have hn := push_le e
    have hv : VB (n : Int) := by unfold VB; omega
    exact z (by rw [e]; rfl) (upv _ hv) (by simpa using hv)
  | readNum => exact rd (by rw [e]; rfl) (.inl rfl)
  | readChr => exact rd (by rw [e]; rfl) (.inr rfl)
  | dup =>
    refine on (by rw [e]; rfl) (fun a ha => ⟨h3, ?_⟩)
    intro x hx; simp at hx; rcases hx with x1 | x1
    · subst x1; split; exact h3; exact ha
    · exact x1 ▸ ha
  | swap =>
    refine tw (by rw [e]; rfl) (fun a b u ha hb hu => ?_)
    cases hu; intro x hx; simp at hx; rcases hx with x1 | x1
    · exact x1 ▸ hb
    · exact x1 ▸ ha
  | sel j =>
    by_cases hj : q.s = j
    · exact z (p := q.p) (u := []) (by rw [e]; simp [act, hj]) h3 (by simp)
    · have e2 : act wrap64 (fetch g q.k) q.s q.p = .reset j := by rw [e]; simp [act, hj]
      simp only [sstep, e2] at h; cases h
      exact ⟨next_s h1, .inr ((ho q.k).1 j e), h3, by simp, h5⟩
  | mov j =>
    refine on (by rw [e]; rfl) (fun a ha => ⟨?_, ?_⟩)
    · simp only [upP]; split; exact ha; exact h3
    · intro x hx
      by_cases hj : j = q.s
      · simp [hj] at hx; exact hx ▸ ha
      · simp [hj] at hx

theorem SInv.run {t} (ho : ∀ k, OneStack t (fetch g k)) : ∀ {n c o c'}, SInv t c → run wrap64 g n c = some (o, c') → SInv t c' := by
  intro n
  induction n with
  | zero => intro c o c' I h; simp [Aheui.run] at h; exact h.2 ▸ I
  | succ n ih =>
    intro c o c' I h
    simp only [Aheui.run] at h
    cases e : sstep wrap64 g c with
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h
    | ok o1 c1 =>
      rw [e] at h; simp only at h
      cases e2 : Aheui.run wrap64 g n c1 with
      | none => rw [e2] at h; cases h
      | some x => rw [e2] at h; simp at h; exact ih (I.step ho e) (by rw [e2, ← h.2])

end Aheui
