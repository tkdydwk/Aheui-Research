import View
/-! # 한 번 보면 죽는 값: 산술이 `따` 뿐이거나 `나`·`라`·`자` 뿐인 코드

입력 `2⏎2⏎6⏎` 과 `2⏎2⏎0⏎` 두 개만 쓴다. 정답은 `2⏎6⏎` 과 `0⏎2⏎` 이다. 마지막 수의 글자(54 와 48)를 *표적* 이라 하자.
* 표적이 드러나기 전에는 두 입력이 똑같이 움직이므로 아무것도 출력할 수 없다.
* 큐의 맨 앞에 드러난 표적은 다시 뒤로 가지 못한다. 출력하면 첫 글자가 `2` 가 아니고, 연산에 쓰면 없어진다.
* 스택에서는 읽자마자 드러난다. 표적이 남아 있는 동안 그 위에서 50(`2`)을 만들 수 없다.
* 없어진 54 는 다시 만들 수 없다. -/
namespace Aheui

/-- 표적: 부호가 바뀔 수 있다. -/
def Tg (v : Int) : Prop := v = 54 ∨ v = -54
/-- 다른 입력에서 같은 자리에 있는 값 -/
def alt (v : Int) : Int := if v = 54 then 48 else -48

/-- 연산마다 확인할 것. `E`: 표적보다 앞에 있던 값, `D`: 표적이 없어진 뒤의 값, `Z`: 스택에서 표적 위에 쌓이는 값 -/
structure Look (w : Int → Int) (A : List Op) (E D Z : Int → Prop) : Prop where
  e50 : E 50
  e10 : E 10
  z10 : Z 10
  zm : Z (-1)
  d54 : ¬ D 54
  z50 : ¬ Z 50
  ed : ∀ v, E v → D v
  zd : ∀ v, Z v → D v
  pn : ∀ n : Nat, .push n ∈ A → E n ∧ Z n
  rn : .readNum ∈ A → E 2 ∧ D 6
  pr : .printNum ∈ A → (∀ v, D v → '6' ∉ showInt v) ∧ ∀ v, Z v → (showInt v).head? ≠ some '2'
  op : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, f b a = some v →
    (E b → E a → E v) ∧ (D b → D a → D v) ∧ (Z b → Z a → Z v) ∧ (Tg b → Tg a → E v ∧ Z v) ∧ (E b → Tg a → D v) ∧
    (Tg b → Z a → Z v ∨ Tg v) ∧ (Tg b → E a → D v ∨ Tg v ∧ (∀ x, D x → E x) ∧ f (alt b) a = some (alt v))

variable {w : Int → Int} {A : List Op} {E D Z : Int → Prop} {g : List (List Char)}

/-- 답 `2⏎6⏎` 이 아니다. -/
def Fails (out : List Char) : Prop := out.head? = some '2' → '6' ∉ out

theorem fails_step {n k s l i out f o s' l' i'} (h : veval w g (n+1) k s l i = some out)
    (e : vexec w (fetch g k) s l i = .ok f o s' l' i')
    (ho : (∃ c r, o = c :: r ∧ c ≠ '2') ∨ o = [] ∧ ∀ y, veval w g n (next g k f) s' l' i' = some y → Fails y) : Fails out := by
  obtain ⟨y, h1, rfl⟩ := veval_ok e h
  rcases ho with ⟨c, r, e, hc⟩ | ⟨e, h2⟩ <;> subst e
  · intro h3; simp at h3; exact absurd h3 hc
  · exact h2 y h1

theorem aux_cons : ∀ f n, ∃ c r, showNatAux f n = c :: r
  | 0, n => ⟨_, _, rfl⟩
  | f+1, n => by
    unfold showNatAux; split
    · exact ⟨_, _, rfl⟩
    · obtain ⟨c, r, e⟩ := aux_cons f (n / 10); rw [e]; exact ⟨c, _, rfl⟩
/-- 수를 찍으면 적어도 한 글자이다. -/
theorem show_cons (v : Int) : ∃ c r, showInt v = c :: r := by
  cases v with
  | ofNat n => exact aux_cons _ _
  | negSucc n => exact ⟨_, _, rfl⟩
theorem tg_show {t : Int} (h : Tg t) : ∃ c r, showInt t = c :: r ∧ c ≠ '2' := by
  rcases h with rfl | rfl
  · exact ⟨'5', ['4'], by decide, by decide⟩
  · exact ⟨'-', ['5', '4'], by decide, by decide⟩

/-- 줄바꿈만 남았으면 방 은 읽을 것이 없어 멈춘다. -/
theorem num_nl {i : List Char} (hi : ∀ c ∈ i, c = '\n') : parseNum i = none := by
  cases i with
  | nil => rfl
  | cons c r => have := hi c (by simp); subst this; rfl

/-- 54 가 없으면 `6` 을 출력할 수 없다. -/
theorem dead (K : Look w A E D Z) (hok : ∀ k, Okx A (fetch g k)) :
    ∀ n k s l i out, (∀ v ∈ l, D v) → (∀ c ∈ i, c = '\n') → veval w g n k s l i = some out → '6' ∉ out := by
  intro n; induction n with
  | zero => intro k s l i out _ _ h; simp [veval] at h
  | succ n ih =>
    intro k s l i out hl hi h
    have go : ∀ {f o s' l' i'}, vexec w (fetch g k) s l i = .ok f o s' l' i' → '6' ∉ o → (∀ v ∈ l', D v) → (∀ c ∈ i', c = '\n') → '6' ∉ out := by
      intro f o s' l' i' e ho h1 h2
      obtain ⟨y, e1, rfl⟩ := veval_ok e h
      simp [ho, ih _ _ _ _ _ h1 h2 e1]
    have n0 : ('6' : Char) ∉ ([] : List Char) := by simp
    rcases hok k with (e | e | e | e | e | e | e | e | ⟨eA, e⟩ | e) | ⟨c, e, eA⟩ | ⟨e, eA⟩ | ⟨e, eA⟩
    · exact go (by rw [e]; rfl) n0 hl hi
    · simp only [veval, e, vexec] at h; cases h; simp
    · cases l with
      | nil => exact go (by rw [e]; rfl) n0 hl hi
      | cons a t =>
        have : a ≠ 54 := fun e => K.d54 (e ▸ hl a (by simp))
        exact go (by rw [e]; rfl) (by simpa using (chr_six this).symm) (fun v hv => hl v (by simp [hv])) hi
    · cases l with
      | nil => exact go (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (by rw [e]; rfl) n0 (fun v hv => hl v (by simp [hv])) hi
    · cases l with
      | nil => exact go (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (by rw [e]; rfl) n0 (fun v hv => hl v (by simp [hv])) hi
    · cases i with
      | nil => exact go (by rw [e]; rfl) n0 (ins_all (K.zd _ K.zm) hl) hi
      | cons c r =>
        have := hi c (by simp); subst this
        exact go (by rw [e]; rfl) n0 (ins_all (K.ed _ K.e10) hl) (fun x hx => hi x (by simp [hx]))
    · cases l with
      | nil => exact go (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (by rw [e]; rfl) n0 (fun v hv => hl v (by simpa using hv)) hi
    · exact go (by rw [e]; rfl) n0 (by intro v hv; split at hv; exact hl v hv; cases hv) hi
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact go (by rw [vexec_bin hf]; rfl) n0 hl hi
      · exact go (by rw [vexec_bin hf]; rfl) n0 hl hi
      · cases hv : f b a with
        | none => simp only [veval, vexec_bin hf, vbin, hv] at h; cases h
        | some v =>
          exact go (by rw [vexec_bin hf]; simp only [vbin, hv]; rfl) n0
            (ins_all ((K.op _ eA f hf b a v hv).2.1 (hl b (by simp)) (hl a (by simp))) (fun x hx => hl x (by simp [hx]))) hi
    · cases l with
      | nil => exact go (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (by rw [e]; rfl) n0 (by intro v hv; split at hv; exact hl v hv; exact hl v (by simp [hv])) hi
    · exact go (by rw [e]; rfl) n0 (ins_all (K.ed _ (K.pn c (e ▸ eA)).1) hl) hi
    · simp only [veval, e, vexec, num_nl hi] at h; cases h
    · cases l with
      | nil => exact go (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (by rw [e]; rfl) ((K.pr (e ▸ eA)).1 a (hl a (by simp))) (fun v hv => hl v (by simp [hv])) hi

theorem tg_two {t : Int} (h : Tg t) : chr t ≠ '2' := chr_two (by rcases h with h | h <;> omega)

/-- 큐의 맨 앞에 드러난 표적 (`ㅃ` 으로 여러 벌일 수 있다) -/
theorem front (K : Look w A E D Z) (hok : ∀ k, Okx A (fetch g k)) {t : Int} (ht : Tg t) :
    ∀ n k m B i out, (∀ v ∈ B, D v) → (∀ b, B.head? = some b → E b) → (B = [] → i = [] → ∀ x, D x → E x) → (∀ c ∈ i, c = '\n') →
      veval w g n k 21 (List.replicate m t ++ B) i = some out → Fails out := by
  intro n; induction n with
  | zero => intro k m B i out _ _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro k m B i out hB hb hn hi h
    cases m with
    | zero => exact fun _ => dead K hok _ _ _ _ _ _ (by simpa using hB) hi h
    | succ m =>
    have hl : List.replicate (m+1) t ++ B = t :: (List.replicate m t ++ B) := rfl
    have back : ∀ v j, (B = [] → E v) → D v → (∀ c ∈ j, c = '\n') → ∀ k y, veval w g n k 21 (List.replicate (m+1) t ++ (B ++ [v])) j = some y → Fails y := by
      intro v j h1 h2 h3 k y h4
      refine ih k (m+1) (B ++ [v]) j y (by simpa [or_imp, forall_and] using ⟨hB, h2⟩) ?_ (by simp) h3 h4
      intro b h5
      rcases B with _ | ⟨b', B⟩
      · simp at h5; exact h5 ▸ h1 rfl
      · exact hb b (by simpa using h5)
    rcases hok k with (e | e | e | e | e | e | e | e | ⟨eA, e⟩ | e) | ⟨c, e, eA⟩ | ⟨e, eA⟩ | ⟨e, eA⟩
    · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ _ _ _ _ hB hb hn hi⟩)
    · simp only [veval, e, vexec] at h; cases h; simp [Fails]
    · exact fails_step h (by rw [e, hl]; rfl) (.inl ⟨_, _, rfl, tg_two ht⟩)
    · exact fails_step h (by rw [e, hl]; rfl) (.inr ⟨rfl, fun y => ih _ m _ _ _ hB hb hn hi⟩)
    · exact fails_step h (by rw [e, hl]; rfl) (.inr ⟨rfl, fun y => ih _ m _ _ _ hB hb hn hi⟩)
    · cases i with
      | nil =>
        refine fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y hy => ?_⟩)
        simp only [ins, if_true, List.append_assoc] at hy
        exact back (-1) [] (fun h => hn h rfl _ (K.zd _ K.zm)) (K.zd _ K.zm) hi _ _ hy
      | cons c r =>
        have := hi c (by simp); subst this
        refine fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y hy => ?_⟩)
        simp only [ins, if_true, List.append_assoc] at hy
        exact back 10 r (fun _ => K.e10) (K.ed _ K.e10) (fun x hx => hi x (by simp [hx])) _ _ hy
    · exact fails_step h (by rw [e, hl]; rfl) (.inr ⟨rfl, fun y => ih _ (m+2) _ _ _ hB hb hn hi⟩)
    · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => by simpa using ih _ _ _ _ _ hB hb hn hi⟩)
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      cases m with
      | succ m =>
        cases hv : f t t with
        | none => simp only [veval, vexec_bin hf, vbin, List.replicate_succ, List.cons_append, hv] at h; cases h
        | some v =>
          have hE := ((K.op _ eA f hf t t v hv).2.2.2.1 ht ht).1
          refine fails_step h (f := true) (o := []) (s' := 21) (l' := List.replicate m t ++ (B ++ [v])) (i' := i)
            (by rw [vexec_bin hf]; simp [vbin, List.replicate_succ, hv, ins]) (.inr ⟨rfl, fun y hy => ?_⟩)
          refine ih _ m (B ++ [v]) i y (by simpa [or_imp, forall_and] using ⟨hB, K.ed _ hE⟩) ?_ (by simp) hi hy
          intro b h5
          rcases B with _ | ⟨b', B⟩
          · simp at h5; exact h5 ▸ hE
          · exact hb b (by simpa using h5)
      | zero =>
        rcases B with _ | ⟨b, B⟩
        · exact fails_step h (by rw [vexec_bin hf]; rfl) (.inr ⟨rfl, fun y => ih _ 1 _ _ _ hB hb hn hi⟩)
        · cases hv : f b t with
          | none => simp only [veval, vexec_bin hf, vbin, List.replicate, List.cons_append, List.nil_append, hv] at h; cases h
          | some v =>
            refine fails_step h (by rw [vexec_bin hf]; simp only [vbin, List.replicate, List.cons_append, List.nil_append, hv]; rfl) (.inr ⟨rfl, fun y hy _ => ?_⟩)
            exact dead K hok _ _ _ _ _ _ (ins_all ((K.op _ eA f hf b t v hv).2.2.2.2.1 (hb b rfl) ht) (fun x hx => hB x (by simp [hx]))) hi hy
    · exact fails_step h (by rw [e, hl]; rfl) (.inr ⟨rfl, fun y => ih _ m _ _ _ hB hb hn hi⟩)
    · refine fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y hy => ?_⟩)
      simp only [ins, if_true, List.append_assoc] at hy
      exact back c i (fun _ => (K.pn c (e ▸ eA)).1) (K.ed _ (K.pn c (e ▸ eA)).1) hi _ _ hy
    · simp only [veval, e, vexec, num_nl hi] at h; cases h
    · obtain ⟨c, r, h1, h2⟩ := tg_show ht
      exact fails_step h (by rw [e, hl]; rfl) (.inl ⟨c, r, h1, h2⟩)

/-- 스택: 표적 `ts` 위에 `Z` 의 값들이 쌓인다. -/
theorem stack (K : Look w A E D Z) (hok : ∀ k, Okx A (fetch g k)) {r : List Int} (hr : ∀ v ∈ r, E v) :
    ∀ n k u ts i out, (∀ v ∈ u, Z v) → (∀ v ∈ ts, Tg v) → (∀ c ∈ i, c = '\n') →
      veval w g n k 0 (u ++ (ts ++ r)) i = some out → Fails out := by
  intro n; induction n with
  | zero => intro k u ts i out _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro k u ts i out hu ht hi h
    rcases ts with _ | ⟨t, ts⟩
    · refine fun _ => dead K hok _ _ _ _ _ _ ?_ hi h
      intro v hv
      rcases List.mem_append.1 hv with x | x
      · exact K.zd _ (hu v x)
      · exact K.ed _ (hr v (by simpa using x))
    have ht1 : Tg t := ht t (by simp)
    have ht2 : ∀ v ∈ ts, Tg v := fun v hv => ht v (by simp [hv])
    rcases hok k with (e | e | e | e | e | e | e | e | ⟨eA, e⟩ | e) | ⟨c, e, eA⟩ | ⟨e, eA⟩ | ⟨e, eA⟩
    · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ _ _ _ _ hu ht hi⟩)
    · simp only [veval, e, vexec] at h; cases h; simp [Fails]
    · rcases u with _ | ⟨a, u⟩
      · exact fails_step h (by rw [e]; rfl) (.inl ⟨_, _, rfl, tg_two ht1⟩)
      · exact fails_step h (by rw [e]; rfl) (.inl ⟨_, _, rfl, chr_two fun e => K.z50 (e ▸ hu a (by simp))⟩)
    · rcases u with _ | ⟨a, u⟩
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ [] ts _ _ hu ht2 hi⟩)
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ u (t::ts) _ _ (fun v hv => hu v (by simp [hv])) ht hi⟩)
    · rcases u with _ | ⟨a, u⟩
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ [] ts _ _ hu ht2 hi⟩)
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ u (t::ts) _ _ (fun v hv => hu v (by simp [hv])) ht hi⟩)
    · cases i with
      | nil => exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ (-1 :: u) (t::ts) _ _ (by simpa using ⟨K.zm, hu⟩) ht hi⟩)
      | cons c q =>
        have := hi c (by simp); subst this
        exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ (10 :: u) (t::ts) _ _ (by simpa using ⟨K.z10, hu⟩) ht (fun x hx => hi x (by simp [hx]))⟩)
    · rcases u with _ | ⟨a, u⟩
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ [] (t::t::ts) _ _ hu (by simpa using ⟨ht1, ht2⟩) hi⟩)
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ (a::a::u) (t::ts) _ _ (by simpa using hu) ht hi⟩)
    · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y hy _ => dead K hok _ _ _ _ _ _ (by simp) hi hy⟩)
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      -- 앞의 두 값을 a, b 로 바꾸는 한 걸음
      have two : ∀ a b l, u ++ (t :: ts ++ r) = a :: b :: l → (∀ v, f b a = some v → ∀ k y, veval w g n k 0 (v :: l) i = some y → Fails y) → Fails out := by
        intro a b l e1 h1
        rw [e1] at h
        cases hv : f b a with
        | none => simp only [veval, vexec_bin hf, vbin, hv] at h; cases h
        | some v => exact fails_step h (by rw [vexec_bin hf]; simp only [vbin, hv]; rfl) (.inr ⟨rfl, fun y hy => h1 v hv _ y hy⟩)
      rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
      · rcases ts with _ | ⟨t2, ts⟩
        · rcases r with _ | ⟨b, r⟩
          · exact fails_step h (by rw [vexec_bin hf]; rfl) (.inr ⟨rfl, fun y => ih _ [] [t] _ _ hu ht hi⟩)
          · refine two t b r rfl fun v hv k y hy _ => dead K hok _ _ _ _ _ _ ?_ hi hy
            have := (K.op _ eA f hf b t v hv).2.2.2.2.1 (hr b (by simp)) ht1
            simpa using ⟨this, fun x hx => K.ed _ (hr x (by simp [hx]))⟩
        · refine two t t2 (ts ++ r) rfl fun v hv k y => ih k [v] ts i y ?_ (fun x hx => ht2 x (by simp [hx])) hi
          simpa using ((K.op _ eA f hf t2 t v hv).2.2.2.1 (ht2 t2 (by simp)) ht1).2
      · refine two a t (ts ++ r) rfl fun v hv k y hy => ?_
        rcases (K.op _ eA f hf t a v hv).2.2.2.2.2.1 ht1 (hu a (by simp)) with x | x
        · exact ih k [v] ts i y (by simpa using x) ht2 hi hy
        · exact ih k [] (v::ts) i y (by simp) (by simpa using ⟨x, ht2⟩) hi hy
      · refine two a b (u ++ (t :: ts ++ r)) rfl fun v hv k y => ih k (v::u) (t::ts) i y ?_ ht hi
        simpa using ⟨(K.op _ eA f hf b a v hv).2.2.1 (hu b (by simp)) (hu a (by simp)), fun x hx => hu x (by simp [hx])⟩
    · rcases u with _ | ⟨a, u⟩
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ [] (t::ts) _ _ hu ht hi⟩)
      · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ (a::u) (t::ts) _ _ hu ht hi⟩)
    · exact fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ih _ ((c : Int) :: u) (t::ts) _ _ (by simpa using ⟨(K.pn c (e ▸ eA)).2, hu⟩) ht hi⟩)
    · simp only [veval, e, vexec, num_nl hi] at h; cases h
    · rcases u with _ | ⟨a, u⟩
      · obtain ⟨c, r', h1, h2⟩ := tg_show ht1
        exact fails_step h (by rw [e]; rfl) (.inl ⟨c, r', h1, h2⟩)
      · obtain ⟨c, r', h1⟩ := show_cons a
        have := (K.pr (e ▸ eA)).2 a (hu a (by simp))
        exact fails_step h (by rw [e]; rfl) (.inl ⟨c, r', h1, fun h2 => this (by rw [h1, h2]; rfl)⟩)

/-! ### 두 입력을 나란히 돌리기 -/

/-- 한쪽이 `2⏎6⏎`, 다른 쪽이 `0⏎2⏎` 일 수는 없다. -/
def Clash (a b : List Char) : Prop := a.head? = some '2' → '6' ∈ a → b.head? ≠ some '0'

theorem Fails.clash {a : List Char} (h : Fails a) (b : List Char) : Clash a b := fun h1 h2 => absurd h2 (h h1)

theorem clash_step {n n' k s s' l l' i i' out out' f o t t' x x' j j'}
    (h : veval w g (n+1) k s l i = some out) (h' : veval w g (n'+1) k s' l' i' = some out')
    (e : vexec w (fetch g k) s l i = .ok f o t x j) (e' : vexec w (fetch g k) s' l' i' = .ok f o t' x' j')
    (ho : o = [] ∨ ∃ c r, o = c :: r)
    (ih : ∀ a b, veval w g n (next g k f) t x j = some a → veval w g n' (next g k f) t' x' j' = some b → Clash a b) :
    Clash out out' := by
  obtain ⟨a, h1, rfl⟩ := veval_ok e h
  obtain ⟨b, h2, rfl⟩ := veval_ok e' h'
  rcases ho with e | ⟨c, r, e⟩ <;> subst e
  · exact ih a b h1 h2
  · intro h3 _ h4; simp at h3 h4; rw [h3] at h4; exact absurd h4 (by decide)

/-- 큐: 표적이 맨 앞에 오기 전. 표적 앞의 `L`, 뒤의 `B` 는 두 실행에서 같다. -/
theorem hidden (K : Look w A E D Z) (hok : ∀ k, Okx A (fetch g k)) :
    ∀ n n' k L t B i out out', Tg t → (∀ v ∈ L, E v) → (∀ v ∈ B, D v) → (∀ b, B.head? = some b → E b) →
      (B = [] → i = [] → ∀ x, D x → E x) → (∀ c ∈ i, c = '\n') →
      veval w g n k 21 (L ++ t :: B) i = some out → veval w g n' k 21 (L ++ alt t :: B) i = some out' → Clash out out' := by
  intro n; induction n with
  | zero => intro n' k L t B i out out' _ _ _ _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro n' k L t B i out out' ht hL hB hb hn hi h h'
    rcases L with _ | ⟨a, L⟩
    · exact (front K hok ht (n+1) k 1 B i out hB hb hn hi h).clash _
    cases n' with
    | zero => simp [veval] at h'
    | succ n' =>
    have hL2 : ∀ v ∈ L, E v := fun v hv => hL v (by simp [hv])
    have ha : E a := hL a (by simp)
    have back : ∀ v j L, (∀ v ∈ L, E v) → (B = [] → E v) → D v → (∀ c ∈ j, c = '\n') → ∀ k y y', veval w g n k 21 (L ++ t :: (B ++ [v])) j = some y →
        veval w g n' k 21 (L ++ alt t :: (B ++ [v])) j = some y' → Clash y y' := by
      intro v j L h0 h1 h2 h3 k y y' h4
      refine ih n' k L t (B ++ [v]) j y y' ht h0 (by simpa [or_imp, forall_and] using ⟨hB, h2⟩) ?_ (by simp) h3 h4
      intro b h5
      rcases B with _ | ⟨b', B⟩
      · simp at h5; exact h5 ▸ h1 rfl
      · exact hb b (by simpa using h5)
    rcases hok k with (e | e | e | e | e | e | e | e | ⟨eA, e⟩ | e) | ⟨c, e, eA⟩ | ⟨e, eA⟩ | ⟨e, eA⟩
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ _ ht hL hB hb hn hi)
    · simp only [veval, e, vexec] at h; cases h; simp [Clash]
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inr ⟨_, _, rfl⟩) (fun _ _ => ih _ _ _ _ _ _ _ _ ht hL2 hB hb hn hi)
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ _ ht hL2 hB hb hn hi)
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ _ ht hL2 hB hb hn hi)
    · cases i with
      | nil =>
        refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun y y' hy hy' => ?_)
        simp only [ins, if_true, List.append_assoc] at hy hy'
        exact back (-1) [] (a::L) hL (fun h => hn h rfl _ (K.zd _ K.zm)) (K.zd _ K.zm) hi _ _ _ hy hy'
      | cons c r =>
        have := hi c (by simp); subst this
        refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun y y' hy hy' => ?_)
        simp only [ins, if_true, List.append_assoc] at hy hy'
        exact back 10 r (a::L) hL (fun _ => K.e10) (K.ed _ K.e10) (fun x hx => hi x (by simp [hx])) _ _ _ hy hy'
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl)
        (fun _ _ => ih _ _ (a::a::L) _ _ _ _ _ ht (by simpa using ⟨ha, hL2⟩) hB hb hn hi)
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => by simpa using ih _ _ _ _ _ _ _ _ ht hL hB hb hn hi)
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rcases L with _ | ⟨b, L⟩
      · -- 표적이 두 번째 값이다: 없어지거나, 부호만 바뀌어 맨 뒤로 간다
        cases hv : f t a with
        | none => simp only [veval, vexec_bin hf, List.cons_append, List.nil_append, vbin, hv] at h; cases h
        | some v =>
          rcases (K.op _ eA f hf t a v hv).2.2.2.2.2.2 ht ha with x | ⟨x1, x2, x3⟩
          · refine Fails.clash (fails_step h (by rw [vexec_bin hf]; simp only [List.cons_append, List.nil_append, vbin, hv]; rfl) (.inr ⟨rfl, fun y hy _ => ?_⟩)) _
            exact dead K hok _ _ _ _ _ _ (ins_all x hB) hi hy
          · refine clash_step h h' (by rw [vexec_bin hf]; simp only [List.cons_append, List.nil_append, vbin, hv]; rfl)
              (by rw [vexec_bin hf]; simp only [List.cons_append, List.nil_append, vbin, x3]; rfl) (.inl rfl) (fun y y' hy hy' => ?_)
            exact ih n' _ B v [] i y y' x1 (fun u hu => x2 u (hB u hu)) (by simp) (by simp) (fun _ _ => x2) hi hy hy'
      · cases hv : f b a with
        | none => simp only [veval, vexec_bin hf, List.cons_append, vbin, hv] at h; cases h
        | some v =>
          have hE := (K.op _ eA f hf b a v hv).1 (hL b (by simp)) ha
          refine clash_step h h' (by rw [vexec_bin hf]; simp only [List.cons_append, vbin, hv]; rfl)
            (by rw [vexec_bin hf]; simp only [List.cons_append, vbin, hv]; rfl) (.inl rfl) (fun y y' hy hy' => ?_)
          simp only [ins, if_true, List.append_assoc, List.cons_append] at hy hy'
          exact back v i L (fun x hx => hL x (by simp [hx])) (fun _ => hE) (K.ed _ hE) hi _ _ _ hy hy'
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ _ ht hL2 hB hb hn hi)
    · refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun y y' hy hy' => ?_)
      simp only [ins, if_true, List.append_assoc] at hy hy'
      exact back c i (a::L) hL (fun _ => (K.pn c (e ▸ eA)).1) (K.ed _ (K.pn c (e ▸ eA)).1) hi _ _ _ hy hy'
    · simp only [veval, e, vexec, num_nl hi] at h; cases h
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inr (show_cons a)) (fun _ _ => ih _ _ _ _ _ _ _ _ ht hL2 hB hb hn hi)

/-- 표적 앞에서 아직 읽지 않은 것 -/
def Pre2 (r : List Char) : Prop := r = ['2', '\n', '2', '\n'] ∨ r = ['\n', '2', '\n'] ∨ r = ['2', '\n'] ∨ r = ['\n'] ∨ r = []

/-- 표적을 읽기 전 -/
theorem before (K : Look w A E D Z) (hok : ∀ k, Okx A (fetch g k)) :
    ∀ n n' k s l r out out', (s = 0 ∨ s = 21) → (∀ v ∈ l, E v) → Pre2 r →
      veval w g n k s l (r ++ ['6', '\n']) = some out → veval w g n' k s l (r ++ ['0', '\n']) = some out' → Clash out out' := by
  intro n; induction n with
  | zero => intro n' k s l r out out' _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro n' k s l r out out' hs hl hr h h'
    cases n' with
    | zero => simp [veval] at h'
    | succ n' =>
    rcases hok k with (e | e | e | e | e | e | e | e | ⟨eA, e⟩ | e) | ⟨c, e, eA⟩ | ⟨e, eA⟩ | ⟨e, eA⟩
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
    · simp only [veval, e, vexec] at h; cases h; simp [Clash]
    · cases l with
      | nil => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      | cons a t => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inr ⟨_, _, rfl⟩) (fun _ _ => ih _ _ _ _ _ _ _ hs (fun v hv => hl v (by simp [hv])) hr)
    · cases l with
      | nil => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      | cons a t => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs (fun v hv => hl v (by simp [hv])) hr)
    · cases l with
      | nil => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      | cons a t => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs (fun v hv => hl v (by simp [hv])) hr)
    · cases r with
      | cons c r =>
        obtain ⟨h1, h2⟩ : E (c.toNat : Int) ∧ Pre2 r := by
          rcases hr with e2 | e2 | e2 | e2 | e2 <;> cases e2
          · exact ⟨K.e50, .inr (.inl rfl)⟩
          · exact ⟨K.e10, .inr (.inr (.inl rfl))⟩
          · exact ⟨K.e50, .inr (.inr (.inr (.inl rfl)))⟩
          · exact ⟨K.e10, .inr (.inr (.inr (.inr rfl)))⟩
        exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl)
          (fun _ _ => ih _ _ _ _ _ _ _ hs (ins_all h1 hl) h2)
      | nil =>
        rcases hs with hs | hs <;> subst hs
        · refine Fails.clash (fails_step h (by rw [e]; rfl) (.inr ⟨rfl, fun y => ?_⟩)) _
          exact stack K hok hl n _ [] [54] ['\n'] y (by simp) (by simp [Tg]) (by simp)
        · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl)
            (fun _ _ => hidden K hok _ _ _ l 54 [] ['\n'] _ _ (.inl rfl) hl (by simp) (by simp) (by simp) (by simp))
    · cases l with
      | nil => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      | cons a t => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs (by simpa using hl) hr)
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl)
        (fun _ _ => ih _ _ _ _ _ _ _ (.inr rfl) (by intro v hv; split at hv; exact hl v hv; cases hv) hr)
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact clash_step h h' (by rw [vexec_bin hf]; rfl) (by rw [vexec_bin hf]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      · exact clash_step h h' (by rw [vexec_bin hf]; rfl) (by rw [vexec_bin hf]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      · cases hv : f b a with
        | none => simp only [veval, vexec_bin hf, vbin, hv] at h; cases h
        | some v =>
          exact clash_step h h' (by rw [vexec_bin hf]; simp only [vbin, hv]; rfl) (by rw [vexec_bin hf]; simp only [vbin, hv]) (.inl rfl)
            (fun _ _ => ih _ _ _ _ _ _ _ hs (ins_all ((K.op _ eA f hf b a v hv).1 (hl b (by simp)) (hl a (by simp))) (fun x hx => hl x (by simp [hx]))) hr)
    · cases l with
      | nil => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      | cons a t => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs (by intro v hv; split at hv; exact hl v hv; exact hl v (by simp [hv])) hr)
    · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs (ins_all (K.pn c (e ▸ eA)).1 hl) hr)
    · obtain ⟨p2, p6⟩ := K.rn (e ▸ eA)
      rcases hr with e2 | e2 | e2 | e2 | e2 <;> subst e2
      · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ ['2', '\n'] _ _ hs (ins_all p2 hl) (.inr (.inr (.inl rfl))))
      · simp only [veval, e, vexec] at h; cases h
      · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ [] _ _ hs (ins_all p2 hl) (.inr (.inr (.inr (.inr rfl)))))
      · simp only [veval, e, vexec] at h; cases h
      · -- 표적을 수로 읽으면 54 는 다시 나오지 않는다
        refine Fails.clash (fails_step h (f := true) (o := []) (s' := s) (l' := ins s 6 l) (i' := []) (by rw [e]; rfl) (.inr ⟨rfl, fun y hy _ => ?_⟩)) _
        exact dead K hok _ _ _ _ _ _ (ins_all p6 (fun v hv => K.ed _ (hl v hv))) (by simp) hy
    · cases l with
      | nil => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ _ _ _ hs hl hr)
      | cons a t => exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inr (show_cons a)) (fun _ _ => ih _ _ _ _ _ _ _ hs (fun v hv => hl v (by simp [hv])) hr)

theorem no_look (K : Look w A E D Z) (src : List Char) (hok : ∀ k, Okx A (fetch (rows src) k)) : ¬ Solves w src := by
  intro h
  obtain ⟨n, out, he, ha⟩ := h [2, 6] (by unfold Valid; decide)
  obtain ⟨n', out', he', ha'⟩ := h [2, 0] (by unfold Valid; decide)
  rw [eval_viewx hok n start (mem0 [2, 6]) 0 [] ("2\n2\n".toList ++ ['6', '\n']) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩] at he
  rw [eval_viewx hok n' start (mem0 [2, 0]) 0 [] ("2\n2\n".toList ++ ['0', '\n']) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩] at he'
  exact before K hok n n' start 0 [] "2\n2\n".toList out out' (.inl rfl) (by simp) (.inl rfl) he he'
    (head_of_accept (a := '2') (b := '\n') (t := "6\n".toList) (by decide) ha) (six_of_accept (by decide) ha)
    (head_of_accept (a := '0') (b := '\n') (t := "2\n".toList) (by decide) ha')

/-! ### 연산마다 확인하기 -/

def ab (v : Int) (n : Nat) : Bool := Nat.ble v.natAbs n
def r54 : List Int := (List.range 109).map (fun n : Nat => (n : Int) - 54)

theorem ab_iff {v n} : ab v n = true ↔ -(n : Int) ≤ v ∧ v ≤ n := by simp only [ab, Nat.ble_eq]; omega

/-- 나눗셈: 몫의 크기는 b 를 넘지 않고, |a| ≥ 2 이면 절반을 넘지 않는다. -/
theorem tab3 : (r54.all fun b => r54.all fun a => a == 0 || ab (b.fdiv a) b.natAbs && (ab a 1 || ab (b.fdiv a) 27)) = true := by
  decide +kernel

theorem div_bound {b a : Int} (hb : -54 ≤ b ∧ b ≤ 54) (ha : -54 ≤ a ∧ a ≤ 54) (h0 : a ≠ 0) :
    (-54 ≤ b.fdiv a ∧ b.fdiv a ≤ 54) ∧ ((-53 ≤ b ∧ b ≤ 53) → -53 ≤ b.fdiv a ∧ b.fdiv a ≤ 53) ∧ ((-27 ≤ b ∧ b ≤ 27) → -27 ≤ b.fdiv a ∧ b.fdiv a ≤ 27) ∧
      ((2 ≤ a ∨ a ≤ -2) → -27 ≤ b.fdiv a ∧ b.fdiv a ≤ 27) := by
  have mem : ∀ {v : Int}, -54 ≤ v ∧ v ≤ 54 → v ∈ r54 := fun {v} h => List.mem_map.2 ⟨(v + 54).toNat, by simp; omega, by omega⟩
  have := List.all_eq_true.1 (List.all_eq_true.1 tab3 b (mem hb)) a (mem ha)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, ab_iff] at this
  omega

/-- `나`·`라`·`자`: 결과의 크기가 피연산자보다 크지 않다. 셋을 섞어 써도 된다. -/
theorem look_shrink (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) :
    Look w [.div, .mod, .cmp, .push 0, .push 1, .push 2, .push 3, .push 4, .push 5, .push 6, .push 7, .push 8, .push 9, .readNum] (fun v => -53 ≤ v ∧ v ≤ 53) (fun v => -53 ≤ v ∧ v ≤ 53) (fun v => -27 ≤ v ∧ v ≤ 27) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ h => h, fun v h => by omega, fun n hn => by simp at hn; omega, fun _ => by decide, fun h => by simp at h, ?_⟩
  intro o ho f hf b a v hv
  -- 피연산자의 크기는 언제나 54 이하이다
  by_cases hr : (-54 ≤ b ∧ b ≤ 54) ∧ (-54 ≤ a ∧ a ≤ 54)
  case neg =>
    simp only [Tg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h1 h2 <;> exact absurd (by omega) hr
  obtain ⟨hb, ha⟩ := hr
  -- 표적이 살아남지 않는 연산
  have weak : ((-53 ≤ b ∧ b ≤ 53) ∨ (-53 ≤ a ∧ a ≤ 53) → -53 ≤ v ∧ v ≤ 53) → ((-27 ≤ a ∧ a ≤ 27) ∨ Tg b ∧ Tg a → -27 ≤ v ∧ v ≤ 27) →
      ((-53 ≤ b ∧ b ≤ 53) → (-53 ≤ a ∧ a ≤ 53) → -53 ≤ v ∧ v ≤ 53) ∧ ((-53 ≤ b ∧ b ≤ 53) → (-53 ≤ a ∧ a ≤ 53) → -53 ≤ v ∧ v ≤ 53) ∧
      ((-27 ≤ b ∧ b ≤ 27) → (-27 ≤ a ∧ a ≤ 27) → -27 ≤ v ∧ v ≤ 27) ∧ (Tg b → Tg a → (-53 ≤ v ∧ v ≤ 53) ∧ -27 ≤ v ∧ v ≤ 27) ∧
      ((-53 ≤ b ∧ b ≤ 53) → Tg a → -53 ≤ v ∧ v ≤ 53) ∧ (Tg b → (-27 ≤ a ∧ a ≤ 27) → (-27 ≤ v ∧ v ≤ 27) ∨ Tg v) ∧
      (Tg b → (-53 ≤ a ∧ a ≤ 53) → (-53 ≤ v ∧ v ≤ 53) ∨ Tg v ∧ (∀ x : Int, -53 ≤ x ∧ x ≤ 53 → -53 ≤ x ∧ x ≤ 53) ∧ f (alt b) a = some (alt v)) :=
    fun h1 h2 => ⟨fun x _ => h1 (.inl x), fun x _ => h1 (.inl x), fun _ y => h2 (.inl y), fun x y => by have := h2 (.inr ⟨x, y⟩); omega,
      fun x _ => h1 (.inl x), fun _ y => .inl (h2 (.inl y)), fun _ y => .inl (h1 (.inr y))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> cases hf <;> simp only at hv
  · by_cases h0 : a = 0
    · simp [h0] at hv
    obtain ⟨d1, d2, d3, d4⟩ := div_bound hb ha h0
    rw [if_neg h0, hw _ (by omega) (by omega)] at hv; cases hv
    by_cases h1 : a = 1 ∨ a = -1
    · simp only [Tg]
      refine ⟨fun x _ => d2 x, fun x _ => d2 x, fun x _ => d3 x, fun _ y => by omega, fun x _ => d2 x, fun x _ => ?_, fun x _ => ?_⟩
      · right; rcases x with x | x <;> rcases h1 with h | h <;> subst x <;> subst h <;> decide
      · right
        rcases x with x | x <;> rcases h1 with h | h <;> subst x <;> subst h <;>
          exact ⟨by decide, fun _ h => h, by show some (w _) = _; rw [hw _ (by decide) (by decide)]; decide⟩
    · exact weak (fun _ => by have := d4 (by omega); omega) (fun _ => d4 (by omega))
  · by_cases h0 : a = 0
    · simp [h0] at hv
    have m := fmod_bound b a h0
    rw [if_neg h0, hw _ (by omega) (by omega)] at hv; cases hv
    refine weak (fun h => ?_) (fun h => ?_)
    · by_cases h1 : -53 ≤ a ∧ a ≤ 53 <;> omega
    · rcases h with h | ⟨h1 | h1, h2 | h2⟩
      · omega
      all_goals subst h1; subst h2; decide
  · cases hv
    exact weak (fun _ => by split <;> omega) (fun _ => by split <;> omega)

theorem four_mul {b a : Int} (hb : 2 ∣ b) (ha : 2 ∣ a) : (4 : Int) ∣ b * a := Int.mul_dvd_mul hb ha

/-- `따`: 표적 앞뒤가 짝수여서 곱하면 4의 배수가 된다. -/
theorem look_mul (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (h4 : ∀ v, (4 : Int) ∣ v → 4 ∣ w v) :
    Look w [.mul, .push 0, .push 2, .push 4, .push 6, .push 8, .readNum] (fun v => 4 ∣ v ∨ v = 2 ∨ v = 6 ∨ v = 10 ∨ v = 50)
      (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 ∨ v = 6 ∨ v = -6 ∨ v = 10 ∨ v = -10 ∨ v = 50 ∨ v = -50)
      (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 2 ∨ v = -2 ∨ v = 6 ∨ v = -6 ∨ v = 10 ∨ v = -10) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun v h => by omega, fun v h => by omega, fun n hn => by simp at hn; omega, fun _ => by decide, fun h => by simp at h, ?_⟩
  intro o ho f hf b a v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e | e <;> subst e <;> cases hf
  cases hv
  have ev : 2 ∣ b → 2 ∣ a → (4 : Int) ∣ w (b * a) := fun h1 h2 => h4 _ (four_mul h1 h2)
  have l4 : (4 : Int) ∣ b → (4 : Int) ∣ w (b * a) := fun h => h4 _ (Int.dvd_trans h (Int.dvd_mul_right b a))
  have r4 : (4 : Int) ∣ a → (4 : Int) ∣ w (b * a) := fun h => h4 _ (Int.dvd_trans h (Int.dvd_mul_left b a))
  have one : ∀ x, -1000 ≤ x → x ≤ 1000 → (a = 1 ∨ a = -1) → b = x → w (b * a) = x ∨ w (b * a) = -x := by
    intro x h1 h2 h3 h4; subst h4
    rcases h3 with h | h <;> subst h
    · left; rw [Int.mul_one]; exact hw _ h1 h2
    · right; rw [show b * -1 = -b by omega]; exact hw _ (by omega) (by omega)
  have one' : ∀ x, -1000 ≤ x → x ≤ 1000 → (b = 1 ∨ b = -1) → a = x → w (b * a) = x ∨ w (b * a) = -x := by
    intro x h1 h2 h3 h4; subst h4
    rcases h3 with h | h <;> subst h
    · left; rw [Int.one_mul]; exact hw _ h1 h2
    · right; rw [show -1 * a = -a by omega]; exact hw _ (by omega) (by omega)
  simp only [Tg]
  refine ⟨fun h1 h2 => .inl (ev (by omega) (by omega)), fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 h2 => .inl (ev (by omega) (by omega)), fun h1 h2 => ?_, fun h1 h2 => .inl (.inl (ev (by omega) (by omega)))⟩
  iterate 2  -- D 끼리, Z 끼리 곱하는 두 목표는 증명이 같다
    · by_cases h : 4 ∣ b
      · exact .inl (l4 h)
      by_cases h' : 4 ∣ a
      · exact .inl (r4 h')
      by_cases ha : a = 1 ∨ a = -1
      · have := one b (by omega) (by omega) ha rfl; omega
      by_cases hb : b = 1 ∨ b = -1
      · have := one' a (by omega) (by omega) hb rfl; omega
      · exact .inl (ev (by omega) (by omega))
  · have := ev (by omega) (by omega); exact ⟨.inl this, .inl this⟩
  · by_cases ha : a = 1 ∨ a = -1
    · have := one b (by omega) (by omega) ha rfl; omega
    · exact .inl (.inl (ev (by omega) (by omega)))

/-- `자` 와 망: 비교의 결과는 0 과 1 뿐이라 `6` 을 찍을 수 없다. -/
theorem look_cmp : Look w [.cmp, .printNum] (fun v => v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 10 ∨ v = 50) (fun v => v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 10 ∨ v = 50) (fun v => v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 10) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ h => h, fun v h => by omega, fun n hn => by simp at hn, fun h => by simp at h, fun _ => ⟨?_, ?_⟩, ?_⟩
  · rintro v (rfl | rfl | rfl | rfl | rfl) <;> decide
  · rintro v (rfl | rfl | rfl | rfl) <;> decide
  · intro o ho f hf b a v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with e | e <;> subst e <;> cases hf
    have : v = 0 ∨ v = 1 := by simp only [Option.some.injEq] at hv; subst hv; split <;> simp
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ⟨?_, ?_⟩, fun _ _ => ?_, fun _ _ => .inl ?_, fun _ _ => .inl ?_⟩ <;> omega

/-! ### 정리 -/

/-- **산술이 `따` 하나뿐이면 글자가 몇 개든 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 싸 , 짝수인 상수(0 2 4 6 8), 방 이다. -/
theorem no_mul (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (h4 : ∀ v, (4 : Int) ∣ v → 4 ∣ w v)
    (src : List Char) (hok : ∀ k, Okx [.mul, .push 0, .push 2, .push 4, .push 6, .push 8, .readNum] (fetch (rows src) k)) : ¬ Solves w src :=
  no_look (look_mul hw h4) src hok

/-- **산술이 `나`·`라`·`자` 뿐이면(섞어 써도) 글자가 몇 개든 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 싸, 상수, 방 이다. -/
theorem no_shrink (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v)
    (src : List Char) (hok : ∀ k, Okx [.div, .mod, .cmp, .push 0, .push 1, .push 2, .push 3, .push 4, .push 5, .push 6, .push 7, .push 8, .push 9, .readNum] (fetch (rows src) k)) : ¬ Solves w src :=
  no_look (look_shrink hw) src hok

/-- 산술이 `자` 뿐이면 망 을 써도 풀이가 아니다. 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 싸 이다. -/
theorem no_cmp_num (src : List Char) (hok : ∀ k, Okx [.cmp, .printNum] (fetch (rows src) k)) : ¬ Solves w src :=
  no_look look_cmp src hok

end Aheui
#print axioms Aheui.no_mul
#print axioms Aheui.no_shrink
