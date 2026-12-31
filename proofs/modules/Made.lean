import NoGrow
/-! # 만든 값이 쌓이지 않으면 풀이가 없다
  큐에 있는 값은 읽은 글자이거나 산술이 만든 값이다. 읽은 글자는 읽은 차례대로 있고, 만든 값이 그 사이에 끼어 있다(`Mix`).
  글자는 0 이 아니므로 `ㅊ` 이 본 0 은 만든 값이다. 그래서 자리의 움직임만 보고 만든 값의 수를 위에서 묶을 수 있다.
  만든 값이 몇 개뿐이면, 앞에서 꺼낸 글자는 흔적 없이 사라진 것이다. 그런 상태의 수는 입력의 수보다 적다.
  `no_grow` 는 큐 전체가 짧을 때이고, 여기서는 큐가 길어도 된다. 산술의 종류, `ㅊ` 의 수와 배치에 조건이 없다. -/
namespace Aheui

/-! ### 읽은 글자와 만든 값 -/

abbrev chv (c : Char) : Int := (c.toNat : Int)
/-- 큐 L 은 읽은 글자 r 이 차례대로 있고 그 사이에 만든 값 s 개가 낀 것이다. -/
inductive Mix : List Int → List Char → Nat → Prop where
  | nil : Mix [] [] 0
  | raw {c L r s} : Mix L r s → Mix (chv c :: L) (c :: r) s
  | new {v L r s} : Mix L r s → Mix (v :: L) r (s+1)
theorem Mix.all : ∀ L : List Int, Mix L [] L.length
  | [] => .nil
  | _ :: L => .new (Mix.all L)
theorem Mix.snocR {L r s} (h : Mix L r s) (c) : Mix (L ++ [chv c]) (r ++ [c]) s := by
  induction h with
  | nil => exact .raw .nil
  | raw _ ih => exact .raw ih
  | new _ ih => exact .new ih
theorem Mix.snocN {L r s} (h : Mix L r s) (v) : Mix (L ++ [v]) r (s+1) := by
  induction h with
  | nil => exact .new .nil
  | raw _ ih => exact .raw ih
  | new _ ih => exact .new ih
theorem Mix.pop {v L r s} (h : Mix (v :: L) r s) (hz : ∀ c ∈ r, chv c ≠ 0) :
    ∃ r' s', Mix L r' s' ∧ r' <:+ r ∧ r'.length + s' + 1 = r.length + s ∧ s' ≤ s ∧ (v = 0 → s' + 1 ≤ s) := by
  cases h with
  | @raw c _ r _ h => exact ⟨r, s, h, List.suffix_cons _ _, by simp; omega, Nat.le_refl _, fun e => absurd e (hz c (List.mem_cons_self ..))⟩
  | @new _ _ _ s h => exact ⟨r, s, h, List.suffix_refl _, by omega, by omega, fun _ => by omega⟩

/-- 만든 값의 자리와 값으로 큐를 되살린다. -/
def dec : List (Nat × Int) → List Char → List Int
  | [], r => r.map chv
  | (n, v) :: C, r => (r.take n).map chv ++ v :: dec C (r.drop n)
theorem Mix.code {L r s} (h : Mix L r s) : ∃ C, C.length = s ∧ dec C r = L ∧ ∀ e ∈ C, e.1 ≤ r.length ∧ e.2 ∈ L := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, fun _ h => nomatch h⟩
  | @raw c L r s _ ih =>
    obtain ⟨C, h1, h2, h3⟩ := ih
    cases C with
    | nil => exact ⟨[], h1, by rw [← h2]; rfl, fun _ h => nomatch h⟩
    | cons e C =>
      refine ⟨(e.1+1, e.2) :: C, h1, by rw [← h2]; rfl, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · have := h3 e (List.mem_cons_self ..); exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
      · have := h3 x (List.mem_cons_of_mem _ hx); exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
  | @new v L r s _ ih =>
    obtain ⟨C, h1, h2, h3⟩ := ih
    refine ⟨(0, v) :: C, by simp [h1], by rw [← h2]; rfl, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨Nat.zero_le _, List.mem_cons_self ..⟩
    · have := h3 x hx; exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩

/-! ### 자리만 보는 조건 -/

/-- 명령 하나. 상태는 찍은 글자 수 b 와 맨 앞 값의 여벌 수 j 이다.
  뒤의 두 수는 만든 값이 느는 수와, 2 × (큐에 있는 서로 다른 값) − (읽은 글자) 가 느는 수이다. -/
inductive Wt (o : Op) : Nat → Nat → Bool → Nat → Nat → Int → Int → Prop where
  | st {b j} : o = .nop ∨ o = .sel 21 → Wt o b j true b j 0 0
  | rd {b j} : o = .readChr → Wt o b j true b j 0 1
  | du {b j} : o = .dup → Wt o b j true b (j+1) 0 0
  | po {b j} : o = .pop → Wt o b (j+1) true b j 0 0
  | p0 {b} : o = .pop → Wt o b 0 true b 0 0 (-2)
  | br {b j f} : o = .br → Wt o b (j+1) f b j 0 0
  | b0 {b f} : o = .br → Wt o b 0 f b 0 (if f then 0 else -1) (-2)
  | pr {b j} : o = .printChr → Wt o b (j+1) true (b+1) j 0 0
  | r0 {b} : o = .printChr → Wt o b 0 true (b+1) 0 0 (-2)
  | a0 {b} : o ∈ arith → Wt o b 0 true b 0 1 (-2)
  | a1 {b} : o ∈ arith → Wt o b 1 true b 0 1 0
  | a2 {b j} : o ∈ arith → Wt o b (j+2) true b j 1 2

/-- 만든 값이 쌓이지 않고, 큐에 있는 서로 다른 값이 읽은 글자의 절반쯤을 넘지 않는다.
  Y 는 둘째 글자를 찍기 전에 나올 수 있는 상태이고, σ 와 τ 는 두 수가 거기서부터 더 늘 수 있는 양이다. 뒤집히면 j = 0 에서 다시 잰다. -/
structure Few (g : List (List Char)) (Y : Nat → Ctl → Nat → Prop) (σ τ : Nat → Ctl → Nat → Int) : Prop where
  rs : ∀ {b k j}, Y b k j → 0 ≤ σ b k j ∧ σ b k j ≤ 3 ∧ 0 ≤ τ b k j ∧ τ b k j ≤ 100 ∧ j ≤ 63
  st : ∀ {b k}, b ≤ 1 → Reach g k → Y b k 0
  go : ∀ {b k j f b' j' u v}, Y b k j → Wt (fetch g k) b j f b' j' u v → b' ≤ 1 →
    Y b' (next g k f) j' ∧ σ b' (next g k f) j' + u ≤ σ b k j ∧ τ b' (next g k f) j' + v ≤ τ b k j

variable {src : List Char} {g : List (List Char)} {Y : Nat → Ctl → Nat → Prop} {σ τ : Nat → Ctl → Nat → Int}

/-- 실행하는 동안 늘 맞는 것. I 는 전체 입력, b 는 찍은 글자 수이다. -/
def Hold (Y : Nat → Ctl → Nat → Prop) (σ τ : Nat → Ctl → Nat → Int) (I : List Char) (b : Nat) (k : Ctl) (l : List Int) (i : List Char) : Prop :=
  ∃ j M r s c, I = c ++ i ∧ r <:+ c ∧ Mix M r s ∧ l = List.replicate j (M.headD 0) ++ M ∧ (j = 0 ∨ M ≠ []) ∧ Y b k j ∧
    (s : Int) + σ b k j ≤ 4 ∧ 2 * ((r.length : Int) + s) + τ b k j ≤ c.length + 102

theorem hold_few (K : Few g Y σ τ) {I b k l i} (hb : b ≤ 1) (hr : Reach g k) (hl : l.length ≤ 1) (hi : i <:+ I) : Hold Y σ τ I b k l i := by
  obtain ⟨c, rfl⟩ := hi
  have y := K.st hb hr
  have := K.rs y
  exact ⟨0, l, [], l.length, c, rfl, List.nil_suffix, .all l, rfl, .inl rfl, y, by omega, by simp only [List.length_nil]; omega⟩

theorem hold_step {A} (hok : ∀ k, Okay' A (fetch g k)) (K : Few g Y σ τ) {I b k l i f o s' l' i'} (hz : ∀ c ∈ I, chv c ≠ 0) (hr : Reach g k) (h : Hold Y σ τ I b k l i)
    (hi : i' ≠ []) (e : vexec wrap64 (fetch g k) 21 l i = .ok f o s' l' i') (hb : b + o.length ≤ 1) : Hold Y σ τ I (b + o.length) (next g k f) l' i' := by
  have hr' : Reach g (next g k f) := .go hr (pass_of e)
  obtain ⟨j, M, r, s, c, hI, hrc, hM, hl, hj, y, h1, h2⟩ := h
  have hz' : ∀ x ∈ r, chv x ≠ 0 := fun x hx => hz x (by rw [hI]; exact List.mem_append_left _ (hrc.subset hx))
  have short : l.length ≤ 1 → l' = l → i' = i → Hold Y σ τ I (b + o.length) (next g k f) l' i' := fun h h' h'' => by
    subst h'; subst h''; exact hold_few K hb hr' h ⟨c, hI.symm⟩
  -- 맨 앞의 값
  have hd : l = [] ∨ ∃ v t, M = v :: t ∧ l = List.replicate j v ++ v :: t := by
    cases M with
    | nil => left; rcases hj with rfl | h; exact hl; exact absurd rfl h
    | cons v t => exact .inr ⟨v, t, rfl, hl⟩
  have rep : ∀ (n : Nat) (v : Int) t, List.replicate (n+1) v ++ v :: t = v :: (List.replicate n v ++ v :: t) := fun n v t => rfl
  -- 여벌을 하나 꺼내거나 값을 아주 꺼낸다
  have pop : ∀ {v t f b' o}, M = v :: t → b + o = b' → b' ≤ 1 → (∀ n, j = n+1 → Wt (fetch g k) b (n+1) f b' n 0 0) →
      (j = 0 → ∃ u, Wt (fetch g k) b 0 f b' 0 u (-2) ∧ (u = 0 ∨ u = -1 ∧ v = 0)) →
      ∀ a l1, l = a :: l1 → a = v ∧ Hold Y σ τ I b' (next g k f) l1 i := by
    intro v t f b' o hv _ hb' p1 p2 a l1 ha
    subst hv
    rw [show l = List.replicate j v ++ v :: t from hl] at ha
    cases j with
    | zero =>
      rw [List.replicate_zero, List.nil_append, List.cons.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨r', q, a1, a2, a3, a4, a5⟩ := hM.pop hz'
      obtain ⟨u, m, hu⟩ := p2 rfl
      obtain ⟨g1, g2, g3⟩ := K.go y m hb'
      refine ⟨rfl, 0, t, r', q, c, hI, a2.trans hrc, a1, rfl, .inl rfl, g1, ?_, by omega⟩
      rcases hu with rfl | ⟨rfl, h0⟩
      · omega
      · have := a5 h0; omega
    | succ n =>
      rw [rep, List.cons.injEq] at ha; obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨g1, g2, g3⟩ := K.go y (p1 n rfl) hb'
      exact ⟨rfl, n, v :: t, r, s, c, hI, hrc, hM, rfl, .inr (by simp), g1, by omega, by omega⟩
  rcases hok k with q | q | q | q | q | q | q | q | ⟨_, q⟩
  · rw [q] at e; cases e
    obtain ⟨g1, g2, g3⟩ := K.go y (.st (.inl q)) hb
    exact ⟨j, M, r, s, c, hI, hrc, hM, hl, hj, g1, by simp only [List.length_nil, Nat.add_zero]; omega, by simp only [List.length_nil, Nat.add_zero]; omega⟩
  · rw [q] at e; cases e
  · rcases hd with h0 | ⟨v, t, hv, h0⟩
    · subst h0; rw [q] at e; cases e; exact short (by simp) rfl rfl
    · obtain ⟨a, l1, ha⟩ : ∃ a l1, l = a :: l1 := by cases l with | nil => simp at h0 | cons a l1 => exact ⟨a, l1, rfl⟩
      rw [ha, q] at e; cases e
      exact (pop (o := 1) hv rfl hb (fun n _ => .pr q) (fun _ => ⟨0, .r0 q, .inl rfl⟩) a _ ha).2
  · rcases hd with h0 | ⟨v, t, hv, h0⟩
    · subst h0; rw [q] at e; cases e; exact short (by simp) rfl rfl
    · obtain ⟨a, l1, ha⟩ : ∃ a l1, l = a :: l1 := by cases l with | nil => simp at h0 | cons a l1 => exact ⟨a, l1, rfl⟩
      rw [ha, q] at e; cases e
      exact (pop (o := 0) hv rfl hb (fun n _ => .po q) (fun _ => ⟨0, .p0 q, .inl rfl⟩) a _ ha).2
  · rcases hd with h0 | ⟨v, t, hv, h0⟩
    · subst h0; rw [q] at e; cases e; exact short (by simp) rfl rfl
    · obtain ⟨a, l1, ha⟩ : ∃ a l1, l = a :: l1 := by cases l with | nil => simp at h0 | cons a l1 => exact ⟨a, l1, rfl⟩
      have hav : a = v := by
        rw [h0] at ha; cases j with
        | zero => exact (List.cons.inj ha).1.symm
        | succ n => exact (List.cons.inj ha).1.symm
      rw [ha, q] at e; cases e
      refine (pop (o := 0) hv rfl hb (fun n _ => .br q) (fun _ => ⟨_, .b0 q, ?_⟩) a _ ha).2
      by_cases h : a = 0
      · right; subst hav; simp [h]
      · left; simp [h]
  · cases i with
    | nil => rw [q] at e; cases e; exact absurd rfl hi
    | cons x i =>
      rw [q] at e; cases e
      obtain ⟨g1, g2, g3⟩ := K.go y (.rd q) hb
      refine ⟨j, M ++ [chv x], r ++ [x], s, c ++ [x], by rw [hI]; simp, ?_, hM.snocR x, ?_, ?_, g1, by simp only [List.length_nil, Nat.add_zero]; omega, by simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]; omega⟩
      · obtain ⟨d, rfl⟩ := hrc; exact ⟨d, by simp⟩
      · show l ++ [_] = _; rw [hl]
        rcases hj with rfl | hj
        · simp
        · cases M with
          | nil => exact absurd rfl hj
          | cons _ _ => simp
      · exact hj.imp id fun _ => by simp
  · rcases hd with h0 | ⟨v, t, hv, h0⟩
    · subst h0; rw [q] at e; cases e; exact short (by simp) rfl rfl
    · obtain ⟨a, l1, ha⟩ : ∃ a l1, l = a :: l1 := by cases l with | nil => simp at h0 | cons a l1 => exact ⟨a, l1, rfl⟩
      have hav : a = v := by
        rw [h0] at ha; cases j with
        | zero => exact (List.cons.inj ha).1.symm
        | succ n => exact (List.cons.inj ha).1.symm
      rw [ha, q] at e; cases e
      obtain ⟨g1, g2, g3⟩ := K.go y (.du q) hb
      subst hv; subst hav
      exact ⟨j+1, a :: t, r, s, c, hI, hrc, hM, by rw [← ha, h0]; rfl, .inr (by simp), g1, by simp only [List.length_nil, Nat.add_zero]; omega, by simp only [List.length_nil, Nat.add_zero]; omega⟩
  · rw [q] at e; cases e
    obtain ⟨g1, g2, g3⟩ := K.go y (.st (.inr q)) hb
    exact ⟨j, M, r, s, c, hI, hrc, hM, hl, hj, g1, by simp only [List.length_nil, Nat.add_zero]; omega, by simp only [List.length_nil, Nat.add_zero]; omega⟩
  · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) q
    rw [vexec_bin hp] at e; unfold vbin at e
    split at e
    · rename_i a a' l1
      split at e
      · cases e
      · rename_i x _
        cases e
        rcases hd with h0 | ⟨v, t, rfl, h0⟩
        · cases h0
        simp only [List.length_nil, Nat.add_zero] at hb ⊢
        match j, h0, y, h1, h2 with
        | 0, h0, y, h1, h2 =>
          rw [List.replicate_zero, List.nil_append] at h0; injection h0 with h3 h4; subst h3; subst h4
          obtain ⟨r1, q1, a1, a2, a3, a4, _⟩ := hM.pop hz'
          obtain ⟨r2, q2, b1, b2, b3, b4, _⟩ := a1.pop fun x hx => hz' x (a2.subset hx)
          obtain ⟨g1, g2, g3⟩ := K.go y (.a0 q) hb
          exact ⟨0, l1 ++ [x], r2, q2+1, c, hI, (b2.trans a2).trans hrc, b1.snocN x, rfl, .inl rfl, g1, by omega, by omega⟩
        | 1, h0, y, h1, h2 =>
          injection h0 with h3 h4; injection h4 with h4 h5; subst h3; subst h4; subst h5
          obtain ⟨r1, q1, a1, a2, a3, a4, _⟩ := hM.pop hz'
          obtain ⟨g1, g2, g3⟩ := K.go y (.a1 q) hb
          exact ⟨0, l1 ++ [x], r1, q1+1, c, hI, a2.trans hrc, a1.snocN x, rfl, .inl rfl, g1, by omega, by omega⟩
        | n+2, h0, y, h1, h2 =>
          rw [rep, rep] at h0; injection h0 with h3 h4; injection h4 with h4 h5; subst h3; subst h4; subst h5
          obtain ⟨g1, g2, g3⟩ := K.go y (.a2 q) hb
          exact ⟨n, (a' :: t) ++ [x], r, s+1, c, hI, hrc, hM.snocN x, by show (_ ++ _) ++ [x] = _; simp, .inr (by simp), g1, by omega, by omega⟩
    · rename_i hs; cases e
      refine short ?_ rfl rfl
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp
      · simp
      · exact absurd rfl (hs a b l)

theorem hold_goes {A} (hok : ∀ k, Okay' A (fetch g k)) (K : Few g Y σ τ) {k I b} (hz : ∀ c ∈ I, chv c ≠ 0) (hr : Reach g k) {p y} (h : Goes g (k, 21, [], I) p y) :
    y.2.2.2 ≠ [] → b + p.length ≤ 1 → y.2.1 = 21 ∧ Hold Y σ τ I (b + p.length) y.1 y.2.2.1 y.2.2.2 := by
  induction h with
  | rf => intro _ hb; exact ⟨rfl, hold_few K hb hr (by simp) (List.suffix_refl _)⟩
  | @st p y f o s l i h1 e ih =>
    intro hi hb
    rw [List.length_append] at hb ⊢
    have hi' : y.2.2.2 ≠ [] := fun h0 => by have := suf_ex (hok _).up e; rw [h0] at this; exact hi (List.suffix_nil.1 this)
    obtain ⟨i1, i2⟩ := ih hi' (by omega)
    rw [i1] at e
    rw [← Nat.add_assoc]
    exact ⟨st_21 (hok _).up e, hold_step hok K hz (h1.reach hr) i2 hi e (by omega)⟩

/-! ### 입력 -/

theorem digit_nz (n) : chv (digit n) ≠ 0 := by unfold digit; split <;> decide
theorem nat_nz : ∀ f n, ∀ c ∈ showNatAux f n, chv c ≠ 0 := by
  intro f; induction f with
  | zero => intro n c hc; rw [List.mem_singleton.1 hc]; exact digit_nz _
  | succ f ih =>
    intro n c hc; unfold showNatAux at hc; split at hc
    · rw [List.mem_singleton.1 hc]; exact digit_nz _
    · rcases List.mem_append.1 hc with hc | hc
      · exact ih _ c hc
      · rw [List.mem_singleton.1 hc]; exact digit_nz _
theorem int_nz : ∀ v, ∀ c ∈ showInt v, chv c ≠ 0
  | .ofNat n, c, hc => nat_nz _ _ c hc
  | .negSucc n, c, hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · exact nat_nz _ _ c hc
theorem inp_nz {xs c} (hc : c ∈ inputText xs) : chv c ≠ 0 := by
  rcases List.mem_append.1 hc with hc | hc
  · exact nat_nz _ _ c hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.1 hc
      rcases List.mem_append.1 hv with hv | hv
      · exact int_nz v c hv
      · rw [List.mem_singleton.1 hv]; decide

/-- `near_sel` 이 고른 앞의 20묶음 a 뒤에 424묶음 b 를 붙인 것 -/
abbrev glue (a b : Nat) : Nat := a % 6^20 + 6^20 * b
set_option exponentiation.threshold 2000 in
theorem glue_ok {a b : Nat} (hb : b < 6^424) : glue a b < 6^444 ∧ bl 20 0 (glue a b) = bl 20 0 a ∧ text (bl 444 0 (glue a b)) = text (bl 20 0 a) ++ text (bl 424 20 b) := by
  have e1 : glue a b / 6^20 = b := by unfold glue; omega
  have e2 : bl 20 0 (glue a b) = bl 20 0 a := by rw [← bl_mod 20 0 (glue a b), ← bl_mod 20 0 a]; congr 1; unfold glue; omega
  refine ⟨?_, e2, by rw [split20, e1, e2]⟩
  have p : (6:Nat)^444 = 6^20 * 6^424 := by rw [← Nat.pow_add]
  rw [p]; unfold glue
  have : a % 6^20 < 6^20 := Nat.mod_lt _ (by decide)
  calc a % 6^20 + 6^20 * b < 6^20 + 6^20 * b := by omega
    _ = 6^20 * (b + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hb
theorem len_20 (a) : (text (bl 20 0 a)).length = 200 := by
  have e : bl 225 0 a = bl 20 0 a ++ _ := bl_app 20 205 0 a
  rw [domA.text_len _ (fun v hv => mA (x := a) (by rw [e]; exact List.mem_append_left _ hv)), bl_len]
theorem len_170 (b) : (text (bl 170 20 b)).length = 1700 := by
  have e : bl 225 0 (6^20 * b) = bl 20 0 (6^20 * b) ++ bl 205 20 (6^20 * b / 6^20) := bl_app 20 205 0 _
  have e' : bl 205 20 b = bl 170 20 b ++ _ := bl_app 170 35 20 b
  rw [Nat.mul_div_cancel_left _ (by decide), e'] at e
  rw [domA.text_len _ (fun v hv => mA (x := 6^20 * b) (by rw [e]; exact List.mem_append_right _ (List.mem_append_left _ hv))), bl_len]
theorem yy_len : yy.length = 48 := by decide
set_option exponentiation.threshold 2000 in
theorem len_424 {b : Nat} (hb : b < 6^424) : (text (bl 424 20 b)).length = 3802 := by
  obtain ⟨h1, _, h3⟩ := glue_ok (a := 0) hb
  have := len_inp (glue 0 b)
  rw [inp1, inp_split h1, h3] at this
  simp only [List.length_append, len_20, yy_len, show hd9.length = 4 by decide, show fin1.length = 5 by decide] at this
  omega

/-! ### 세기 -/

/-- 하나마다 N 가지인 것을 n 개 이하로 늘어놓은 것의 수 -/
theorem Card.lst {α : Type} {P : α → Prop} {N : Nat} (h : Card P N) (n : Nat) : Card (fun Q : List α => Q.length ≤ n ∧ ∀ x ∈ Q, P x) ((N+1)^n) := by
  obtain ⟨f, f1, f2⟩ := h
  let F : List α → Nat := fun Q => Q.foldr (fun x t => (f x + 1) + (N+1) * t) 0
  refine ⟨F, ?_, ?_⟩
  · intro Q; revert n; induction Q with
    | nil => intro n _; exact Nat.pow_pos (Nat.succ_pos _)
    | cons x Q ih =>
      intro n hQ
      cases n with
      | zero => exact absurd hQ.1 (by simp)
      | succ n =>
        have h1 := ih n ⟨by have := hQ.1; simp at this; exact this, fun y hy => hQ.2 y (List.mem_cons_of_mem _ hy)⟩
        have h2 := f1 x (hQ.2 x (List.mem_cons_self ..))
        show (f x + 1) + (N+1) * F Q < (N+1)^(n+1)
        calc (f x + 1) + (N+1) * F Q < (N+1) + (N+1) * F Q := by omega
          _ = (N+1) * (F Q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ (N+1) * (N+1)^n := Nat.mul_le_mul_left _ h1
          _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]
  · intro Q; induction Q with
    | nil =>
      intro Q' _ _ e
      cases Q' with
      | nil => rfl
      | cons y Q' => have : 0 = (f y + 1) + (N+1) * F Q' := e; omega
    | cons x Q ih =>
      intro Q' hQ hQ' e
      cases Q' with
      | nil => have : (f x + 1) + (N+1) * F Q = 0 := e; omega
      | cons y Q' =>
        have e : (f x + 1) + (N+1) * F Q = (f y + 1) + (N+1) * F Q' := e
        have h1 := f1 x (hQ.2 x (List.mem_cons_self ..)); have h2 := f1 y (hQ'.2 y (List.mem_cons_self ..))
        have hm : ∀ {u t : Nat}, u < N → (u + 1 + (N+1) * t) / (N+1) = t ∧ (u + 1 + (N+1) * t) % (N+1) = u + 1 := fun hu =>
          ⟨by rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega)]; omega, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]⟩
        have q1 := hm (t := F Q) h1; have q2 := hm (t := F Q') h2
        rw [e] at q1
        have e1 : f x = f y := by have := q1.2.symm.trans q2.2; omega
        have e2 : F Q = F Q' := q1.1.symm.trans q2.1
        rw [f2 x y (hQ.2 x (List.mem_cons_self ..)) (hQ'.2 y (List.mem_cons_self ..)) e1,
          ih Q' ⟨by have := hQ.1; simp at this; omega, fun z hz => hQ.2 z (List.mem_cons_of_mem _ hz)⟩ ⟨by have := hQ'.1; simp at this; omega, fun z hz => hQ'.2 z (List.mem_cons_of_mem _ hz)⟩ e2]

abbrev TM := Ctl × Bool × Bool × Nat × Nat × List (Nat × Int) × Nat
def VM (src : List Char) (c : TM) : Prop := LK (rows src) c.1 ∧ (fun _ => True) c.2.1 ∧ (fun _ => True) c.2.2.1 ∧ c.2.2.2.1 < 64 ∧ c.2.2.2.2.1 < 4096 ∧
  (c.2.2.2.2.2.1.length ≤ 4 ∧ ∀ e ∈ c.2.2.2.2.2.1, e.1 < 4096 ∧ VB e.2) ∧ c.2.2.2.2.2.2 < 6^254
def RM (src : List Char) (a b : Nat) (c : TM) : Prop := ∃ r n T, r <:+ text (bl 254 190 c.2.2.2.2.2.2) ∧ r.length = c.2.2.2.2.1 ∧
  veval wrap64 (rows src) n c.1 21 (List.replicate c.2.2.2.1 ((dec c.2.2.2.2.2.1 r).headD 0) ++ dec c.2.2.2.2.2.1 r) (yy ++ fin1) = some T ∧
  ob c.2.1 ++ T ++ nlv c.2.2.1 = text (ba (glue a b)) ++ fin1
def nM : Nat := 2^20 * (4 * 3) * (2 * (2 * (64 * (4096 * ((4096 * 2^64 + 1)^4 * 6^254)))))
set_option exponentiation.threshold 2000 in
theorem numM : nM < 6^424 := by decide +kernel

set_option exponentiation.threshold 2000 in
/-- **만든 값이 쌓이지 않으면 풀이가 없다.** 산술은 무엇이든 섞어 써도 되고, `ㅊ` 의 수와 배치에 조건이 없다. -/
theorem no_made {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' A (fetch (rows src) k)) (K : Few (rows src) Y σ τ) : False := by
  obtain ⟨a, c0, o, k, r0, _, hcr, hk, hrk, hcut⟩ := near_sel h hc fun k => (hok k).up
  have cv : Card (VM src) nM := ((card_lk src).mono (Nat.mul_le_mul_right _ hc)).prod (card_bool.prod (card_bool.prod ((Card.nat 64).prod ((Card.nat 4096).prod
    ((((Card.nat 4096).prod card_vb).lst 4).prod (Card.nat (6^254)))))))
  have cd : Card (fun b : Nat => b < 6^424) nM := cv.rel (R := RM src a) (fun b hb => ?_) (fun b b' c hb hb' r r' => ?_)
  · exact absurd numM (Nat.not_lt.2 cd.le)
  · obtain ⟨g1, g2, g3⟩ := glue_ok (a := a) hb
    -- 두 입력의 실행
    have run : ∀ f, (hd9 ++ text (ba (glue a b))) ++ f = c0 ++ ((r0 ++ text (bl 424 20 b)) ++ (yy ++ f)) := fun f => by
      rw [inp_split g1, g3, ← List.append_assoc hd9, ← hcr]; simp
    obtain ⟨n1, T1, e1, a1⟩ := solve_veval h (fun k => (hok k).up) _ (valid_ba (glue a b) 1000 (.inl rfl))
    obtain ⟨n2, T2, e2, a2⟩ := solve_veval h (fun k => (hok k).up) _ (valid_ba (glue a b) (-1000) (.inr rfl))
    have hzI : ∀ x ∈ (r0 ++ text (bl 424 20 b)) ++ (yy ++ fin1), chv x ≠ 0 := fun x hx =>
      inp_nz (xs := ba (glue a b) ++ [1000]) (by rw [inp1, run]; exact List.mem_append_right _ hx)
    rw [inp1, run] at e1; rw [inp2, run] at e2
    obtain ⟨m1, S1, b1, rfl⟩ := hcut _ _ _ e1
    obtain ⟨m2, S2, b2, rfl⟩ := hcut _ _ _ e2
    obtain ⟨v1, d1⟩ := acc a1; rw [srt1] at d1
    obtain ⟨v2, d2⟩ := acc a2
    obtain ⟨t1, ht1⟩ := ba_head (glue a b)
    obtain ⟨t2, ht2⟩ := srt2 (glue a b)
    rw [ht2] at d2
    -- 앞에 찍은 것은 많아야 `-` 하나이다
    have two : ∀ {P S S' : List Char}, P ++ S ++ nlv v1 = text (ba (glue a b)) ++ fin1 → P ++ S' ++ nlv v2 = '-' :: '1' :: '0' :: t2 → ∃ q, P = ob q := by
      intro P S S' h1 h2
      rw [ht1] at h1
      rcases P with _ | ⟨x, _ | ⟨y, P⟩⟩
      · exact ⟨true, rfl⟩
      · simp at h1; exact ⟨false, by rw [h1.1]; rfl⟩
      · simp at h1 h2; exact absurd (h1.2.1.symm.trans h2.2.1) (by decide)
    have diff : S1 ≠ S2 := fun he => by
      subst he; rw [ht1] at d1
      generalize o ++ S1 = X at d1 d2
      rcases X with _ | ⟨x, _ | ⟨y, X⟩⟩
      · have := congrArg List.length d1; have := nlv_len v1; simp at *; omega
      · have := congrArg List.length d2; have := nlv_len v2; simp at *; omega
      · simp at d1 d2; exact absurd (d1.2.1.symm.trans d2.2.1) (by decide)
    obtain ⟨k0, l0, p0, hw⟩ : ∃ k0 l0 p0, ∀ w', Goes (rows src) (k, 21, [], (r0 ++ text (bl 424 20 b)) ++ w') p0 (k0, 21, l0, w') := by
      rcases walk_on (fun k => (hok k).up) (yy ++ fin1) m1 k [] (r0 ++ text (bl 424 20 b)) S1 b1 with w | w
      · exact w
      · obtain ⟨m, hm⟩ := w (yy ++ fin2)
        exact absurd (veval_det _ _ _ _ _ _ _ _ hm b2) diff
    have G := hw (yy ++ fin1)
    obtain ⟨m3, S3, b3, rfl⟩ := G.left b1
    obtain ⟨m4, S4, b4, rfl⟩ := (hw (yy ++ fin2)).left b2
    rw [← List.append_assoc] at d1 d2
    obtain ⟨q, hq⟩ := two d1 d2
    have hlen : o.length + p0.length ≤ 1 := by rw [← List.length_append, hq]; cases q <;> decide
    obtain ⟨_, j, M, r, s, c, hI, hrc, hM, hl, _, y, h1, h2⟩ := hold_goes hok K (b := o.length) hzI hrk G (by simp [fin1]) hlen
    have hcc : c = r0 ++ text (bl 424 20 b) := (List.append_cancel_right hI).symm
    have rg := K.rs y
    obtain ⟨⟨_, vb, k2⟩, _⟩ := G.good (fun k => (hok k).up) ⟨rfl, (fun _ h => nomatch h), hk⟩
    have L0 : r0.length ≤ 204 := by
      have := congrArg List.length hcr; simp only [List.length_append, len_20, show hd9.length = 4 by decide] at this; omega
    have L1 : c.length ≤ 4006 := by rw [hcc, List.length_append, len_424 hb]; omega
    have e3 : bl 424 20 b = bl 170 20 b ++ bl 254 190 (b / 6^170) := bl_app 170 254 20 b
    have L2 : (text (bl 254 190 (b / 6^170))).length = 2102 := by
      have := len_424 hb; rw [e3, text_app, List.length_append, len_170] at this; omega
    have hrs : r <:+ text (bl 254 190 (b / 6^170)) := by
      refine List.suffix_of_suffix_length_le (hcc ▸ hrc) ?_ (by omega)
      rw [e3, text_app, ← List.append_assoc]; exact List.suffix_append _ _
    obtain ⟨C, c1, c2, c3⟩ := hM.code
    obtain ⟨k', m5, q1, q2⟩ := skip_nop _ _ _ k2 b3
    refine ⟨(k', q, v1, j, r.length, C, b / 6^170), ⟨q1, trivial, trivial, by show j < 64; omega, by show r.length < 4096; omega, ⟨by show C.length ≤ 4; omega, fun e he => ?_⟩, ?_⟩, r, m5, S3, hrs, rfl, ?_, by rw [← hq]; exact d1⟩
    · obtain ⟨u1, u2⟩ := c3 e he
      exact ⟨by omega, vb _ (by show e.2 ∈ l0; rw [show l0 = _ from hl]; exact List.mem_append_right _ u2)⟩
    · show b / 6^170 < 6^254
      have : (6:Nat)^424 = 6^170 * 6^254 := by rw [← Nat.pow_add]
      exact Nat.div_lt_of_lt_mul (this ▸ hb)
    · simp only [c2]; rw [← show l0 = _ from hl]; exact q2
  · obtain ⟨x, n, T, u1, u2, u3, u4⟩ := r
    obtain ⟨x', n', T', w1, w2, w3, w4⟩ := r'
    have := suf_eq u1 w1 (u2.trans w2.symm); subst this
    have := veval_det _ _ _ _ _ _ _ _ u3 w3; subst this
    rw [u4] at w4
    have e := text_inj2 _ _ (fun x hx => (ba_mem hx).2.2) (fun x hx => (ba_mem hx).2.2) (List.append_cancel_right w4)
    have hp : (6:Nat)^444 ≤ 6^450 := Nat.pow_le_pow_right (by decide) (by decide)
    have := bl_inj 450 0 _ _ (Nat.lt_of_lt_of_le (glue_ok (a := a) hb).1 hp) (Nat.lt_of_lt_of_le (glue_ok (a := a) hb').1 hp) e
    unfold glue at this; omega

end Aheui
#print axioms Aheui.no_made
