import TwoWay
/-! # 값 하나를 다루는 일을 사건으로 나누기
  아무 일도 하지 않는 글자를 건너뛰고 `ㅃ`, `타`, 그리고 하나를 꺼내는 명령(`ㅊ` `마` `맣`)만 본다(`S.ev`).
  맨 앞의 값이 바뀌면 다음 값을 다루기 시작한다. 그 되풀이가 `Wk` 이고, 느는 양의 합이 늘 정해진 수 이하이면 `Room` 이다(`room_of_walk`).
  몇 자리를 맴돌면서 `타` 에 여벌 없이 오지 않으면 글자가 지나가지 못한다(`ring`). -/
namespace Aheui.Wall
variable {g : List (List Char)}

/-- 하나를 꺼내는 명령 -/
def Pl (g : List (List Char)) (k : Ctl) : Prop := fetch g k = .pop ∨ fetch g k = .printChr ∨ fetch g k = .br
/-- 그 명령에서 나가는 쪽 -/
def ex (g : List (List Char)) (c : Bool) (k : Ctl) : Ctl := if fetch g k = .br then next g k c else next g k true

/-- 맨 앞의 값이 바뀔 때까지: 느는 양 m 과 그다음 자리 z -/
inductive Slot (g : List (List Char)) : Pt → Int → Ctl → Prop where
  | e {x y u} : Sl g x y u → ke g x.c x.k x.j = none → Slot g x u y.k
  | s {x y u m z} : Sl g x y u → ke g x.c x.k x.j = some (y.k, y.j) → y.c = x.c → Slot g y m z → Slot g x (u + m) z

theorem Slot.rem {x m z} (h : Slot g x m z) : Rem g x m := by
  induction h with
  | e s h => exact .e s h
  | s s h e _ ih => exact .s s h e ih
theorem Alive.slot {x} (h : Alive g x) : ∃ m z, Slot g x m z := by
  induction h with
  | here h _ => exact ⟨_, _, .e (.a0 h (c' := true)) (by simp [Wall.ke, h])⟩
  | go s _ ih =>
    rcases s.ke with ⟨a, b⟩ | ⟨a, _⟩
    · obtain ⟨m, z, hm⟩ := ih; exact ⟨_, _, .s s a b hm⟩
    · exact ⟨_, _, .e s a⟩
/-- 맨 앞의 값이 바뀔 때의 다음 자리도 한 가지뿐이다. -/
theorem Sl.end_det {x y y' u u'} (h : Sl g x y u) (h' : Sl g x y' u') : y.k = y'.k := by
  cases h <;> cases h' <;> first | rfl | simp_all
theorem Slot.det {x m m' z z'} (h : Slot g x m z) (h' : Slot g x m' z') : m = m' ∧ z = z' := by
  refine ⟨h.rem.det h'.rem, ?_⟩
  induction h generalizing m' z' with
  | e s h => cases h' with
    | e s' _ => exact s.end_det s'
    | s _ h1 => rw [h] at h1; cases h1
  | s s h _ _ ih => cases h' with
    | e _ h1 => rw [h] at h1; cases h1
    | s s' _ _ h2 =>
      obtain ⟨rfl, _⟩ := s.det s' (by rw [h]; exact fun h => nomatch h)
      exact ih h2

/-- 값의 0 여부가 c 이고 여벌이 j 개일 때 k 에서 시작해, m 만큼 늘고 z 에서 다음 값으로 넘어간다. 글자가 지나갈 수 있는 것만 본다. -/
structure S (g : List (List Char)) (c : Bool) (k : Ctl) (j : Nat) (m : Int) (z : Ctl) : Prop where
  r : Reach g k
  a : ∃ b, Alive g ⟨b, k, j, c⟩ ∧ Slot g ⟨b, k, j, c⟩ m z

theorem kp_trans {c n n' k j k1 j1 k2 j2} (h : Kp g c n k j k1 j1) (h' : Kp g c n' k1 j1 k2 j2) : Kp g c (n + n') k j k2 j2 := by
  induction h' with
  | z => exact h
  | s _ e ih => exact .s (ih h) e
/-- 한 걸음 이상 -/
def Hop (g : List (List Char)) (c : Bool) (k : Ctl) (j : Nat) (k' : Ctl) (j' : Nat) : Prop := ∃ n, Kp g c (n+1) k j k' j'
theorem Hop.trans {c k j k1 j1 k2 j2} (h : Hop g c k j k1 j1) (h' : Hop g c k1 j1 k2 j2) : Hop g c k j k2 j2 := by
  obtain ⟨n, h⟩ := h; obtain ⟨n', h'⟩ := h'
  exact ⟨n + 1 + n', by have := kp_trans h h'; exact this⟩
/-- 여벌이 줄지 않은 채 돌아올 수 없다. -/
theorem S.no {c k j j' m z} (h : S g c k j' m z) (p : Hop g c k j k j') (hj : j ≤ j') : False := by
  obtain ⟨n, p⟩ := p; obtain ⟨b, _, s⟩ := h.a
  obtain ⟨_, hf⟩ := s.rem.fin
  exact loop p hj hf

theorem Clean.kp {c j k z} (h : Clean g k z) : ∃ n, Kp g c n k j z j := by
  induction h with
  | z => exact ⟨0, .z⟩
  | @s k z i _ ih =>
    obtain ⟨n, h⟩ := ih
    have : Kp g c 1 k j (next g k true) j := .s .z (by rcases i with i | i | i <;> simp [Wall.ke, i])
    exact ⟨1 + n, kp_trans this h⟩
theorem Clean.det {k z z'} (h : Clean g k z) (h' : Clean g k z') (hz : ¬ Idle g z) (hz' : ¬ Idle g z') : z = z' := by
  induction h with
  | z => cases h' with
    | z => rfl
    | s i _ => exact absurd i hz
  | s i _ ih => cases h' with
    | z => exact absurd i hz'
    | s _ h' => exact ih h' hz
theorem idle_dup {k} (h : fetch g k = .dup) : ¬ Idle g k := by simp [Idle, h]
theorem idle_sub {k} (h : fetch g k = .sub) : ¬ Idle g k := by simp [Idle, h]
theorem idle_pl {k} (h : Pl g k) : ¬ Idle g k := by rcases h with h | h | h <;> simp [Idle, h]

/-- 아무 일도 하지 않는 글자를 건너뛴다. -/
theorem S.skip {c k j m z t} (h : S g c k j m z) (ht : Clean g k t) : S g c t j m z := by
  induction ht with
  | z => exact h
  | s i _ ih =>
    refine ih ?_
    obtain ⟨b, a, s⟩ := h.a
    cases s with
    | e s e => rcases i with i | i | i <;> simp [Wall.ke, i] at e
    | @s _ y u m _ s e ec h1 =>
      have hy := s.idle i
      have ha := a.keep s (by rw [e]; exact fun h => nomatch h)
      have hu : u = 0 := by cases s <;> first | rfl | (exfalso; simp_all [Idle])
      have hr : Reach g y.k := s.reach h.r
      rw [hy] at ha h1 hr; subst hu
      exact ⟨hr, b, ha, by rw [Int.zero_add]; exact h1⟩

/-- 이미 아는 사건이 `ㅃ` 일 때 -/
theorem S.dup {c k j m z t} (h : S g c k j m z) (ht : Clean g k t) (hd : fetch g t = .dup) : S g c (next g t true) (j+1) m z ∧ Hop g c k j (next g t true) (j+1) := by
  have h1 := h.skip ht
  obtain ⟨n, hn⟩ := ht.kp (c := c) (j := j)
  refine ⟨?_, n, .s hn (by simp [Wall.ke, hd])⟩
  obtain ⟨b, a, s⟩ := h1.a
  cases s with
  | e s e => simp [Wall.ke, hd] at e
  | @s _ y u m _ s e ec h2 =>
    have ha := a.keep s (by rw [e]; exact fun h => nomatch h)
    have hr : Reach g y.k := s.reach h1.r
    cases s with
    | st i => exact absurd i (idle_dup hd)
    | du _ => exact ⟨hr, _, ha, by rw [Int.zero_add]; exact h2⟩
    | po h' | p0 h' | br h' | b0 h' | pr h' | r0 h' | a2 h' | a1 h' | a0 h' => rw [hd] at h'; cases h'
/-- `타` 일 때 -/
theorem S.sub {c k j m z t} (h : S g c k j m z) (ht : Clean g k t) (hd : fetch g t = .sub) :
    (j = 0 ∧ m = -1 ∧ z = next g t true) ∨ (j = 1 ∧ m = 0 ∧ z = next g t true) ∨ ∃ i m', j = i + 2 ∧ m = 1 + m' ∧ S g c (next g t true) i m' z ∧ Hop g c k j (next g t true) i := by
  have h1 := h.skip ht
  obtain ⟨n, hn⟩ := ht.kp (c := c) (j := j)
  obtain ⟨b, a, s⟩ := h1.a
  cases s with
  | e s e =>
    cases s with
    | st i => exact absurd i (idle_sub hd)
    | a2 h' => simp [Wall.ke, h'] at e
    | a1 h' => exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | a0 h' => exact .inl ⟨rfl, rfl, rfl⟩
    | du h' | po h' | p0 h' | br h' | b0 h' | pr h' | r0 h' => rw [hd] at h'; cases h'
  | @s _ y u m _ s e ec h2 =>
    have ha := a.keep s (by rw [e]; exact fun h => nomatch h)
    have hr : Reach g y.k := s.reach h1.r
    cases s with
    | st i => exact absurd i (idle_sub hd)
    | a2 h' => exact .inr (.inr ⟨_, _, rfl, rfl, ⟨hr, _, ha, h2⟩, n, .s hn (by simp [Wall.ke, hd])⟩)
    | a1 h' => simp [Wall.ke, h'] at e
    | a0 h' => simp [Wall.ke, h'] at e
    | du h' | po h' | p0 h' | br h' | b0 h' | pr h' | r0 h' => rw [hd] at h'; cases h'
/-- 하나를 꺼낼 때 -/
theorem S.pl {c k j m z t} (h : S g c k j m z) (ht : Clean g k t) (hd : Pl g t) :
    (j = 0 ∧ m = -1 ∧ z = ex g c t) ∨ ∃ i, j = i + 1 ∧ S g c (ex g c t) i m z ∧ Hop g c k j (ex g c t) i := by
  have h1 := h.skip ht
  obtain ⟨n, hn⟩ := ht.kp (c := c) (j := j)
  have eb : fetch g t = .br → ex g c t = next g t c := fun h => if_pos h
  have en : fetch g t ≠ .br → ex g c t = next g t true := fun h => if_neg h
  obtain ⟨b, a, s⟩ := h1.a
  cases s with
  | e s e =>
    left
    cases s with
    | st i => exact absurd i (idle_pl hd)
    | p0 h' => exact ⟨rfl, rfl, (en (by rw [h']; decide)).symm⟩
    | b0 h' => exact ⟨rfl, rfl, (eb h').symm⟩
    | r0 h' => exact ⟨rfl, rfl, (en (by rw [h']; decide)).symm⟩
    | po h' | br h' | pr h' | a2 h' | du h' => simp [Wall.ke, h'] at e
    | a1 h' | a0 h' => rcases hd with hd | hd | hd <;> (rw [hd] at h'; cases h')
  | @s _ y u m _ s e ec h2 =>
    right
    have ha := a.keep s (by rw [e]; exact fun h => nomatch h)
    have hr : Reach g y.k := s.reach h1.r
    cases s with
    | st i => exact absurd i (idle_pl hd)
    | po h' => rw [en (by rw [h']; decide)]; exact ⟨_, rfl, ⟨hr, _, ha, by rw [Int.zero_add]; exact h2⟩, n, .s hn (by simp [Wall.ke, h'])⟩
    | pr h' => rw [en (by rw [h']; decide)]; exact ⟨_, rfl, ⟨hr, _, ha, by rw [Int.zero_add]; exact h2⟩, n, .s hn (by simp [Wall.ke, h'])⟩
    | br h' => rw [eb h']; exact ⟨_, rfl, ⟨hr, _, ha, by rw [Int.zero_add]; exact h2⟩, n, .s hn (by simp [Wall.ke, h'])⟩
    | p0 h' | b0 h' | r0 h' => simp [Wall.ke, h'] at e
    | a2 h' | a1 h' | a0 h' | du h' => rcases hd with hd | hd | hd <;> (rw [hd] at h'; cases h')

/-- **다음 사건.** -/
theorem S.ev {c k j m z} (h : S g c k j m z) : ∃ t, Clean g k t ∧ (fetch g t = .dup ∨ fetch g t = .sub ∨ Pl g t) := by
  obtain ⟨b, _, s⟩ := h.a
  generalize hx : (⟨b, k, j, c⟩ : Pt) = x at s
  have : k = x.k := by rw [← hx]
  rw [this]; clear hx this h
  induction s with
  | @e x y u s _ =>
    refine ⟨_, .z, ?_⟩
    rename_i e
    cases s with
    | st i => rcases i with i | i | i <;> simp [Wall.ke, i] at e
    | du h' => exact .inl h'
    | po h' | p0 h' => exact .inr (.inr (.inl h'))
    | pr h' | r0 h' => exact .inr (.inr (.inr (.inl h')))
    | br h' | b0 h' => exact .inr (.inr (.inr (.inr h')))
    | a2 h' | a1 h' | a0 h' => exact .inr (.inl h')
  | @s x y u m z s _ _ _ ih =>
    cases s with
    | st i => obtain ⟨t, h1, h2⟩ := ih; exact ⟨t, .s i h1, h2⟩
    | du h => exact ⟨_, .z, .inl h⟩
    | po h => exact ⟨_, .z, .inr (.inr (.inl h))⟩
    | p0 h => exact ⟨_, .z, .inr (.inr (.inl h))⟩
    | br h => exact ⟨_, .z, .inr (.inr (.inr (.inr h)))⟩
    | b0 h => exact ⟨_, .z, .inr (.inr (.inr (.inr h)))⟩
    | pr h => exact ⟨_, .z, .inr (.inr (.inr (.inl h)))⟩
    | r0 h => exact ⟨_, .z, .inr (.inr (.inr (.inl h)))⟩
    | a2 h => exact ⟨_, .z, .inr (.inl h)⟩
    | a1 h => exact ⟨_, .z, .inr (.inl h)⟩
    | a0 h => exact ⟨_, .z, .inr (.inl h)⟩

/-! ### 맴돌기 -/

/-- 자리와 거기 올 때의 여벌 수의 하한(P). 어느 쪽으로 가도 다시 그런 자리로 간다. `타` 에는 늘 여벌이 있다. -/
def RingP (g : List (List Char)) (P : Ctl → Nat → Prop) : Prop := ∀ t μ, P t μ →
  (fetch g t = .dup ∧ ∃ t' μ', P t' μ' ∧ Clean g (next g t true) t' ∧ μ' ≤ μ + 1) ∨
  (fetch g t = .sub ∧ 1 ≤ μ ∧ ∃ t' μ', P t' μ' ∧ Clean g (next g t true) t' ∧ μ' ≤ μ - 2) ∨
  (Pl g t ∧ ∀ c, ∃ t' μ', P t' μ' ∧ Clean g (ex g c t) t' ∧ μ' ≤ μ - 1)

theorem ring {P} (R : RingP g P) {x} (h : Alive g x) : ∀ t μ, P t μ → Clean g x.k t → μ ≤ x.j → False := by
  induction h with
  | @here b k c h _ =>
    intro t μ ht hc hj
    cases hc with
    | s i _ => exact idle_sub h i
    | z => rcases R _ _ ht with ⟨h', _⟩ | ⟨_, h', _⟩ | ⟨h', _⟩
           · rw [h] at h'; cases h'
           · simp at hj; omega
           · rcases h' with h' | h' | h' <;> rw [h] at h' <;> cases h'
  | @go x y u s _ ih =>
    intro t μ ht hc hj
    cases hc with
    | s i hc => exact ih t μ ht (by rw [s.idle i]; exact hc) (by rw [s.idle i]; exact hj)
    | z =>
      rcases R _ _ ht with ⟨h', t', μ', a, b, c⟩ | ⟨h', h1, t', μ', a, b, c⟩ | ⟨h', q⟩
      · cases s with
        | du _ => exact ih t' μ' a b (by simp at hj ⊢; omega)
        | st i => rcases i with i | i | i <;> simp [i] at h'
        | _ h => simp [h] at h'
      · cases s with
        | st i => rcases i with i | i | i <;> simp [i] at h'
        | a2 _ => exact ih t' μ' a b (by simp at hj ⊢; omega)
        | a1 _ => exact ih t' μ' a b (by simp at hj ⊢; omega)
        | a0 _ => exact ih t' μ' a b (by simp at hj ⊢; omega)
        | _ h => simp [h] at h'
      · have pq : ∀ {o} (_ : fetch g x.k = o), o = .pop ∨ o = .printChr ∨ o = .br := fun h => h ▸ h'
        cases s with
        | st i => rcases i with i | i | i <;> simp [Pl, i] at h'
        | du h => simp [Pl, h] at h'
        | a2 h => simp [Pl, h] at h'
        | a1 h => simp [Pl, h] at h'
        | a0 h => simp [Pl, h] at h'
        | po h => obtain ⟨t', μ', a, b, c⟩ := q true; exact ih t' μ' a (by simpa [ex, h] using b) (by simp at hj ⊢; omega)
        | p0 h => obtain ⟨t', μ', a, b, c⟩ := q true; exact ih t' μ' a (by simpa [ex, h] using b) (by simp at hj ⊢; omega)
        | pr h => obtain ⟨t', μ', a, b, c⟩ := q true; exact ih t' μ' a (by simpa [ex, h] using b) (by simp at hj ⊢; omega)
        | r0 h => obtain ⟨t', μ', a, b, c⟩ := q true; exact ih t' μ' a (by simpa [ex, h] using b) (by simp at hj ⊢; omega)
        | @br _ _ _ c0 h => obtain ⟨t', μ', a, b, c⟩ := q c0; exact ih t' μ' a (by simpa [ex, h] using b) (by simp at hj ⊢; omega)
        | @b0 _ _ c0 _ h => obtain ⟨t', μ', a, b, c⟩ := q c0; exact ih t' μ' a (by simpa [ex, h] using b) (by simp at hj ⊢; omega)
/-- 맴도는 자리에서는 `S` 가 없다. -/
theorem S.ringP {P c k j m z t μ} (h : S g c k j m z) (R : RingP g P) (ht : P t μ) (hc : Clean g k t) (hj : μ ≤ j) : False := by
  obtain ⟨b, a, _⟩ := h.a; exact Wall.ring R a t μ ht hc hj
theorem S.ring {L : List (Ctl × Nat)} {c k j m z t μ} (h : S g c k j m z) (R : RingP g fun t μ => (t, μ) ∈ L) (ht : (t, μ) ∈ L) (hc : Clean g k t) (hj : μ ≤ j) : False := h.ringP R ht hc hj

/-! ### 값을 차례로 다루기 -/

/-- 값 n 개를 차례로 다루는 동안 느는 양의 합 -/
inductive Wk (g : List (List Char)) : Nat → Ctl → Int → Prop where
  | z {k} : Wk g 0 k 0
  | s {n c k m z t} : S g c k 0 m z → Wk g n z t → Wk g (n+1) k (m + t)

open Classical in
/-- k 에서 다음 값을 다루기 시작할 때 더 늘 수 있는 양 (G 까지만 센다) -/
noncomputable def fut (g : List (List Char)) (k : Ctl) : Nat → Int
  | 0 => 0
  | G+1 => if ∃ n t, Wk g n k t ∧ (G : Int) + 1 ≤ t then G + 1 else fut g k G
open Classical in
noncomputable def pot (g : List (List Char)) (G : Nat) (x : Pt) : Int := if h : ∃ p : Int × Ctl, Slot g x p.1 p.2 then h.choose.1 + fut g h.choose.2 G + 1 else 0
theorem fut_rng (k) : ∀ G : Nat, 0 ≤ fut g k G ∧ fut g k G ≤ G
  | 0 => ⟨Int.le_refl _, Int.le_refl _⟩
  | G+1 => by have := fut_rng k G; unfold fut; split <;> omega
theorem fut_ex (k) : ∀ G : Nat, ∃ n t, Wk g n k t ∧ fut g k G ≤ t
  | 0 => ⟨0, 0, .z, Int.le_refl _⟩
  | G+1 => by
    unfold fut; split
    · assumption
    · exact fut_ex k G
theorem fut_le {k n t} (h : Wk g n k t) : ∀ G : Nat, t ≤ G → t ≤ fut g k G
  | 0, h' => h'
  | G+1, h' => by
    unfold fut; split
    · exact h'
    · rename_i hn
      exact fut_le h G (by have : ¬ (G : Int) + 1 ≤ t := fun q => hn ⟨n, t, h, q⟩; omega)
theorem pot_eq {G x m z} (h : Slot g x m z) : pot g G x = m + fut g z G + 1 := by
  unfold pot
  have hx : ∃ p : Int × Ctl, Slot g x p.1 p.2 := ⟨(m, z), h⟩
  rw [dif_pos hx]
  obtain ⟨a, b⟩ := hx.choose_spec.det h
  rw [a, b]

/-- 차례로 다루는 동안 느는 양의 합이 늘 G 이하이면 `Room` 이다. -/
theorem room_of_walk {G : Nat} (h : ∀ n k t, Reach g k → Wk g n k t → t ≤ G) : Room g (G + 1) (pot g G) := by
  -- 시작하는 자리에서는 `pot` 이 `fut` + 1 이하이다
  have key : ∀ {b k c}, Reach g k → Alive g ⟨b, k, 0, c⟩ → pot g G ⟨b, k, 0, c⟩ ≤ fut g k G + 1 := by
    intro b k c hr ha
    obtain ⟨m, z, hs⟩ := ha.slot
    rw [pot_eq hs]
    obtain ⟨n, t, h1, h2⟩ := fut_ex (g := g) z G
    have w := Wk.s ⟨hr, b, ha, hs⟩ h1
    have := fut_le w G (h _ _ _ hr w); omega
  constructor
  · intro x hv ha
    obtain ⟨m, z, hs⟩ := ha.slot
    have := hs.rem.lo; have f1 := fut_rng (g := g) z G
    refine ⟨by rw [pot_eq hs]; omega, fun hj => ?_⟩
    obtain ⟨b, k, j, c⟩ := x
    simp only at hj; subst hj
    have h1 : pot g G ⟨b, k, 0, c⟩ ≤ fut g k G + 1 := key hv.reach ha
    have := fut_rng (g := g) k G; show pot g G ⟨b, k, 0, c⟩ ≤ G + 1; omega
  · intro x y u hv s ha
    obtain ⟨m, z, hm⟩ := ha.slot
    rcases s.ke with ⟨a, b⟩ | ⟨a, b, _⟩
    · rw [pot_eq hm, pot_eq (.s s a b hm)]; omega
    · rw [pot_eq (.e s a)]
      have hr := s.reach hv.reach
      obtain ⟨b', k, j, c⟩ := y
      simp only at b hr; subst b
      have := key hr ha; simp only; omega

end Aheui.Wall
