import NoRoom
/-! # `ㅃ` 을 지나 나가는 길이 둘 이하이면 풀이가 없다
  맨 앞의 값이 바뀌지 않는 동안 `ㅊ` 은 늘 같은 쪽으로 나간다. 그래서 움직임은 자리와 여벌 수만으로 정해진다(`ke`).
  그동안 같은 자리에 돌아왔는데 여벌이 줄지 않았으면 영원히 돈다(`loop`). 그러니 `ㅃ` 의 같은 출구를 다시 지나려면 여벌이 줄어 있어야 한다.
  출구가 둘뿐이면 값 하나를 다루는 동안 서로 다른 값의 수가 늘지 않는다(`flat`). 딱 한 가지 예외는 `ㅃ` 과 `타` 만 되풀이하는 바퀴인데, 거기서는 글자가 지나가지 못한다(`trap`). -/
namespace Aheui.Wall
variable {g : List (List Char)}

/-- 명령 하나를 지나도 맨 앞의 값이 그대로일 때의 다음 자리와 여벌 수. 맨 앞의 값이 바뀌면 none 이다. -/
def ke (g : List (List Char)) (c : Bool) (k : Ctl) (j : Nat) : Option (Ctl × Nat) :=
  match fetch g k with
  | .nop | .readChr | .sel _ => some (next g k true, j)
  | .dup => some (next g k true, j+1)
  | .pop | .printChr => if j = 0 then none else some (next g k true, j-1)
  | .br => if j = 0 then none else some (next g k c, j-1)
  | .sub => if j < 2 then none else some (next g k true, j-2)
  | _ => none

theorem ke_mono {c k j j' k1 j1} (h : ke g c k j = some (k1, j1)) (hj : j ≤ j') : ∃ j1', ke g c k j' = some (k1, j1') ∧ j1 ≤ j1' := by
  unfold ke at h ⊢
  cases e : fetch g k <;> simp only [e] at h ⊢
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, rfl, by omega⟩)
    | (split at h
       · cases h
       · cases h; rw [if_neg (by omega)]; exact ⟨_, rfl, by omega⟩)

/-- 맨 앞의 값이 바뀔 때까지 n 걸음이다. -/
inductive Fin (g : List (List Char)) (c : Bool) : Nat → Ctl → Nat → Prop where
  | z {k j} : ke g c k j = none → Fin g c 0 k j
  | s {n k j k1 j1} : ke g c k j = some (k1, j1) → Fin g c n k1 j1 → Fin g c (n+1) k j
/-- 맨 앞의 값이 그대로인 채 n 걸음을 간다. -/
inductive Kp (g : List (List Char)) (c : Bool) : Nat → Ctl → Nat → Ctl → Nat → Prop where
  | z {k j} : Kp g c 0 k j k j
  | s {n k j k1 j1 k2 j2} : Kp g c n k j k1 j1 → ke g c k1 j1 = some (k2, j2) → Kp g c (n+1) k j k2 j2

theorem Fin.det {c n n' k j} (h : Fin g c n k j) (h' : Fin g c n' k j) : n = n' := by
  induction h generalizing n' with
  | z h => cases h' with
    | z => rfl
    | s h1 => rw [h] at h1; cases h1
  | s h _ ih => cases h' with
    | z h1 => rw [h] at h1; cases h1
    | s h1 h2 => rw [h] at h1; cases h1; rw [ih h2]
/-- 여벌이 많으면 더 오래간다. -/
theorem Fin.mono {c n k j j'} (h : Fin g c n k j) (hj : j ≤ j') : ∀ n', Fin g c n' k j' → n ≤ n' := by
  induction h generalizing j' with
  | z => intro n' _; exact Nat.zero_le _
  | s h _ ih =>
    intro n' h'
    obtain ⟨j1', a, b⟩ := ke_mono h hj
    cases h' with
    | z h1 => rw [a] at h1; cases h1
    | s h1 h2 => rw [a] at h1; cases h1; exact Nat.succ_le_succ (ih b _ h2)
theorem Kp.fin {c n k j k1 j1 m} (h : Kp g c n k j k1 j1) (hf : Fin g c m k1 j1) : Fin g c (n+m) k j := by
  induction h generalizing m with
  | z => rw [Nat.zero_add]; exact hf
  | s _ h ih => rw [show ∀ a, a + 1 + m = a + (m+1) from fun a => by omega]; exact ih (.s h hf)
/-- **같은 자리에 돌아왔는데 여벌이 줄지 않았으면 끝나지 않는다.** -/
theorem loop {c n k j j' m} (h : Kp g c (n+1) k j k j') (hj : j ≤ j') (hf : Fin g c m k j') : False := by
  obtain ⟨m0, h0⟩ : ∃ m0, Fin g c m0 k j := ⟨_, h.fin hf⟩
  have := h0.det (h.fin hf)
  have := h0.mono hj _ hf; omega

/-- 맨 앞의 값을 다루는 동안 서로 다른 값의 수가 느는 양 -/
inductive Rem (g : List (List Char)) : Pt → Int → Prop where
  | e {x y u} : Sl g x y u → ke g x.c x.k x.j = none → Rem g x u
  | s {x y u m} : Sl g x y u → ke g x.c x.k x.j = some (y.k, y.j) → y.c = x.c → Rem g y m → Rem g x (u + m)

/-- 한 걸음은 맨 앞의 값이 그대로이거나 바뀐다. 바뀌면 여벌은 없고, 그 값에서 느는 양은 많아야 0 이다. -/
theorem Sl.ke {x y u} (h : Sl g x y u) : (ke g x.c x.k x.j = some (y.k, y.j) ∧ y.c = x.c) ∨ (Wall.ke g x.c x.k x.j = none ∧ y.j = 0 ∧ x.j ≤ 1 ∧ (u = -1 ∧ x.j = 0 ∨ u = 0 ∧ x.j = 1)) := by
  cases h with
  | st h => left; rcases h with h | h | h <;> simp [Wall.ke, h]
  | du h => left; simp [Wall.ke, h]
  | po h => left; simp [Wall.ke, h]
  | br h => left; simp [Wall.ke, h]
  | pr h => left; simp [Wall.ke, h]
  | a2 h => left; simp [Wall.ke, h]
  | p0 h => right; simp [Wall.ke, h]
  | b0 h => right; simp [Wall.ke, h]
  | r0 h => right; simp [Wall.ke, h]
  | a1 h => right; simp [Wall.ke, h]
  | a0 h => right; simp [Wall.ke, h]
/-- 맨 앞의 값이 그대로인 걸음은 한 가지뿐이다. -/
theorem Sl.det {x y y' u u'} (h : Sl g x y u) (h' : Sl g x y' u') (hk : Wall.ke g x.c x.k x.j ≠ none) : y = y' ∧ u = u' := by
  have a := h.ke; have b := h'.ke
  have ka := a.resolve_right fun h => hk h.1
  have kb := b.resolve_right fun h => hk h.1
  have e := ka.1.symm.trans kb.1
  rw [Option.some.injEq, Prod.mk.injEq] at e
  have bb : y.b = y'.b ∧ u = u' := by
    cases h <;> cases h' <;> simp_all [Wall.ke]
  obtain ⟨yb, yk, yj, yc⟩ := y; obtain ⟨zb, zk, zj, zc⟩ := y'
  simp only at *
  exact ⟨by rw [e.1, e.2, bb.1, ka.2, kb.2], bb.2⟩
theorem Alive.keep {x y u} (h : Alive g x) (s : Sl g x y u) (hk : Wall.ke g x.c x.k x.j ≠ none) : Alive g y := by
  cases h with
  | here h _ => exact absurd (by simp [Wall.ke, h]) hk
  | go s' h => rw [(s.det s' hk).1]; exact h
theorem Alive.rem {x} (h : Alive g x) : ∃ m, Rem g x m := by
  induction h with
  | here h _ => exact ⟨_, .e (.a0 h (c' := true)) (by simp [Wall.ke, h])⟩
  | go s _ ih =>
    rcases s.ke with ⟨a, b⟩ | ⟨a, _⟩
    · obtain ⟨m, hm⟩ := ih; exact ⟨_, .s s a b hm⟩
    · exact ⟨_, .e s a⟩
theorem Rem.fin {x m} (h : Rem g x m) : ∃ n, Fin g x.c n x.k x.j := by
  induction h with
  | e _ h => exact ⟨0, .z h⟩
  | s _ h e _ ih => obtain ⟨n, hn⟩ := ih; rw [e] at hn; exact ⟨n+1, .s h hn⟩
theorem Rem.lo {x m} (h : Rem g x m) : -1 ≤ m := by
  induction h with
  | e s h => rcases s.ke with ⟨a, _⟩ | ⟨_, _, _, h⟩; rw [h] at a; cases a; omega
  | @s x y u m s h _ _ ih =>
    have : 0 ≤ u := by
      cases s <;> first | omega | (exfalso; simp_all [Wall.ke])
    omega
theorem Rem.det {x m m'} (h : Rem g x m) (h' : Rem g x m') : m = m' := by
  induction h generalizing m' with
  | e s h => cases h' with
    | e s' _ =>
      rcases s.ke with ⟨a, _⟩ | ⟨_, _, _, q⟩
      · rw [h] at a; cases a
      rcases s'.ke with ⟨a, _⟩ | ⟨_, _, _, q'⟩
      · rw [h] at a; cases a
      omega
    | s _ h1 => rw [h] at h1; cases h1
  | s s h _ _ ih => cases h' with
    | e _ h1 => rw [h] at h1; cases h1
    | s s' _ _ h2 =>
      obtain ⟨rfl, rfl⟩ := s.det s' (by rw [h]; exact fun h => nomatch h)
      rw [ih h2]

open Classical in
/-- 맨 앞의 값을 다루는 동안 더 늘 수 있는 양 + 1 -/
noncomputable def rem1 (g : List (List Char)) (x : Pt) : Int := if h : ∃ m, Rem g x m then h.choose + 1 else 0
theorem rem1_eq {x m} (h : Rem g x m) : rem1 g x = m + 1 := by
  unfold rem1; rw [dif_pos ⟨m, h⟩, (Exists.choose_spec (⟨m, h⟩ : ∃ m, Rem g x m)).det h]

/-- **값 하나를 다루는 동안 서로 다른 값의 수가 늘지 않으면** `Room` 이다. -/
theorem room_of_flat (h : ∀ b k c m, Reach g k → Alive g ⟨b, k, 0, c⟩ → Rem g ⟨b, k, 0, c⟩ m → m ≤ 0) : Room g 1 (rem1 g) where
  rs x hv ha := by
    obtain ⟨m, hm⟩ := ha.rem
    rw [rem1_eq hm]; have := hm.lo
    refine ⟨by omega, fun hj => ?_⟩
    obtain ⟨b, k, j, c⟩ := x
    simp only at hj; subst hj
    have := h _ _ _ _ hv.reach ha hm; omega
  go x y u hv s ha := by
    obtain ⟨m, hm⟩ := ha.rem
    rw [rem1_eq hm]
    rcases s.ke with ⟨a, b⟩ | ⟨a, b, _⟩
    · rw [rem1_eq (.s s a b hm)]; omega
    · rw [rem1_eq (.e s a)]
      have hr := s.reach hv.reach
      obtain ⟨b', k, j, c⟩ := y
      simp only at b hr; subst b
      have := h _ _ _ _ hr ha hm; omega

/-! ### 출구가 둘일 때 -/

/-- 아무 일도 하지 않는 명령 -/
def Idle (g : List (List Char)) (k : Ctl) : Prop := fetch g k = .nop ∨ fetch g k = .readChr ∨ fetch g k = .sel 21
/-- 아무 일도 하지 않는 글자만 지난다. -/
inductive Clean (g : List (List Char)) : Ctl → Ctl → Prop where
  | z {k} : Clean g k k
  | s {k z} : Idle g k → Clean g (next g k true) z → Clean g k z
theorem Clean.snoc {k z} (h : Clean g k z) (hz : Idle g z) : Clean g k (next g z true) := by
  induction h with
  | z => exact .s hz .z
  | s a _ ih => exact .s a (ih hz)
theorem Sl.idle {x y u} (h : Sl g x y u) (hi : Idle g x.k) : y = ⟨x.b, next g x.k true, x.j, x.c⟩ := by
  cases h <;> first | rfl | (exfalso; simp_all [Idle])

/-- `ㅃ` 과 `타` 만 되풀이하는 바퀴에서는 서로 다른 두 값이 만나지 못한다. -/
theorem trap {d o k : Ctl} (h1 : Clean g d o) (ho : fetch g o = .sub) (h2 : Clean g (next g o true) k) (hk : fetch g k = .dup) (hd : next g k true = d) {y} (hy : Alive g y)
    (h : Clean g y.k o ∧ y.j = 1 ∨ Clean g y.k k ∧ y.j = 0) : False := by
  induction hy with
  | @here b k' c h' _ =>
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · cases h
    · cases h with
      | z => rw [hk] at h'; cases h'
      | s i _ => simp only [Idle, h'] at i; simp at i
  | @go x y u s _ ih =>
    rcases h with ⟨h, hj⟩ | ⟨h, hj⟩
    · cases h with
      | s i h => exact ih (.inl (by rw [s.idle i]; exact ⟨h, hj⟩))
      | z =>
        refine ih (.inr ?_)
        cases s <;> simp_all
    · cases h with
      | s i h => exact ih (.inr (by rw [s.idle i]; exact ⟨h, hj⟩))
      | z =>
        refine ih (.inl ?_)
        cases s <;> simp_all

/-- 값 하나를 다루기 시작한 뒤 여벌 j 개로 k 에 왔다. -/
structure At (g : List (List Char)) (c : Bool) (d : Ctl) (i : Nat) (k : Ctl) (j : Nat) : Prop where
  p : ∃ n, Kp g c n d i k j

variable {a b' : Ctl}

/-- `ㅃ` 을 지나 나가는 길이 a 와 b' 둘뿐이다. 글자가 지나갈 수 있는 자리에서만 따진다. -/
def Two (g : List (List Char)) (a b' : Ctl) : Prop := ∀ k, Reach g k → fetch g k = .dup → (∃ b j c, Alive g ⟨b, next g k true, j, c⟩) → next g k true = a ∨ next g k true = b'

theorem At.go {c d i k j k1 j1} (h : At g c d i k j) (e : ke g c k j = some (k1, j1)) : At g c d i k1 j1 := by
  obtain ⟨n, h⟩ := h.p; exact ⟨n+1, .s h e⟩
/-- 출구 d 를 여벌이 줄지 않은 채 다시 지날 수 없다. -/
theorem At.no {c d i k j j1 b m} (h : At g c d i k j) (e : ke g c k j = some (d, j1)) (hj : i ≤ j1) (hr : Rem g ⟨b, d, j1, c⟩ m) : False := by
  obtain ⟨n, h⟩ := h.p; obtain ⟨_, hf⟩ := hr.fin; exact loop (.s h e) hj hf

/-- 한 걸음의 갈래. `rem` 은 거기서 더 느는 양이다. -/
theorem Rem.cases' {x m} (h : Rem g x m) (ha : Alive g x) (hr : Reach g x.k) :
    (m = -1 ∧ x.j = 0) ∨ (m = 0 ∧ x.j = 1) ∨ ∃ y u m', m = u + m' ∧ Sl g x y u ∧ ke g x.c x.k x.j = some (y.k, y.j) ∧ y.c = x.c ∧ Rem g y m' ∧ Alive g y ∧ Reach g y.k ∧
      (Idle g x.k ∧ y.k = next g x.k true ∧ y.j = x.j ∧ u = 0 ∨ fetch g x.k = .dup ∧ y.k = next g x.k true ∧ y.j = x.j + 1 ∧ u = 0 ∨ y.j + 1 = x.j ∧ u = 0 ∨ fetch g x.k = .sub ∧ y.k = next g x.k true ∧ y.j + 2 = x.j ∧ u = 1) := by
  cases h with
  | e s h =>
    rcases s.ke with ⟨a, _⟩ | ⟨_, _, _, q⟩
    · rw [h] at a; cases a
    · rcases q with ⟨rfl, q⟩ | ⟨rfl, q⟩
      · exact .inl ⟨rfl, q⟩
      · exact .inr (.inl ⟨rfl, q⟩)
  | @s _ y u m' s h e hm =>
    refine .inr (.inr ⟨y, u, m', rfl, s, h, e, hm, ha.keep s (by rw [h]; exact fun h => nomatch h), s.reach hr, ?_⟩)
    cases s with
    | st h' => exact .inl ⟨h', rfl, rfl, rfl⟩
    | du h' => exact .inr (.inl ⟨h', rfl, rfl, rfl⟩)
    | a2 h' => exact .inr (.inr (.inr ⟨h', rfl, rfl, rfl⟩))
    | po h => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | br h => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | pr h => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | p0 h' => simp [Wall.ke, h'] at h
    | b0 h' => simp [Wall.ke, h'] at h
    | r0 h' => simp [Wall.ke, h'] at h
    | a1 h' => simp [Wall.ke, h'] at h
    | a0 h' => simp [Wall.ke, h'] at h

/-- 두 출구를 모두 여벌 하나로 지났으면 더 늘지 않는다. -/
theorem done2 (T : Two g a b') {c} : ∀ n {x : Pt} {m}, Fin g x.c n x.k x.j → x.c = c → Rem g x m → Alive g x → Reach g x.k → x.j ≤ 1 → At g c a 1 x.k x.j → At g c b' 1 x.k x.j → m ≤ 0 := by
  intro n; induction n with
  | zero =>
    intro x m hf _ hm ha hr hj _ _
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', _, _, e, _⟩
    · omega
    · omega
    · cases hf with | z h => rw [e] at h; cases h
  | succ n ih =>
    intro x m hf hc hm ha hr hj A B
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', h, s, e, hyc, hm', ha', hr', q⟩
    · omega
    · omega
    have hf' : Fin g y.c n y.k y.j := by
      cases hf with | s h1 h2 => rw [e] at h1; cases h1; rw [hyc]; exact h2
    have e' : ke g c x.k x.j = some (y.k, y.j) := hc ▸ e
    have A' := A.go e'; have B' := B.go e'
    rcases q with ⟨_, _, q, hu⟩ | ⟨hd, hk, q, hu⟩ | ⟨q, hu⟩ | ⟨_, _, q, hu⟩
    · have := ih hf' (hyc.trans hc) hm' ha' hr' (by omega) A' B'; omega
    · exfalso
      obtain ⟨yb, yk, yj, yc⟩ := y
      simp only at *
      have hyc := hyc.trans hc; subst hyc
      rcases T _ hr hd ⟨yb, yj, yc, by rw [← hk]; exact ha'⟩ with h | h
      · rw [← hk] at h; subst h; exact A.no e' (by omega) hm'
      · rw [← hk] at h; subst h; exact B.no e' (by omega) hm'
    · have := ih hf' (hyc.trans hc) hm' ha' hr' (by omega) A' B'; omega
    · omega

/-- 되풀이의 준비: 맨 앞의 값이 바뀌지 않는 걸음을 다음 상태로 옮긴다. -/
theorem fin_next {c n} {x y : Pt} (hf : Fin g x.c (n+1) x.k x.j) (hc : x.c = c) (e : ke g x.c x.k x.j = some (y.k, y.j)) (hyc : y.c = x.c) : Fin g y.c n y.k y.j ∧ ke g c x.k x.j = some (y.k, y.j) ∧ y.c = c := by
  refine ⟨?_, hc ▸ e, hyc.trans hc⟩
  cases hf with | s h1 h2 => rw [e] at h1; cases h1; rw [hyc]; exact h2
theorem fin_zero {x y : Pt} (hf : Fin g x.c 0 x.k x.j) (e : ke g x.c x.k x.j = some (y.k, y.j)) : False := by
  cases hf with | z h => rw [e] at h; cases h
/-- 출구 d 로 나간 바로 그때 -/
theorem At.new {c} {y : Pt} : At g c y.k y.j y.k y.j := ⟨0, .z⟩

/-- `ㅃ` 두 번 뒤 바로 `타` 를 지났으면 (o), 다음에 자유로운 글자나 상수를 하나 잃는다. -/
theorem tail0 (T : Two g a b') {c o} (h1 : Clean g b' o) (ho : fetch g o = .sub) : ∀ n {x : Pt} {m}, Fin g x.c n x.k x.j → x.c = c → Rem g x m → Alive g x → Reach g x.k → x.j = 0 → At g c a 1 x.k x.j → Clean g (next g o true) x.k → m ≤ -1 := by
  intro n; induction n with
  | zero =>
    intro x m hf _ hm ha hr hj _ _
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', _, _, e, _⟩
    · omega
    · omega
    · exact (fin_zero hf e).elim
  | succ n ih =>
    intro x m hf hc hm ha hr hj A C
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', h, s, e, hyc, hm', ha', hr', q⟩
    · omega
    · omega
    obtain ⟨hf', e', hyc'⟩ := fin_next hf hc e hyc
    rcases q with ⟨hi, hk, q, hu⟩ | ⟨hd, hk, q, hu⟩ | ⟨q, hu⟩ | ⟨_, _, q, hu⟩
    · have := ih hf' hyc' hm' ha' hr' (by omega) (A.go e') (by rw [hk]; exact C.snoc hi); omega
    · exfalso
      obtain ⟨yb, yk, yj, yc⟩ := y
      simp only at *
      subst hyc'
      rcases T _ hr hd ⟨yb, yj, yc, by rw [← hk]; exact ha'⟩ with h | h
      · rw [← hk] at h; subst h; exact A.no e' (by omega) hm'
      · exact trap h1 ho C hd h ha' (.inl ⟨by rw [hk, h]; exact h1, by show yj = 1; omega⟩)
    · omega
    · omega

/-- a 를 여벌 하나로, b' 을 여벌 둘로 지났으면 더 늘지 않는다. -/
theorem half2 (T : Two g a b') {c} : ∀ n {x : Pt} {m}, Fin g x.c n x.k x.j → x.c = c → Rem g x m → Alive g x → Reach g x.k → x.j ≤ 2 → At g c a 1 x.k x.j → At g c b' 2 x.k x.j → (x.j = 2 → Clean g b' x.k) → m ≤ 0 := by
  intro n; induction n with
  | zero =>
    intro x m hf _ hm ha hr hj _ _ _
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', _, _, e, _⟩
    · omega
    · omega
    · exact (fin_zero hf e).elim
  | succ n ih =>
    intro x m hf hc hm ha hr hj A B C
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', h, s, e, hyc, hm', ha', hr', q⟩
    · omega
    · omega
    obtain ⟨hf', e', hyc'⟩ := fin_next hf hc e hyc
    rcases q with ⟨hi, hk, q, hu⟩ | ⟨hd, hk, q, hu⟩ | ⟨q, hu⟩ | ⟨ho, hk, q, hu⟩
    · have := ih hf' hyc' hm' ha' hr' (by omega) (A.go e') (B.go e') (fun h => by rw [hk]; exact (C (by omega)).snoc hi); omega
    · have A' := A.go e'
      by_cases hj0 : x.j = 0
      · rcases T _ hr hd ⟨y.b, y.j, y.c, by rw [← hk]; exact ha'⟩ with h | h
        · exfalso
          obtain ⟨yb, yk, yj, yc⟩ := y
          simp only at *
          subst hyc'; rw [← hk] at h; subst h; exact A.no e' (by omega) hm'
        · have hy : y.k = b' := hk.trans h
          have B' : At g c b' 1 y.k y.j := by have := At.new (g := g) (c := c) (y := y); rw [show y.j = 1 by omega, hy] at this ⊢; exact this
          have := done2 T n hf' hyc' hm' ha' hr' (by omega) A' B'; omega
      · exfalso
        obtain ⟨yb, yk, yj, yc⟩ := y
        simp only at *
        subst hyc'
        rcases T _ hr hd ⟨yb, yj, yc, by rw [← hk]; exact ha'⟩ with h | h
        · rw [← hk] at h; subst h; exact A.no e' (by omega) hm'
        · rw [← hk] at h; subst h; exact B.no e' (by omega) hm'
    · have := ih hf' hyc' hm' ha' hr' (by omega) (A.go e') (B.go e') (fun h => by omega); omega
    · have := tail0 T (C (by omega)) ho n hf' hyc' hm' ha' hr' (by omega) (A.go e') (by rw [hk]; exact .z); omega

/-- a 만 여벌 하나로 지났으면 더 늘지 않는다. -/
theorem one2 (T : Two g a b') {c} : ∀ n {x : Pt} {m}, Fin g x.c n x.k x.j → x.c = c → Rem g x m → Alive g x → Reach g x.k → x.j ≤ 1 → At g c a 1 x.k x.j → m ≤ 0 := by
  intro n; induction n with
  | zero =>
    intro x m hf _ hm ha hr hj _
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', _, _, e, _⟩
    · omega
    · omega
    · exact (fin_zero hf e).elim
  | succ n ih =>
    intro x m hf hc hm ha hr hj A
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', h, s, e, hyc, hm', ha', hr', q⟩
    · omega
    · omega
    obtain ⟨hf', e', hyc'⟩ := fin_next hf hc e hyc
    have A' := A.go e'
    rcases q with ⟨hi, hk, q, hu⟩ | ⟨hd, hk, q, hu⟩ | ⟨q, hu⟩ | ⟨ho, hk, q, hu⟩
    · have := ih hf' hyc' hm' ha' hr' (by omega) A'; omega
    · rcases T _ hr hd ⟨y.b, y.j, y.c, by rw [← hk]; exact ha'⟩ with h | h
      · exfalso
        obtain ⟨yb, yk, yj, yc⟩ := y
        simp only at *
        subst hyc'; rw [← hk] at h; subst h; exact A.no e' (by omega) hm'
      · have hy : y.k = b' := hk.trans h
        have B' : ∀ i, y.j = i → At g c b' i y.k y.j := fun i hi => by have := At.new (g := g) (c := c) (y := y); rw [hi, hy] at this ⊢; exact this
        by_cases hj0 : x.j = 0
        · have := done2 T n hf' hyc' hm' ha' hr' (by omega) A' (B' 1 (by omega)); omega
        · have := half2 T n hf' hyc' hm' ha' hr' (by omega) A' (B' 2 (by omega)) (fun _ => by rw [hy]; exact .z); omega
    · have := ih hf' hyc' hm' ha' hr' (by omega) A'; omega
    · omega

/-- 값 하나를 다루는 동안 서로 다른 값의 수는 늘지 않는다. -/
theorem flat2 (T : Two g a b') : ∀ n {x : Pt} {m}, Fin g x.c n x.k x.j → Rem g x m → Alive g x → Reach g x.k → x.j = 0 → m ≤ 0 := by
  intro n; induction n with
  | zero =>
    intro x m hf hm ha hr hj
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', _, _, e, _⟩
    · omega
    · omega
    · exact (fin_zero hf e).elim
  | succ n ih =>
    intro x m hf hm ha hr hj
    rcases hm.cases' ha hr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨y, u, m', h, s, e, hyc, hm', ha', hr', q⟩
    · omega
    · omega
    obtain ⟨hf', e', hyc'⟩ := fin_next hf rfl e hyc
    rcases q with ⟨hi, hk, q, hu⟩ | ⟨hd, hk, q, hu⟩ | ⟨q, hu⟩ | ⟨ho, hk, q, hu⟩
    · have := ih hf' hm' ha' hr' (by omega); omega
    · have B' : ∀ d, y.k = d → At g y.c d 1 y.k y.j := fun d hd => by have := At.new (g := g) (c := y.c) (y := y); rw [show y.j = 1 by omega, hd] at this ⊢; exact this
      rcases T _ hr hd ⟨y.b, y.j, y.c, by rw [← hk]; exact ha'⟩ with h | h
      · have := one2 T n hf' rfl hm' ha' hr' (by omega) (B' _ (hk.trans h)); omega
      · have T' : Two g b' a := fun k h1 h2 h3 => (T k h1 h2 h3).symm
        have := one2 T' n hf' rfl hm' ha' hr' (by omega) (B' _ (hk.trans h)); omega
    · omega
    · omega

variable {src : List Char}

/-- **산술이 `타` 뿐이고 `ㅃ` 을 지나 나가는 길이 둘 이하이면 풀이가 없다.** `ㅊ` 의 수와 모음, 배치에 조건이 없고, 한글은 2^20 자까지 된다. -/
theorem no_two (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (T : Two (rows src) a b') : False :=
  no_room h hc hok (room_of_flat fun b k c m hr ha hm => by obtain ⟨n, hn⟩ := hm.fin; exact flat2 T n hn hm ha hr rfl) (by decide)

/-- `ㅃ` 의 모음에 방향이 있고 `ㅃ` 이 한 칸이면 나가는 길은 하나이다. -/
theorem no_dup_dir (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) {r c ch d s} (h1 : ∀ k, fetch (rows src) k = .dup → k.r = r ∧ k.c = c)
    (hch : cellAt (rows src) r c = some ch) (hF : ∀ d' s', turn ch d' s' = (d, s)) : False := by
  refine no_two (a := next (rows src) ⟨r, c, d, s⟩ true) (b' := next (rows src) ⟨r, c, d, s⟩ true) h hc hok fun k _ hk _ => .inl ?_
  obtain ⟨rfl, rfl⟩ := h1 k hk
  unfold next; simp only [hch, hF]

end Aheui.Wall
#print axioms Aheui.Wall.no_two
#print axioms Aheui.Wall.no_dup_dir
