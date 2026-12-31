import Wall
/-! # 칸막이가 모자라면 두 글자를 찍지 못한다
  자유로운 글자는 상수 하나를 없애야 맨 앞을 지난다. 그러니 큐의 어느 토막에 자유로운 글자가 상수보다 많으면 맨 앞은 그 토막을 다 지날 수 없다(`ph2`).
  서로 다른 값의 수가 읽은 글자 수를 B 보다 많이 넘지 않으면, 자유로운 글자가 많은 입력을 다 읽었을 때 큐가 그런 토막이다(`ph1`). -/
namespace Aheui.Wall
variable {W : Fam} {g : List (List Char)} {F : Fx} {k : Ctl} {j i0 : Nat} {L : List Da} {P : List Char}

theorem mag_le {d : Da} : ∀ {L : List Da}, d ∈ L → d.mag ≤ Ps L := by
  intro L; induction L with
  | nil => intro h; cases h
  | cons a L ih =>
    intro h; simp only [Ps]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- `ㅊ` 이 자유로운 글자를 볼 때 0 이 될 수 있으면, 그 글자를 0 이 되지 않는 값으로 정한다. 그러려면 상수가 48 넘게 쌓여 있어야 한다. -/
theorem burn (I : Inv W F j L i0) (R : Runs W g F k j L i0 P) {i p c r} (hL : L = .fr i p c :: r) {y e} (h0 : (Da.fr i p c).val W y e = 0) :
    ∃ F' d, Inv W F' j (.con d :: r) i0 ∧ Runs W g F' k j (.con d :: r) i0 P ∧ d.natAbs = 1 ∧ 48 ≤ c.natAbs := by
  have hi := (I.al i).1 (by rw [hL]; simp [ids, Da.id])
  have hp := I.sg i p c (by rw [hL]; exact List.mem_cons_self ..)
  have nd := I.nd; rw [hL, ids_cons, show (Da.fr i p c).id = [i] from rfl, List.singleton_append, List.nodup_cons] at nd
  have hv := W.free hi.1
  rw [fr_val hi.1] at h0
  refine ⟨fun x => if x = i then some (!y i) else F x, p * (W.v i + bit (!y i)) + c, ⟨fun h => (by cases h), fun x q d h => ?_, ?_, fun x => ?_, fun x h => ?_, fun x h => ?_⟩, fun z hz b => ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 h with h | h
    · cases h
    · exact I.sg x q d (by rw [hL]; exact List.mem_cons_of_mem _ h)
  · rw [ids_cons]; exact nd.2
  · rw [ids_cons, show (Da.con _).id = [] from rfl, List.nil_append]
    have := I.al x; rw [hL, ids_cons, show (Da.fr i p c).id = [i] from rfl, List.singleton_append, List.mem_cons] at this
    show _ ↔ _ ∧ _ ∧ (if x = i then _ else _) = none
    by_cases h : x = i
    · subst h; rw [if_pos rfl]; exact ⟨fun h => absurd h nd.1, fun h => (by cases h.2.2)⟩
    · rw [if_neg h, ← this]; exact ⟨.inr, fun h' => h'.resolve_left h⟩
  · by_cases h' : x = i
    · rw [h']; exact hi.2.1
    · simp only [if_neg h'] at h; exact I.fx x h
  · rcases List.mem_cons.1 h with h | h
    · cases h
    · exact I.lt x (by rw [hL]; exact List.mem_cons_of_mem _ h)
  · have hzi : z i = !y i := hz i _ (if_pos rfl)
    have hzF : U F z := fun x b h => hz x b (by
      show (if x = i then _ else _) = _
      rw [if_neg (fun e => by rw [e, hi.2.2] at h; cases h)]; exact h)
    have := R z hzF b
    rw [hL] at this
    have ev : (Da.fr i p c).val W z b = (Da.con (p * (W.v i + bit (!y i)) + c)).val W z b := by rw [fr_val hi.1, hzi]; rfl
    simp only [Qv, List.map_cons, ev] at this ⊢; exact this
  · cases h : y i <;> rw [h] at h0 <;> simp only [bit, Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true] at h0 ⊢ <;> rcases hp with rfl | rfl <;> omega
  · have := bit_rng (y i); rcases hp with rfl | rfl <;> omega

/-- 명령 하나를 자리만 보면 `Sl` 이다. -/
theorem Tr.abs {f q L' j' i' b} (t : Tr W (fetch g k) L j i0 f q L' j' i') (hL : L ≠ []) :
    (∃ u, Sl g ⟨b, k, j, hc L⟩ ⟨b + q.length, next g k f, j', hc L'⟩ u ∧ (L'.length : Int) + i0 = L.length + i' + u) ∨ (L' = L ∧ L.length ≤ 1 ∧ j' = 0 ∧ i' = i0 ∧ q = []) := by
  have app : ∀ {a : Da} {r l}, hc ((a :: r) ++ l) = hc (a :: r) := fun {a r l} => rfl
  cases t with
  | st h => exact .inl ⟨0, .st (h.imp id .inr), by omega⟩
  | rd h =>
    obtain ⟨a, r, rfl⟩ : ∃ a r, L = a :: r := by cases L with | nil => exact absurd rfl hL | cons a r => exact ⟨a, r, rfl⟩
    refine .inl ⟨0, ?_, by simp; omega⟩
    rw [app]; exact .st (.inr (.inl h))
  | du h => exact .inl ⟨0, .du h, by omega⟩
  | po h => exact .inl ⟨0, .po h, by omega⟩
  | p0 h => exact .inl ⟨-1, .p0 h, by simp; omega⟩
  | br h => exact .inl ⟨0, .br h, by omega⟩
  | b0 h => exact .inl ⟨-1, .b0 h, by simp; omega⟩
  | pr h => exact .inl ⟨0, .pr h, by omega⟩
  | r0 h => exact .inl ⟨-1, .r0 h, by simp; omega⟩
  | a2 h => exact .inl ⟨1, .a2 h, by simp; omega⟩
  | a1 h => exact .inl ⟨0, .a1 h, by simp⟩
  | cc h => exact .inl ⟨-1, .a0 h, by simp; omega⟩
  | cf h => exact .inl ⟨-1, .a0 h, by simp; omega⟩
  | fc h => exact .inl ⟨-1, .a0 h, by simp; omega⟩
  | sh _ h => exact .inr ⟨rfl, h, rfl, rfl, rfl⟩

/-- 자유로운 글자의 수는 그대로이고, 상수의 크기의 합은 늘지 않는다. -/
theorem Tr.tot {o f q L' j' i'} (t : Tr W o L j i0 f q L' j' i') : i' = i0 ∧ nV L' = nV L ∧ Ps L' ≤ Ps L ∧ (∀ d ∈ L, d.old) = (∀ d ∈ L, d.old) ∧ ((∀ d ∈ L, d.old) → ∀ d ∈ L', d.old) ∨ i' = i0 + 1 ∧ L' = L ++ [W.dat i0] := by
  cases t with
  | rd h => exact .inr ⟨rfl, rfl⟩
  | st h => exact .inl ⟨rfl, rfl, Nat.le_refl _, rfl, id⟩
  | sh => exact .inl ⟨rfl, rfl, Nat.le_refl _, rfl, id⟩
  | du h => exact .inl ⟨rfl, rfl, Nat.le_refl _, rfl, id⟩
  | po h => exact .inl ⟨rfl, rfl, Nat.le_refl _, rfl, id⟩
  | br h => exact .inl ⟨rfl, rfl, Nat.le_refl _, rfl, id⟩
  | pr h => exact .inl ⟨rfl, rfl, Nat.le_refl _, rfl, id⟩
  | p0 h => exact .inl ⟨rfl, by simp [nV_cons, Da.id], by simp [Ps], rfl, fun h d hd => h d (List.mem_cons_of_mem _ hd)⟩
  | b0 h => exact .inl ⟨rfl, by simp [nV_cons, Da.id], by simp [Ps], rfl, fun h d hd => h d (List.mem_cons_of_mem _ hd)⟩
  | r0 h => exact .inl ⟨rfl, by simp [nV_cons, Da.id], by simp [Ps], rfl, fun h d hd => h d (List.mem_cons_of_mem _ hd)⟩
  | a2 h => exact .inl ⟨rfl, by simp [nV_app, nV_cons, Da.id, nV_nil], by simp [Ps_app, Ps, Da.mag], rfl, fun h d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact h d hd
      · rw [List.mem_singleton.1 hd]; trivial⟩
  | a1 h => exact .inl ⟨rfl, by simp [nV_app, nV_cons, Da.id, nV_nil], by simp [Ps_app, Ps, Da.mag], rfl, fun h d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact h d (List.mem_cons_of_mem _ hd)
      · rw [List.mem_singleton.1 hd]; trivial⟩
  | cc h => exact .inl ⟨rfl, by simp [nV_app, nV_cons, Da.id, nV_nil], by simp only [Ps_app, Ps, Da.mag]; omega, rfl, fun h d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact h d (by simp [hd])
      · rw [List.mem_singleton.1 hd]; trivial⟩
  | cf h => exact .inl ⟨rfl, by simp [nV_app, nV_cons, Da.id, nV_nil]; omega, by simp only [Ps_app, Ps, Da.mag]; omega, rfl, fun h d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact h d (by simp [hd])
      · rw [List.mem_singleton.1 hd]; trivial⟩
  | fc h => exact .inl ⟨rfl, by simp [nV_app, nV_cons, Da.id, nV_nil]; omega, by simp only [Ps_app, Ps, Da.mag]; omega, rfl, fun h d hd => by
      rcases List.mem_append.1 hd with hd | hd
      · exact h d (by simp [hd])
      · rw [List.mem_singleton.1 hd]; trivial⟩

/-- 큐의 앞 토막 S 에 값이 둘 이상 있으면, 명령 하나가 S 의 앞에서 값을 없애고 나머지는 뒤에 붙인다. S 의 (자유로운 글자) − (상수) 는 줄지 않는다. -/
theorem Tr.cut {S T f q L' j' i'} (t : Tr W (fetch g k) L j i0 f q L' j' i') (hL : L = S ++ T) (h2 : 2 ≤ S.length) :
    ∃ S' T', L' = S' ++ T' ∧ (∀ d ∈ S', d ∈ S) ∧ Ps S' ≤ Ps S ∧ 47 * S'.length + 94 * nV S ≤ 94 * nV S' + 47 * S.length ∧ (nV S' = nV S ∨ fetch g k = .sub ∧ j = 0) := by
  have same : ∀ T', L' = S ++ T' → ∃ S' T', L' = S' ++ T' ∧ (∀ d ∈ S', d ∈ S) ∧ Ps S' ≤ Ps S ∧ 47 * S'.length + 94 * nV S ≤ 94 * nV S' + 47 * S.length ∧ (nV S' = nV S ∨ fetch g k = .sub ∧ j = 0) :=
    fun T' h => ⟨S, T', h, fun _ h => h, Nat.le_refl _, by omega, .inl rfl⟩
  obtain ⟨a, b, S0, rfl⟩ : ∃ a b S0, S = a :: b :: S0 := by
    rcases S with _ | ⟨a, _ | ⟨b, S0⟩⟩
    · simp at h2
    · simp at h2
    · exact ⟨a, b, S0, rfl⟩
  simp only [List.cons_append] at hL
  -- 맨 앞의 상수 하나가 없어진다
  have one : ∀ {c r} T', Da.con c :: r = a :: b :: (S0 ++ T) → L' = r ++ T' → ∃ S' T', L' = S' ++ T' ∧ (∀ d ∈ S', d ∈ a :: b :: S0) ∧ Ps S' ≤ Ps (a :: b :: S0) ∧ 47 * S'.length + 94 * nV (a :: b :: S0) ≤ 94 * nV S' + 47 * (a :: b :: S0).length ∧
      (nV S' = nV (a :: b :: S0) ∨ fetch g k = .sub ∧ j = 0) := fun {c r} T' h h' => by
    rw [List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨b :: S0, T ++ T', by rw [h']; simp, fun d hd => List.mem_cons_of_mem _ hd, by simp only [Ps]; omega, by simp [nV_cons, Da.id]; omega, .inl (by simp [nV_cons, Da.id])⟩
  have two : ∀ {x z : Da} {r d}, x :: z :: r = a :: b :: (S0 ++ T) → L' = r ++ [d] → fetch g k = .sub → j = 0 → x.id.length + z.id.length ≤ 1 → ∃ S' T', L' = S' ++ T' ∧ (∀ d ∈ S', d ∈ a :: b :: S0) ∧ Ps S' ≤ Ps (a :: b :: S0) ∧ 47 * S'.length + 94 * nV (a :: b :: S0) ≤ 94 * nV S' + 47 * (a :: b :: S0).length ∧
      (nV S' = nV (a :: b :: S0) ∨ fetch g k = .sub ∧ j = 0) := fun {x z r d} h h' h1 hj h3 => by
    rw [List.cons.injEq, List.cons.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨S0, T ++ [d], by rw [h']; simp, fun d hd => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd), by simp only [Ps]; omega, by simp only [nV_cons, List.length_cons]; omega, .inr ⟨h1, hj⟩⟩
  cases t with
  | st h => exact same T hL
  | rd h => exact same (T ++ [W.dat i0]) (by rw [hL]; simp)
  | du h => exact same T hL
  | po h => exact same T hL
  | br h => exact same T hL
  | pr h => exact same T hL
  | a2 h => exact same (T ++ [.con 0]) (by rw [hL]; simp)
  | p0 h => exact one [] hL (by simp)
  | b0 h => exact one [] hL (by simp)
  | r0 h => exact one [] hL (by simp)
  | a1 h => exact one [.con 0] hL rfl
  | cc h => exact two hL rfl h rfl (by simp [Da.id])
  | cf h => exact two hL rfl h rfl (by simp [Da.id])
  | fc h => exact two hL rfl h rfl (by simp [Da.id])
  | sh _ h => rw [hL] at h; simp at h

/-- **자유로운 글자가 더 많은 토막 S 가 앞에 있으면** 둘째 글자를 찍지 못한다. β 는 정해 버린 글자의 수이다. -/
theorem ph2 (hok : ∀ k, Okay' [.sub] (fetch g k)) : ∀ u n F k j S T i0 P y e T0 β, β + u = 1000 → Inv W F j (S ++ T) i0 → Runs W g F k j (S ++ T) i0 P → P.length ≤ 1 → (∀ d ∈ S, d.old) → 47 * β + Ps S ≤ 1285 →
    (94 + 2 * Ps S + 47 * S.length ≤ 94 * nV S ∨ ¬ Alive g ⟨P.length, k, j, hc S⟩ ∧ nV S + β = 300) → U F y →
    veval wrap64 g n k 21 (Qv W y e j (S ++ T)) ((W.inp y e).drop i0) = some T0 → False := by
  intro u; induction u with
  | zero => intro n F k j S T i0 P y e T0 β h _ _ _ _ h1; omega
  | succ u ihu =>
    intro n; induction n with
    | zero => intro F k j S T i0 P y e T0 β _ _ _ _ _ _ _ _ h; cases h
    | succ n ih =>
      intro F k j S T i0 P y e T0 β hu I R hP hS hm J hy hT
      have lS := nV_le S
      have h2 : 2 ≤ S.length := by omega
      obtain ⟨a, b, S0, rfl⟩ : ∃ a b S0, S = a :: b :: S0 := by
        rcases S with _ | ⟨a, _ | ⟨b, S0⟩⟩
        · simp at h2
        · simp at h2
        · exact ⟨a, b, S0, rfl⟩
      by_cases hb : ∃ i p c r y e, fetch g k = .br ∧ a :: b :: S0 ++ T = .fr i p c :: r ∧ (Da.fr i p c).val W y e = 0
      · obtain ⟨i, p, c, r, y1, e1, hf, hL, h0⟩ := hb
        obtain ⟨F', d, I', R', d1, c1⟩ := burn I R hL h0
        simp only [List.cons_append, List.cons.injEq] at hL
        obtain ⟨rfl, rfl⟩ := hL
        obtain ⟨y2, hy2⟩ := U_ex F'
        obtain ⟨n2, T2, r1, _⟩ := R' y2 hy2 true
        have e1 : nV (Da.fr i p c :: b :: S0) = nV (b :: S0) + 1 := by rw [nV_cons]; simp [Da.id]; omega
        have e2 : nV (Da.con d :: b :: S0) = nV (b :: S0) := by rw [nV_cons]; simp [Da.id]
        have e3 : Ps (Da.fr i p c :: b :: S0) = c.natAbs + Ps (b :: S0) := rfl
        have e4 : Ps (Da.con d :: b :: S0) = d.natAbs + Ps (b :: S0) := rfl
        have e5 : (Da.fr i p c :: b :: S0).length = (Da.con d :: b :: S0).length := rfl
        have e6 : hc (Da.con d :: b :: S0) = hc (Da.fr i p c :: b :: S0) := by
          show decide (d ≠ 0) = true; exact decide_eq_true (by omega)
        refine ihu n2 F' k j (.con d :: b :: S0) T i0 P y2 true T2 (β+1) (by omega) I' R' hP (fun x hx => ?_) (by omega) ?_ hy2 r1
        · rcases List.mem_cons.1 hx with rfl | hx
          · trivial
          · exact hS x (List.mem_cons_of_mem _ hx)
        · rcases J with J | ⟨J, J'⟩
          · left; omega
          · right; rw [e6]; exact ⟨J, by omega⟩
      · obtain ⟨f, q, L', j', i', t, E, I', hP'⟩ := step (hok k) I R hP (fun d hd => by
          have hd : d ∈ a :: b :: S0 := by
            simp only [List.cons_append, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> simp
          exact ⟨hS d hd, by have := mag_le hd; omega⟩) fun hf i p c r hL y _ e h0 => hb ⟨i, p, c, r, y, e, hf, hL, h0⟩
        have R' := R.next E
        obtain ⟨T1, h1, _⟩ := veval_ok (E y hy e) hT
        obtain ⟨S', T', rfl, c2, c3, c4, c5⟩ := t.cut rfl h2
        refine ih F (next g k f) j' S' T' i' (P ++ q) y e T1 β hu I' R' hP' (fun d hd => hS d (c2 d hd)) (by omega) ?_ hy h1
        rcases J with J | ⟨J, J'⟩
        · left; omega
        · have c5 : nV S' = nV (a :: b :: S0) := c5.resolve_right fun h => J (by rw [h.2]; exact .here h.1 hP)
          right
          refine ⟨fun h => J ?_, by omega⟩
          rcases t.abs (b := P.length) (by simp) with ⟨u, s, _⟩ | ⟨_, h, _⟩
          · have l3 := nV_le S'
            have : hc (S' ++ T') = hc S' := by
              cases S' with
              | nil => simp [nV_nil] at c5; omega
              | cons => rfl
            rw [this] at s
            rw [List.length_append] at h
            exact .go s h
          · simp at h

open Classical in
/-- i 번째 앞까지의 자유로운 글자의 수 -/
noncomputable def cf (W : Fam) : Nat → Nat | 0 => 0 | i+1 => cf W i + if W.Fr i then 1 else 0
open Classical in
/-- i 번째 앞까지의 상수의 합 -/
noncomputable def ms (W : Fam) : Nat → Nat | 0 => 0 | i+1 => ms W i + if W.Fr i then 0 else (W.kk i).toNat

theorem dat_nV {i} (h : i < W.i1) : nV [W.dat i] + cf W i = cf W (i+1) ∧ Ps [W.dat i] + ms W i = ms W (i+1) ∧ (W.dat i).old := by
  classical
  simp only [cf, ms]; unfold Fam.dat
  by_cases hf : W.Fr i
  · simp [hf, nV_cons, nV_nil, Da.id, Ps, Da.mag, Da.old]; omega
  · have := W.con h hf
    simp [hf, h, nV_cons, nV_nil, Da.id, Ps, Da.mag, Da.old]; omega

/-- 자유로운 글자가 있는 곳을 읽는 동안 -/
theorem ph1 (hok : ∀ k, Okay' [.sub] (fetch g k)) {B : Int} {Φ} (K : Room g B Φ) (hB : B ≤ 130) (h1 : W.i1 ≤ 405) (h2 : cf W W.i1 = 300) (h3 : ∀ i, i ≤ W.i1 → ms W i ≤ 1285) :
    ∀ u n F k j L i0 P y e T0 β, β + u = 1000 → i0 ≤ W.i1 → Reach g k → Inv W F j L i0 → Runs W g F k j L i0 P → P.length ≤ 1 → (∀ d ∈ L, d.old) → 47 * β + Ps L ≤ ms W i0 → nV L + β = cf W i0 →
    Vis g ⟨P.length, k, j, hc L⟩ → (Alive g ⟨P.length, k, j, hc L⟩ → (L.length : Int) + Φ ⟨P.length, k, j, hc L⟩ ≤ i0 + B + 1) → U F y →
    veval wrap64 g n k 21 (Qv W y e j L) ((W.inp y e).drop i0) = some T0 → False := by
  intro u; induction u with
  | zero => intro n F k j L i0 P y e T0 β h h0 _ _ _ _ _ h1; have := h3 _ h0; omega
  | succ u ihu =>
    intro n; induction n with
    | zero => intro F k j L i0 P y e T0 β _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
    | succ n ih =>
      intro F k j L i0 P y e T0 β hu hi hr I R hP hS hm hV vi al hy hT
      have m1 := h3 _ hi
      by_cases hlast : i0 = W.i1
      · subst hlast
        refine ph2 hok (u+1) (n+1) F k j L [] W.i1 P y e T0 β hu (by rwa [List.append_nil]) (by rwa [List.append_nil]) hP hS (by omega) ?_ hy (by rwa [List.append_nil])
        by_cases ha : Alive g ⟨P.length, k, j, hc L⟩
        · left
          have := al ha; have := (K.rs _ vi ha).1; omega
        · exact .inr ⟨ha, by omega⟩
      by_cases hb : ∃ i p c r y e, fetch g k = .br ∧ L = .fr i p c :: r ∧ (Da.fr i p c).val W y e = 0
      · obtain ⟨i, p, c, r, y1, e1, hf, rfl, h0⟩ := hb
        obtain ⟨F', d, I', R', d1, c1⟩ := burn I R rfl h0
        obtain ⟨y2, hy2⟩ := U_ex F'
        obtain ⟨n2, T2, r1, _⟩ := R' y2 hy2 true
        have e1 : nV (Da.fr i p c :: r) = nV r + 1 := by rw [nV_cons]; simp [Da.id]; omega
        have e2 : nV (Da.con d :: r) = nV r := by rw [nV_cons]; simp [Da.id]
        have e3 : Ps (Da.fr i p c :: r) = c.natAbs + Ps r := rfl
        have e4 : Ps (Da.con d :: r) = d.natAbs + Ps r := rfl
        have e6 : hc (Da.con d :: r) = hc (Da.fr i p c :: r) := by
          show decide (d ≠ 0) = true; exact decide_eq_true (by omega)
        refine ihu n2 F' k j (.con d :: r) i0 P y2 true T2 (β+1) (by omega) hi hr I' R' hP (fun x hx => ?_) (by omega) (by omega) (by rw [e6]; exact vi) (by rw [e6]; exact al) hy2 r1
        rcases List.mem_cons.1 hx with rfl | hx
        · trivial
        · exact hS x (List.mem_cons_of_mem _ hx)
      · obtain ⟨f, q, L', j', i', t, E, I', hP'⟩ := step (hok k) I R hP (fun d hd => by
          have hd := List.mem_of_mem_take hd
          exact ⟨hS d hd, by have := mag_le hd; omega⟩) fun hf i p c r hL y _ e h0 => hb ⟨i, p, c, r, y, e, hf, hL, h0⟩
        have R' := R.next E
        have ev := E y hy e
        obtain ⟨T1, h1', _⟩ := veval_ok ev hT
        have hr' : Reach g (next g k f) := .go hr (pass_of ev)
        have num : i' ≤ W.i1 ∧ i0 ≤ i' ∧ (∀ d ∈ L', d.old) ∧ 47 * β + Ps L' ≤ ms W i' ∧ nV L' + β = cf W i' := by
          rcases t.tot with ⟨rfl, a, b, _, c⟩ | ⟨rfl, rfl⟩
          · exact ⟨hi, Nat.le_refl _, c hS, by omega, by omega⟩
          · obtain ⟨a, b, c⟩ := dat_nV (W := W) (i := i0) (by omega)
            refine ⟨by omega, by omega, fun d hd => ?_, by rw [Ps_app]; omega, by rw [nV_app]; omega⟩
            rcases List.mem_append.1 hd with hd | hd
            · exact hS d hd
            · rw [List.mem_singleton.1 hd]; exact c
        obtain ⟨n1, n2, n3, n4, n5⟩ := num
        have ab : Vis g ⟨(P ++ q).length, next g k f, j', hc L'⟩ ∧ (Alive g ⟨(P ++ q).length, next g k f, j', hc L'⟩ → (L'.length : Int) + Φ ⟨(P ++ q).length, next g k f, j', hc L'⟩ ≤ i' + B + 1) := by
          -- 값이 하나 이하이면 새로 시작한다
          have short : j' = 0 → L'.length ≤ 1 → Vis g ⟨(P ++ q).length, next g k f, j', hc L'⟩ ∧ (Alive g ⟨(P ++ q).length, next g k f, j', hc L'⟩ → (L'.length : Int) + Φ ⟨(P ++ q).length, next g k f, j', hc L'⟩ ≤ i' + B + 1) := fun h0 hl => by
            subst h0
            have v : Vis g ⟨(P ++ q).length, next g k f, 0, hc L'⟩ := .st hr'
            exact ⟨v, fun ha => by have := (K.rs _ v ha).2 rfl; omega⟩
          by_cases hL : L = []
          · subst hL
            have hj := I.h0 rfl; subst hj
            cases t with
            | st h => exact short rfl (by simp)
            | rd h => exact short rfl (by simp)
            | sh _ h => exact short rfl h
          · rcases t.abs (b := P.length) hL with ⟨w, s, hw⟩ | ⟨rfl, h, h', _⟩
            · rw [← List.length_append] at s
              refine ⟨.go vi s, fun ha => ?_⟩
              have := K.go _ _ _ vi s ha
              have := al (.go s ha); omega
            · exact short h' h
        exact ih F (next g k f) j' L' i' (P ++ q) y e T1 β hu n1 hr' I' R' hP' n3 n4 n5 ab.1 ab.2 hy h1'

end Aheui.Wall
