import Link
/-! # 결말마다 풀이가 아니다
  `World.Fin` 이 말하는 결말(글자를 잃음, 서로 다른 글자가 붙음, 영원히 돎)에 이른 실행은 옳은 출력을 내지 못한다. 큐가 비는 경우만 남는다. -/
namespace Aheui
variable {g : List (List Char)} {m r0 : Nat} {F : Fam r0} {N : (Nat → Int) → Nat}

theorem Run.mono {N' k D rd} (h : Run g F N k D rd) (hN : ∀ x, N x ≤ N' x) : Run g F N' k D rd := fun x hx => by
  obtain ⟨n, T, h1, h2⟩ := h x hx; exact ⟨n, T, Nat.le_trans h1 (hN x), h2⟩
theorem Emptied.mono {N'} (h : Emptied g F N) (hN : ∀ x, N x ≤ N' x) : Emptied g F N' := by
  obtain ⟨k, rd, h0, h1, h2, h3⟩ := h; exact ⟨k, rd, h0, h1, h2, h3.mono hN⟩

theorem sim_run (G : Grid g m) {s'} : ∀ n {s D k} {N : (Nat → Int) → Nat}, Tally r0 s D → G.At s.pos k → Run g F N k D s.rd → G.world.run m inp0 n s = some s' → s'.rd ≤ 20 →
    (∃ D' k', Tally r0 s' D' ∧ G.At s'.pos k' ∧ Run g F (fun x => N x - n) k' D' s'.rd) ∨ Emptied g F N := by
  intro n; induction n with
  | zero => intro s D k N S hA h e _; cases e; exact .inl ⟨D, k, S, hA, h⟩
  | succ n ih =>
    intro s D k N S hA h e hr
    have hr1 := run_rd _ _ _ e
    rcases sim_step G S hA (by omega) h with ⟨s1, D1, k1, h1, h2, h3, h4⟩ | h
    · have e : (match G.world.step m inp0 s with | none => none | some s' => G.world.run m inp0 n s') = some s' := e
      rw [h1] at e
      rcases ih h2 h3 h4 e hr with ⟨D', k', a, b, c⟩ | h
      · exact .inl ⟨D', k', a, b, c.mono fun x => by show N x - 1 - n ≤ N x - (n+1); omega⟩
      · exact .inr (h.mono fun x => Nat.sub_le _ _)
    · exact .inr h

/-! ### 서로 다른 글자가 붙었다 -/

theorem trio_of {x1 y1 x2 x3 y3 : Int} (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) (h : wrap64 (y3 - x3) = wrap64 (y1 - x1)) : Trio wrap64 [.sub] x1 y1 x2 x3 y3 := by
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;> intro o ho f hf <;> simp at ho <;> subst ho <;> simp only [binFun, Option.some.injEq] at hf <;> subst hf
  · simp
  · simp only [h]
theorem rep_mid {α} (v : α) (R : List α) : ∀ n, List.replicate n v ++ v :: R = List.replicate (n+1) v ++ R := by
  intro n; rw [List.replicate_succ']; simp

/-- 차가 그대로이게 두 숫자를 함께 바꾸는 값들: 부호가 같으면 (0, 2), 다르면 (2, 0) -/
def lh (p q l : Int) : Int := if p = q then l else l + 2
def rh (p q l : Int) : Int := if p = q then l + 2 else l
theorem lh_on (p q l) : lh p q l = l ∨ lh p q l = l + 2 := by unfold lh; split <;> simp
theorem rh_on (p q l) : rh p q l = l ∨ rh p q l = l + 2 := by unfold rh; split <;> simp
theorem lh_rh (p q l) : lh p q l - rh p q l = 2 ∨ lh p q l - rh p q l = -2 := by unfold lh rh; split <;> omega
theorem cross_eq {p q c d a l : Int} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    wrap64 (wrap64 (q * (a + 2) + d) - wrap64 (p * rh p q l + c)) = wrap64 (wrap64 (q * a + d) - wrap64 (p * lh p q l + c)) := by
  unfold lh rh wrap64
  rcases hp with e1 | e1 <;> rcases hq with e2 | e2 <;> subst e1 <;> subst e2 <;> simp <;> omega
theorem cross_eq' {p q c d a l : Int} (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1) :
    wrap64 (wrap64 (p * rh p q l + c) - wrap64 (q * (a + 2) + d)) = wrap64 (wrap64 (p * lh p q l + c) - wrap64 (q * a + d)) := by
  unfold lh rh wrap64
  rcases hp with e1 | e1 <;> rcases hq with e2 | e2 <;> subst e1 <;> subst e2 <;> simp <;> omega

/-- 맨 앞이 i 의 사본들이고 바로 뒤가 j 이다 -/
theorem bad_front (hok : ∀ k, Okay [.sub] (fetch g k)) {n i p c j q d r k rd} (h : Run g F N k (List.replicate n (.fr i p c) ++ .fr i p c :: .fr j q d :: r) rd)
    (hp : p = 1 ∨ p = -1) (hc : c % 2 = 0) (hq : q = 1 ∨ q = -1) (nd : (ids (.fr i p c :: .fr j q d :: r)).Nodup)
    (hi : Free i ∧ r0 ≤ i ∧ i < rd) (hj : j < rd) (hr : rd ≤ 20) : False := by
  have n1 := List.nodup_cons.1 nd
  have n2 := List.nodup_cons.1 n1.2
  have hij : i ≠ j := fun e => n1.1 (e ▸ List.mem_cons_self ..)
  have hir : i ∉ ids r := fun h => n1.1 (List.mem_cons_of_mem _ h)
  let x (a b : Int) := upd (upd F.lo j b) i a
  have xi : ∀ a b, x a b i = a := fun a b => upd_at ..
  have xj : ∀ a b, x a b j = b := fun a b => (upd_ne (Ne.symm hij)).trans (upd_at ..)
  have xl : ∀ a b l, l ≠ i → l ≠ j → x a b l = F.lo l := fun a b l h1 h2 => (upd_ne h1).trans (upd_ne h2)
  have on : ∀ a b, (a = F.lo i ∨ a = F.lo i + 2) → (b = F.lo j ∨ b = F.lo j + 2) → On F.lo (x a b) := fun a b ha hb => (on_lo.upd hb).upd ha
  have run : ∀ a b, (a = F.lo i ∨ a = F.lo i + 2) → (b = F.lo j ∨ b = F.lo j + 2) →
      ∃ n' T, veval wrap64 g n' k 21 (List.replicate (n+1) (wrap64 (p * a + c)) ++ wrap64 (q * b + d) :: r.map (Dat.val F.lo)) (F.I F.lo rd) = some T ∧ F.Good (x a b) T := fun a b ha hb => by
    obtain ⟨n', T, _, h1, h2⟩ := h _ (on a b ha hb)
    refine ⟨n', T, ?_, h2⟩
    rw [F.tail _ F.lo (on a b ha hb) on_lo rd (by omega) (by omega) (fun l hl => xl a b l (by omega) (by omega)), List.map_append, List.map_replicate, List.map_cons, List.map_cons,
      map_same (D := r) (x' := F.lo) (fun l hl => xl a b l (ne_of hir hl) (ne_of n2.1 hl))] at h1
    have e1 : (Dat.fr i p c).val (x a b) = wrap64 (p * a + c) := by show wrap64 (p * x a b i + c) = _; rw [xi]
    have e2 : (Dat.fr j q d).val (x a b) = wrap64 (q * b + d) := by show wrap64 (q * x a b j + d) = _; rw [xj]
    rw [e1, e2, rep_mid] at h1; exact h1
  have l1 := lh_on p q (F.lo i)
  have l2 := rh_on p q (F.lo i)
  obtain ⟨_, T1, a1, b1⟩ := run (lh p q (F.lo i)) (F.lo j) l1 (.inl rfl)
  obtain ⟨_, T2, a2, b2⟩ := run (rh p q (F.lo i)) (F.lo j) l2 (.inl rfl)
  obtain ⟨_, T3, a3, b3⟩ := run (rh p q (F.lo i)) (F.lo j + 2) l2 (.inr rfl)
  have od : ∀ a, (a = F.lo i ∨ a = F.lo i + 2) → wrap64 (p * a + c) ≠ 0 := fun a ha => fr_ne (by have := F.hlo i; omega) ⟨hp, hc⟩
  have ne := lh_rh p q (F.lo i)
  have K := trio_of (y1 := wrap64 (q * F.lo j + d)) (od _ l1) (od _ l2) (od _ l2) (cross_eq (c := c) (d := d) (a := F.lo j) (l := F.lo i) hp hq)
  have o1 := on _ _ l1 (.inl rfl : F.lo j = F.lo j ∨ _)
  have o2 := on _ _ l2 (.inl rfl : F.lo j = F.lo j ∨ _)
  have o3 := on _ _ l2 (.inr rfl : F.lo j + 2 = F.lo j ∨ _)
  rcases blocked K hok _ _ _ _ _ _ _ _ _ _ a1 a2 a3 with e | e | ⟨r1, r2, _, e1, e2, _⟩
  · subst e
    have := F.det _ _ _ o1 o2 b1 b2 i hi.1 hi.2.1 (by omega)
    rw [xi, xi] at this; omega
  · subst e
    have := F.det _ _ _ o1 o3 b1 b3 i hi.1 hi.2.1 (by omega)
    rw [xi, xi] at this; omega
  · obtain ⟨_, _, h1, h2⟩ := F.first _ _ o1 b1
    obtain ⟨_, _, h3, h4⟩ := F.first _ _ o2 b2
    rw [e1] at h1; cases h1
    rw [e2] at h3; cases h3
    exact val_inj (c := c) hp ne ((h2 _ rfl).trans (h4 _ rfl).symm)

/-- 앞쪽 값이 첫 출력의 문자가 되지 않게 숫자를 고른다 -/
theorem avoid : ∀ (L : List Dat), (∀ d ∈ L, d.Fine) → (ids L).Nodup → ∃ x, On F.lo x ∧ (∀ d ∈ L, d.val x ≠ F.e) ∧ ∀ l, l ∉ ids L → x l = F.lo l := by
  intro L; induction L with
  | nil => intro _ _; exact ⟨F.lo, on_lo, by simp, fun _ _ => rfl⟩
  | cons d L ih =>
    intro hF nd
    obtain ⟨x, h1, h2, h3⟩ := ih (fun d hd => hF d (List.mem_cons_of_mem _ hd)) (nodup_tail nd)
    have fd := hF d (by simp)
    cases d with
    | con c =>
      refine ⟨x, h1, fun d hd => ?_, h3⟩
      rcases List.mem_cons.1 hd with e | e
      · subst e; exact val_con_ne fd
      · exact h2 d e
    | fr i p c =>
      have hi := (List.nodup_cons.1 nd).1
      let v := if wrap64 (p * F.lo i + c) = F.e then F.lo i + 2 else F.lo i
      refine ⟨upd x i v, h1.upd (by show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _; split <;> simp), fun d hd => ?_, fun l hl => ?_⟩
      · rcases List.mem_cons.1 hd with e | e
        · subst e
          show wrap64 (p * upd x i v i + c) ≠ _
          rw [upd_at]
          show wrap64 (p * (if _ then _ else _) + c) ≠ _
          split
          · rename_i e; rw [← e]; exact val_inj (a := F.lo i + 2) (b := F.lo i) fd.1 (.inl (by omega))
          · assumption
        · rw [val_not_id (x' := x) fun l hl => upd_ne (ne_of hi (mem_ids.2 ⟨d, e, hl⟩))]; exact h2 d e
      · rw [ids_fr, List.mem_cons, not_or] at hl
        rw [upd_ne hl.1]; exact h3 l hl.2

/-- 끝에 서로 다른 셋 i, j, l 이 붙었다 -/
theorem bad_back (hok : ∀ k, Okay [.sub] (fetch g k)) {P L i p c j q d l u v k rd} (h : Run g F N k (P ++ [.fr i p c, .fr j q d, .fr l u v]) rd)
    (hL : ∀ d ∈ P, d ∈ L) (hF : ∀ d ∈ L, d.Fine) (nd : (ids L).Nodup) (h1 : i ∉ ids L) (h2 : j ∉ ids L) (h3 : l ∉ ids L) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hp : (p = 1 ∨ p = -1) ∧ c % 2 = 0) (hq : (q = 1 ∨ q = -1) ∧ d % 2 = 0) (hu : (u = 1 ∨ u = -1) ∧ v % 2 = 0)
    (hi : Free i ∧ r0 ≤ i ∧ i < rd) (hj : Free j ∧ r0 ≤ j ∧ j < rd) (hl : l < rd) (hr : rd ≤ 20) : False := by
  obtain ⟨b, b1, b2, b3⟩ := avoid (F := F) L hF nd
  let x (a e f : Int) := upd (upd (upd b l f) j e) i a
  have xi : ∀ a e f, x a e f i = a := fun a e f => upd_at ..
  have xj : ∀ a e f, x a e f j = e := fun a e f => (upd_ne (Ne.symm hij)).trans (upd_at ..)
  have xl : ∀ a e f, x a e f l = f := fun a e f => ((upd_ne (Ne.symm hil)).trans (upd_ne (Ne.symm hjl))).trans (upd_at ..)
  have xo : ∀ a e f t, t ≠ i → t ≠ j → t ≠ l → x a e f t = b t := fun a e f t h1 h2 h3 => ((upd_ne h1).trans (upd_ne h2)).trans (upd_ne h3)
  have on : ∀ a e f, (a = F.lo i ∨ a = F.lo i + 2) → (e = F.lo j ∨ e = F.lo j + 2) → (f = F.lo l ∨ f = F.lo l + 2) → On F.lo (x a e f) := fun a e f ha he hf => ((b1.upd hf).upd he).upd ha
  have inP : ∀ t ∈ ids P, t ∈ ids L := fun t ht => by obtain ⟨d, a, b⟩ := mem_ids.1 ht; exact mem_ids.2 ⟨d, hL d a, b⟩
  have run : ∀ a e f, (a = F.lo i ∨ a = F.lo i + 2) → (e = F.lo j ∨ e = F.lo j + 2) → (f = F.lo l ∨ f = F.lo l + 2) →
      ∃ n' T, veval wrap64 g n' k 21 (P.map (Dat.val b) ++ wrap64 (p * a + c) :: wrap64 (q * e + d) :: wrap64 (u * f + v) :: []) (F.I b rd) = some T ∧ F.Good (x a e f) T := fun a e f ha he hf => by
    obtain ⟨n', T, _, h4, h5⟩ := h _ (on a e f ha he hf)
    refine ⟨n', T, ?_, h5⟩
    rw [F.tail _ b (on a e f ha he hf) b1 rd (by omega) (by omega) (fun t ht => xo a e f t (by omega) (by omega) (by omega)), List.map_append,
      map_same (D := P) (x' := b) (fun t ht => xo a e f t (ne_of h1 (inP t ht)) (ne_of h2 (inP t ht)) (ne_of h3 (inP t ht)))] at h4
    have e1 : (Dat.fr i p c).val (x a e f) = wrap64 (p * a + c) := by show wrap64 (p * x a e f i + c) = _; rw [xi]
    have e2 : (Dat.fr j q d).val (x a e f) = wrap64 (q * e + d) := by show wrap64 (q * x a e f j + d) = _; rw [xj]
    have e3 : (Dat.fr l u v).val (x a e f) = wrap64 (u * f + v) := by show wrap64 (u * x a e f l + v) = _; rw [xl]
    simp only [List.map_cons, List.map_nil, e1, e2, e3] at h4; exact h4
  have i1 := lh_on p q (F.lo i)
  have i2 := rh_on p q (F.lo i)
  have l1 := lh_on u q (F.lo l)
  have l2 := rh_on u q (F.lo l)
  have j1 : F.lo j = F.lo j ∨ F.lo j = F.lo j + 2 := .inl rfl
  have j2 : F.lo j + 2 = F.lo j ∨ F.lo j + 2 = F.lo j + 2 := .inr rfl
  obtain ⟨_, T, t0, g0⟩ := run _ _ _ i1 j1 l1
  obtain ⟨_, Ta, ta, ga⟩ := run _ _ _ i2 j1 l1
  obtain ⟨_, Tb, tb, gb⟩ := run _ _ _ i2 j2 l1
  obtain ⟨_, Tc, tc, gc⟩ := run _ _ _ i1 j2 l1
  obtain ⟨_, Td, td, gd⟩ := run _ _ _ i1 j2 l2
  have oi : ∀ a, (a = F.lo i ∨ a = F.lo i + 2) → wrap64 (p * a + c) ≠ 0 := fun a ha => fr_ne (by have := F.hlo i; omega) hp
  have oj : ∀ a, (a = F.lo j ∨ a = F.lo j + 2) → wrap64 (q * a + d) ≠ 0 := fun a ha => fr_ne (by have := F.hlo j; omega) hq
  have K1 := trio_of (y1 := wrap64 (q * F.lo j + d)) (oi _ i1) (oi _ i2) (oi _ i2) (cross_eq (c := c) (d := d) (a := F.lo j) (l := F.lo i) hp.1 hq.1)
  have K2 := trio_of (y1 := wrap64 (u * lh u q (F.lo l) + v)) (oj _ j1) (oj _ j2) (oj _ j2) (cross_eq' (c := v) (d := d) (a := F.lo j) (l := F.lo l) hu.1 hq.1)
  have ne := lh_rh p q (F.lo i)
  have o0 := on _ _ _ i1 j1 l1
  have oa := on _ _ _ i2 j1 l1
  have ob := on _ _ _ i2 j2 l1
  have oc := on _ _ _ i1 j2 l1
  have od := on _ _ _ i1 j2 l2
  have fst : ∀ {a e f y r}, On F.lo (x a e f) → F.Good (x a e f) (chr y :: r) → y = F.e := fun ho hg => by
    obtain ⟨_, _, h1, h2⟩ := F.first _ _ ho hg
    cases h1; exact h2 _ rfl
  rcases blocked3 K1 K2 hok _ _ _ _ _ _ _ _ _ _ _ _ _ _ t0 ta tb tc td with (e | e | e | e) | ⟨y, hy, r, e⟩ | ⟨r, ra, _, e1, e2, _⟩ | ⟨r, rc, _, e1, e2, _⟩
  · subst e; have := F.det _ _ _ o0 oa g0 ga i hi.1 hi.2.1 (by omega); rw [xi, xi] at this; omega
  · subst e; have := F.det _ _ _ o0 ob g0 gb i hi.1 hi.2.1 (by omega); rw [xi, xi] at this; omega
  · subst e; have := F.det _ _ _ o0 oc g0 gc j hj.1 hj.2.1 (by omega); rw [xj, xj] at this; omega
  · subst e; have := F.det _ _ _ o0 od g0 gd j hj.1 hj.2.1 (by omega); rw [xj, xj] at this; omega
  · subst e
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    exact b2 d (hL d hd) (fst o0 g0)
  · subst e1; subst e2; exact val_inj (c := c) hp.1 ne ((fst o0 g0).trans (fst oa ga).symm)
  · subst e1; subst e2; exact val_inj (c := d) (a := F.lo j) (b := F.lo j + 2) hq.1 (.inr (by omega)) ((fst o0 g0).trans (fst oc gc).symm)

theorem rep_split {α} {A B C : α} {R T : List α} (hA : A ∉ R) (hBC : B ≠ C) : ∀ n k, List.replicate n A ++ A :: R = List.replicate (k+1) B ++ C :: T → A = B ∧ R = C :: T := by
  intro n; induction n with
  | zero =>
    intro k e
    have e : A :: R = B :: (List.replicate k B ++ C :: T) := e
    obtain ⟨rfl, e⟩ := List.cons.inj e
    cases k with
    | zero => exact ⟨rfl, e⟩
    | succ k => exact absurd (by rw [e, List.replicate_succ]; simp) hA
  | succ n ih =>
    intro k e
    have e : A :: (List.replicate n A ++ A :: R) = B :: (List.replicate k B ++ C :: T) := e
    obtain ⟨rfl, e⟩ := List.cons.inj e
    cases k with
    | zero =>
      exfalso
      cases n with
      | zero => exact hBC (List.cons.inj e).1
      | succ n => exact hBC (List.cons.inj e).1
    | succ k => exact ih k e

theorem elt_fr {d : Dat} {i} (h : d.elt = .fr i) : ∃ p c, d = .fr i p c := by
  cases d with | con c => cases h | fr j p c => cases h; exact ⟨p, c, rfl⟩
theorem elt_id {d : Dat} {i} (h : d.elt = .fr i) : d.id = some i := by obtain ⟨p, c, rfl⟩ := elt_fr h; rfl

/-- **서로 다른 글자가 붙으면 틀린다.** -/
theorem bad_false (hok : ∀ k, Okay [.sub] (fetch g k)) {s D k} (S : Tally r0 s D) (h : Run g F N k D s.rd) (hr : s.rd ≤ 20) (hb : Bad s.q) : False := by
  have h0 : D ≠ [] := fun e => by
    have := S.elt; rw [e] at this
    rcases hb with ⟨i, j, k, t, h, _⟩ | ⟨P, i, j, k, h, _⟩ <;> rw [← this] at h <;> have := congrArg List.length h <;> simp at this <;> omega
  obtain ⟨n, a, r, rfl, nd⟩ := S.dis h0
  have elt := S.elt
  rw [List.map_append, List.map_replicate, List.map_cons] at elt
  have mid : ∀ i, i ∈ ids (a :: r) → Free i ∧ r0 ≤ i ∧ i < s.rd := fun i hi => (S.ids i).1 (by rw [ids_app]; exact List.mem_append_right _ hi)
  have fine : ∀ d ∈ a :: r, d.Fine := fun d hd => S.fine d (List.mem_append_right _ hd)
  have front : ∀ {i j b t}, a.elt = .fr i → r = b :: t → b.elt = .fr j → False := fun {i j b t} h1 h2 h3 => by
    obtain ⟨p, c, rfl⟩ := elt_fr h1
    obtain ⟨q, d, rfl⟩ := elt_fr h3
    subst h2
    have f1 := fine (.fr i p c) (by simp)
    have f2 := fine (.fr j q d) (by simp)
    exact bad_front hok h f1.1 f1.2 f2.1 nd (mid i (List.mem_cons_self ..)) (mid j (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2 hr
  rcases hb with ⟨i, j, k, t, h1, hij⟩ | ⟨P, i, j, l, h1, hij, hjl⟩
  · rw [← elt] at h1
    have hA : a.elt ∉ r.map Dat.elt := fun hm => by
      cases a with
      | con c => cases n <;> cases h1
      | fr i' p c =>
        obtain ⟨d, h2, h3⟩ := List.mem_map.1 hm
        exact (List.nodup_cons.1 nd).1 (mem_ids.2 ⟨d, h2, elt_id h3⟩)
    obtain ⟨h2, h3⟩ := rep_split hA (fun e => hij (Elt.fr.inj e)) _ _ h1
    cases r with
    | nil => cases h3
    | cons b t => exact front h2 rfl (List.cons.inj h3).1
  · rw [← elt] at h1
    -- 끝의 셋이 어디까지 닿는가
    rcases Nat.lt_or_ge r.length 3 with hlen | hlen
    · match r, hlen with
      | [b, c], _ =>
        have h1 : (List.replicate n a.elt) ++ [a.elt, b.elt, c.elt] = P ++ [.fr i, .fr j, .fr l] := h1
        have := (List.append_inj' h1 rfl).2
        obtain ⟨e1, e⟩ := List.cons.inj this
        exact front e1 rfl (List.cons.inj e).1
      | [c], _ =>
        cases n with
        | zero => have := congrArg List.length h1; simp at this
        | succ n =>
          rw [List.replicate_succ', List.append_assoc] at h1
          have h1 : (List.replicate n a.elt ++ [a.elt]) ++ [a.elt, c.elt] = (P ++ [.fr i]) ++ [.fr j, .fr l] := by simpa using h1
          have e := List.append_inj' h1 rfl
          have e1 := (List.append_inj' e.1 rfl).2
          exact hij (Elt.fr.inj ((List.cons.inj e1).1.symm.trans (List.cons.inj e.2).1))
      | [], _ =>
        cases n with
        | zero => have := congrArg List.length h1; simp at this
        | succ n =>
          rw [List.replicate_succ', List.append_assoc] at h1
          have h1 : List.replicate n a.elt ++ [a.elt, a.elt] = (P ++ [.fr i]) ++ [.fr j, .fr l] := by simpa using h1
          have e := (List.append_inj' h1 rfl).2
          exact hjl (Elt.fr.inj ((List.cons.inj e).1.symm.trans (List.cons.inj (List.cons.inj e).2).1))
      | _ :: _ :: _ :: _, h => simp at h; omega
    · obtain ⟨r1, b, c, d, rfl⟩ : ∃ r1 b c d, r = r1 ++ [b, c, d] := by
        have e := (List.take_append_drop (r.length - 3) r).symm
        have hl : (r.drop (r.length - 3)).length = 3 := by rw [List.length_drop]; omega
        match hd : r.drop (r.length - 3), hl with
        | [b, c, d], _ => exact ⟨r.take (r.length - 3), b, c, d, by rw [← hd]; exact e⟩
      have h1 : (List.replicate n a.elt ++ a.elt :: r1.map Dat.elt) ++ [b.elt, c.elt, d.elt] = P ++ [.fr i, .fr j, .fr l] := by simpa using h1
      have e := (List.append_inj' h1 rfl).2
      obtain ⟨p, c1, rfl⟩ := elt_fr (List.cons.inj e).1
      obtain ⟨q, c2, rfl⟩ := elt_fr (List.cons.inj (List.cons.inj e).2).1
      obtain ⟨u, c3, rfl⟩ := elt_fr (List.cons.inj (List.cons.inj (List.cons.inj e).2).2).1
      have e2 : a :: (r1 ++ [.fr i p c1, .fr j q c2, .fr l u c3]) = (a :: r1) ++ [.fr i p c1, .fr j q c2, .fr l u c3] := rfl
      rw [e2] at nd mid fine
      rw [ids_app] at nd mid
      have nd' := List.nodup_append.1 nd
      have three : ids [Dat.fr i p c1, .fr j q c2, .fr l u c3] = [i, j, l] := rfl
      rw [three] at nd' mid
      have out : ∀ t ∈ [i, j, l], t ∉ ids (a :: r1) := fun t ht h => nd'.2.2 t h t ht rfl
      have hil : i ≠ l := by have := nd'.2.1; simp at this; exact fun e => this.1.2 e
      have h' : Run g F N k ((List.replicate n a ++ a :: r1) ++ [.fr i p c1, .fr j q c2, .fr l u c3]) s.rd := by simpa using h
      refine bad_back (L := a :: r1) hok h' (fun d hd => ?_) (fun d hd => fine d (List.mem_append_left _ hd)) nd'.1 (out i (by simp)) (out j (by simp)) (out l (by simp)) hij hjl hil
        (fine (.fr i p c1) (by simp)) (fine (.fr j q c2) (by simp)) (fine (.fr l u c3) (by simp)) (mid i (by simp)) (mid j (by simp)) (mid l (by simp)).2.2 hr
      rcases List.mem_append.1 hd with hd | hd
      · rw [(List.mem_replicate.1 hd).2]; simp
      · exact hd

/-! ### 영원히 돈다 -/

/-- 갇힌 동안의 큐: 맨 앞의 원소 a 의 실제 값은 va 이고, 상수의 실제 값은 그 상수이다. 나머지는 알 필요가 없다. -/
def Held (a : Elt) (va : Int) (Q : List (Elt × Int)) : Prop := ∀ y ∈ Q, (∀ c, y.1 = .con c → y.2 = c) ∧ (y.1 = a → y.2 = va)

theorem calm_shape {z a c l} (h : Calm z a c l) : ∃ t, l = a :: t ∧ (c = 0 → ∃ t', t = a :: t') ∧ (c = 2 → ∃ t', t = a :: t' ∧ ((∃ x, a = .con x) ∨ ∃ t'', t' = a :: t'')) := by
  obtain ⟨j, ⟨t, h1, h2⟩, h3, h4, h5⟩ := h
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine ⟨_, h1, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := h4 hc; omega⟩
    exact ⟨_, rfl⟩
  · rcases h5 hc with h | ⟨hz, h⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      exact ⟨_, rfl, .inr ⟨_, rfl⟩⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact ⟨_, rfl, .inl ⟨0, (h2 hz).1⟩⟩

/-- 갇힌 동안의 한 걸음은 실제로도 똑같이 간다 -/
theorem held_step {a va} (h1 : ∀ c, a = .con c → va = c) (h2 : ∀ i, a = .fr i → va ≠ 0) {σ : Nat → Elt} {c rd z q' rd' f} (hc : c < 5) {Q : List (Elt × Int)} {J : List Char}
    (hQ : Held a va Q) (hC : Calm z a c (Q.map Prod.fst)) (hσ : σ rd = .con (match J with | [] => -1 | ch :: _ => (ch.toNat : Int)))
    (h : aop σ c (Q.map Prod.fst) rd = some (q', rd', f)) :
    ∃ Q', Q'.map Prod.fst = q' ∧ Held a va Q' ∧ rd ≤ rd' ∧ vexec wrap64 (opB .sub c) 21 (Q.map Prod.snd) J = .ok f [] 21 (Q'.map Prod.snd) (J.drop (rd' - rd)) := by
  obtain ⟨t, e1, e2, e3⟩ := calm_shape hC
  have hd : ∀ {Q : List (Elt × Int)} {t}, Held a va Q → Q.map Prod.fst = a :: t → ∃ Q', Q = (a, va) :: Q' ∧ Q'.map Prod.fst = t ∧ Held a va Q' := fun {Q t} hQ e => by
    cases Q with
    | nil => cases e
    | cons y Q =>
      obtain ⟨y1, y2⟩ := y
      obtain ⟨k1, k2⟩ := List.cons.inj e
      have k1 : y1 = a := k1
      subst k1
      have : y2 = va := (hQ (y1, y2) (by simp)).2 rfl
      subst this
      exact ⟨Q, rfl, k2, fun y hy => hQ y (List.mem_cons_of_mem _ hy)⟩
  have snoc : ∀ {Q : List (Elt × Int)} {v : Int}, Held a va Q → Held a va (Q ++ [(.con v, v)]) := fun {Q v} hQ y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact hQ y hy
    · rw [List.mem_singleton.1 hy]; exact ⟨fun c e => Elt.con.inj e, fun e => (h1 v e.symm).symm⟩
  obtain ⟨Q1, rfl, g1, hQ1⟩ := hd hQ e1
  match c, hc with
  | 0, _ =>
    obtain ⟨t', rfl⟩ := e2 rfl
    obtain ⟨Q2, rfl, g2, hQ2⟩ := hd hQ1 g1
    refine ⟨(a, va) :: Q2, ?_⟩
    cases a with
    | con x =>
      have h : some (Elt.con x :: Q2.map Prod.fst, rd, decide (x ≠ 0)) = some (q', rd', f) := h
      cases h
      have := h1 x rfl; subst this
      exact ⟨rfl, hQ1, Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
    | fr i =>
      have h : (if (some (Elt.fr i)) = some (.fr i) then some (Elt.fr i :: Q2.map Prod.fst, rd, true) else none) = some (q', rd', f) := h
      rw [if_pos rfl] at h
      cases h
      refine ⟨rfl, hQ1, Nat.le_refl _, ?_⟩
      rw [Nat.sub_self]
      show VEff.ok (decide (va ≠ 0)) [] 21 _ _ = _
      rw [decide_eq_true (h2 i rfl)]; rfl
  | 1, _ =>
    have h : some (((a, va) :: Q1).map Prod.fst ++ [σ rd], rd + 1, true) = some (q', rd', f) := h
    cases h
    rw [hσ]
    refine ⟨((a, va) :: Q1) ++ [(.con _, _)], by rw [List.map_append]; rfl, snoc hQ, Nat.le_succ _, ?_⟩
    rw [show rd + 1 - rd = 1 by omega, List.map_append]
    cases J <;> rfl
  | 2, _ =>
    obtain ⟨t', rfl, e4⟩ := e3 rfl
    obtain ⟨Q2, rfl, g2, hQ2⟩ := hd hQ1 g1
    refine ⟨Q2 ++ [(.con 0, 0)], ?_⟩
    have hq : q' = Q2.map Prod.fst ++ [.con 0] ∧ rd' = rd ∧ f = true := by
      cases a with
      | con x =>
        have h : some (Q2.map Prod.fst ++ [.con (wrap64 (x - x))], rd, true) = some (q', rd', f) := h
        cases h
        rw [Int.sub_self, wrap_zero]; exact ⟨rfl, rfl, rfl⟩
      | fr i =>
        rcases e4 with ⟨x, e⟩ | ⟨t'', rfl⟩
        · cases e
        · have h : (if i = i ∧ (Q2.map Prod.fst).head? = some (.fr i) then some (Q2.map Prod.fst ++ [.con 0], rd, true) else none) = some (q', rd', f) := h
          rw [if_pos ⟨rfl, by rw [g2]; rfl⟩] at h
          cases h; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hq
    refine ⟨by simp, snoc hQ2, Nat.le_refl _, ?_⟩
    rw [Nat.sub_self]
    show VEff.ok true [] 21 (ins 21 (wrap64 (va - va)) (Q2.map Prod.snd)) J = _
    rw [Int.sub_self, wrap_zero, List.map_append]; rfl
  | 3, _ =>
    have h : some (a :: a :: Q1.map Prod.fst, rd, true) = some (q', rd', f) := h
    cases h
    refine ⟨(a, va) :: (a, va) :: Q1, rfl, fun y hy => hQ y (by simpa using hy), Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
  | 4, _ =>
    have h : some (a :: Q1.map Prod.fst, rd, true) = some (q', rd', f) := by cases a <;> exact h
    cases h
    exact ⟨(a, va) :: Q1, rfl, hQ, Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩

/-- r1 번째부터의 입력 J0 을 `World` 가 읽는 글자로 본 것. 입력이 끝나면 −1 이다. -/
def feed (J0 : List Char) (r1 i : Nat) : Elt := .con (match J0.drop (i - r1) with | [] => -1 | ch :: _ => (ch.toNat : Int))

/-- **갇힌 실행**은 끝난다면 아무것도 찍지 않거나 맨 앞의 값을 첫 글자로 찍는다. 읽는 글자가 무엇이든, 입력이 끝나도 그렇다. -/
theorem held_run (G : Grid g m) {a va z} (h1 : ∀ c, a = .con c → va = c) (h2 : ∀ i, a = .fr i → va ≠ 0) (J0 : List Char) (r1 : Nat) :
    ∀ M n s k Q T, n ≤ M → Q.map Prod.fst = s.q → Held a va Q → r1 ≤ s.rd → G.At s.pos k → veval wrap64 g n k 21 (Q.map Prod.snd) (J0.drop (s.rd - r1)) = some T →
      (∀ n, ∃ s', G.world.run m (feed J0 r1) n s = some s' ∧ Calm z a s'.pos.cell s'.q) →
      T = [] ∨ ∃ T', T = chr va :: T' := by
  intro M; induction M with
  | zero => intro n s k Q T hn _ _ _ _ h _; rw [Nat.le_zero.1 hn] at h; cases h
  | succ M ih =>
    intro n s k Q T hn hq hQ hr hA h hE
    obtain ⟨hc, hf⟩ := G.cell_lt hA
    obtain ⟨s0, e0, C0⟩ := hE 0
    cases e0
    obtain ⟨s1, e1, C1⟩ := hE 1
    have e1 : G.world.step m (feed J0 r1) s = some s1 := by
      unfold World.run at e1
      split at e1
      · cases e1
      · rename_i t e; cases e1; exact e
    obtain ⟨f, a1, a2⟩ := step_eq.1 e1
    rw [← hq] at a1 C0
    obtain ⟨Q', b1, b2, b3, b4⟩ := held_step h1 h2 hc (J := J0.drop (s.rd - r1)) hQ C0 rfl a1
    rw [← hf, List.drop_drop, show s.rd - r1 + (s1.rd - s.rd) = s1.rd - r1 by omega] at b4
    obtain ⟨n1, c1, c2⟩ := vstep' h b4
    rcases G.follow hA c2 with hs | ⟨p', k', d1, d2, d3⟩
    · obtain ⟨t, e, _⟩ := calm_shape C1
      rw [← b1] at e
      cases Q' with
      | nil => cases e
      | cons y Q' =>
        have hy : y.2 = va := (b2 y (by simp)).2 (List.cons.inj e).1
        rcases hs _ _ _ T (by simp) c2 with h | ⟨x, t', T', g1, g2⟩
        · exact .inl h
        · right; refine ⟨T', ?_⟩
          have : x = va := by rw [← hy]; exact (List.cons.inj g1).1.symm
          rw [← this]; exact g2
    · rw [a2] at d1; cases d1
      obtain ⟨n2, d4, d5⟩ := d3 _ _ _ _ c2
      refine ih n2 s1 k' Q' T (by omega) b1 b2 (by omega) d2 d5 fun n => ?_
      obtain ⟨s', e, C⟩ := hE (1 + n)
      rw [wrun_add, run_one e1] at e
      exact ⟨s', e, C⟩

/-- **영원히 돌면 틀린다.** -/
theorem ever_false (G : Grid g m) {s D k} (S : Tally r0 s D) (hA : G.At s.pos k) (h : Run g F N k D s.rd) (hr : s.rd ≤ 20) (hE : G.world.Ever m s) : Emptied g F N := by
  rcases hE with hE | ⟨z, a, hE⟩
  · obtain ⟨s', e, hrd⟩ := hE inp0 (N F.lo + 1)
    rcases sim_run G _ S hA h e (by omega) with ⟨D', k', _, _, h3⟩ | h
    · obtain ⟨n, T, h4, h5, _⟩ := h3 F.lo on_lo
      have : n = 0 := by have h4 : n ≤ N F.lo - (N F.lo + 1) := h4; omega
      subst this; cases h5
    · exact h
  · exfalso
    obtain ⟨s0, e0, C0⟩ := hE inp0 0
    cases e0
    obtain ⟨t, e, _⟩ := calm_shape C0
    have he := S.elt
    rw [e] at he
    cases D with
    | nil => cases he
    | cons d D =>
      have hda : d.elt = a := (List.cons.inj he).1
      have fd := S.fine d (by simp)
      -- 같은 번호의 원소는 맨 앞과 같다
      have same : ∀ d' ∈ d :: D, d'.elt = a → d' = d ∨ ∃ c, a = .con c := fun d' hd' ha => by
        cases a with
        | con c => exact .inr ⟨c, rfl⟩
        | fr i =>
          left
          obtain ⟨n, b, r, e2, nd⟩ := S.dis (by simp)
          have hb : d = b := by cases n <;> cases e2 <;> rfl
          subst hb
          rw [e2] at hd'
          rcases List.mem_append.1 hd' with h | h
          · exact (List.mem_replicate.1 h).2
          · rcases List.mem_cons.1 h with h7 | h7
            · exact h7
            · exfalso
              obtain ⟨p, c, rfl⟩ := elt_fr hda
              exact (List.nodup_cons.1 nd).1 (mem_ids.2 ⟨d', h7, elt_id ha⟩)
      refine front_false (F := F) fd fun x hx => ?_
      obtain ⟨n, T, _, h1, h2⟩ := h x hx
      refine ⟨T, h2, ?_⟩
      have hd1 : ∀ c, a = .con c → d.val x = c := fun c hc => by
        rw [← hda] at hc
        cases d with | con _ => exact Elt.con.inj hc | fr _ _ _ => cases hc
      refine held_run G hd1 (fun i hi => ?_) (F.I x s.rd) s.rd n n s k ((d :: D).map fun d => (d.elt, d.val x)) T (Nat.le_refl _) (by rw [List.map_map]; exact S.elt)
        (fun y hy => ?_) (Nat.le_refl _) hA (by rw [Nat.sub_self, List.map_map]; exact h1) (hE _)
      · obtain ⟨p, c, rfl⟩ := elt_fr (hda.trans hi)
        exact fr_ne (hx.odd i) fd
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hy
        refine ⟨fun c hc => ?_, fun ha => ?_⟩
        · cases d' with | con _ => exact Elt.con.inj hc | fr _ _ _ => cases hc
        · rcases same d' hd' ha with e | ⟨c, hc⟩
          · rw [e]
          · show d'.val x = _
            rw [hd1 c hc]
            have ha : d'.elt = .con c := ha.trans hc
            cases d' with | con _ => exact Elt.con.inj ha | fr _ _ _ => cases ha

/-- **탐색의 결말은 모두 틀린다.** 큐가 비는 경우만 남는다. -/
theorem fin_false (hok : ∀ k, Okay [.sub] (fetch g k)) (G : Grid g m) {s D k} (S : Tally r0 s D) (hA : G.At s.pos k) (h : Run g F N k D s.rd) (hf : G.world.Fin m inp0 s) : Emptied g F N := by
  obtain ⟨n, s', e, hr, hend⟩ := hf
  rcases sim_run G n S hA h e hr with ⟨D', k', S', hA', h'⟩ | h
  · rcases hend with hn | hb | hE
    · rcases sim_step G S' hA' hr h' with ⟨s1, _, _, e1, _⟩ | h
      · rw [hn] at e1; cases e1
      · exact h.mono fun x => Nat.sub_le _ _
    · exact (bad_false hok S' h' hr hb).elim
    · exact (ever_false G S' hA' h' hr hE).mono fun x => Nat.sub_le _ _
  · exact h

end Aheui
#print axioms Aheui.fin_false
