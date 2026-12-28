import AddA
/-! # `다` 만 쓰는 코드 (2): 자라는 순환이 없으면 입력을 거의 다 읽었을 때 남은 값이 몇 개뿐이다 -/
namespace Aheui
variable {g : List (List Char)}

/-- 마지막으로 원소가 모자랐던 때(또는 저장 공간을 바꾼 때)부터는 앞으로만 왔다. -/
def Win (g : List (List Char)) (k : Ctl) (s : Nat) (l : List Int) : Prop :=
  ∃ κ m, ∃ e : Int, e ≤ 1 ∧ k = it g κ m ∧ (l.length : Int) = e + Sm g κ m ∧ 1 ≤ κ.s ∧ κ.s ≤ 2 ∧
    ∀ t, t < m → (nd (fetch g (it g κ t)) : Int) ≤ e + Sm g κ t ∧ fetch g (it g κ t) ≠ .halt ∧
      (s = 21 ∨ ∀ j, fetch g (it g κ t) ≠ .sel j)

theorem win_new {k s l} (h : l.length ≤ 1) (h1 : 1 ≤ k.s) (h2 : k.s ≤ 2) : Win g k s l :=
  ⟨k, 0, l.length, by omega, rfl, by simp [Sm], h1, h2, fun t ht => by omega⟩

/-- 입력이 남아 있는 동안 덧셈이 64비트를 넘치지 않는다. 입력이 끝난 뒤의 넘침은 상관없다. -/
def Qt (g : List (List Char)) : Nat → Ctl → Nat → List Int → List Char → Prop
  | 0, _, _, _, _ => True
  | n+1, k, s, l, i => (fetch g k = .add → i ≠ [] → ∀ a b t, l = a :: b :: t → VB (b + a)) ∧
      ∀ f out s' l' i', vexec wrap64 (fetch g k) s l i = .ok f out s' l' i' → Qt g n (next g k f) s' l' i'

def QA (g : List (List Char)) (k : Ctl) (s : Nat) (l : List Int) (i : List Char) : Prop := ∀ n, Qt g n k s l i

theorem QA.add {k s l i} (h : QA g k s l i) : fetch g k = .add → i ≠ [] → ∀ a b t, l = a :: b :: t → VB (b + a) := (h 1).1
theorem QA.step {k s l i f out s' l' i'} (h : QA g k s l i) (e : vexec wrap64 (fetch g k) s l i = .ok f out s' l' i') :
    QA g (next g k f) s' l' i' := fun n => (h (n+1)).2 _ _ _ _ _ e

theorem next_s12 {k f} (h1 : 1 ≤ k.s) (h2 : k.s ≤ 2) : 1 ≤ (next g k f).s ∧ (next g k f).s ≤ 2 := by
  have key : ∀ v d s, 1 ≤ s → s ≤ 2 → 1 ≤ (turnV v d s).2 ∧ (turnV v d s).2 ≤ 2 := by
    intro v d s a b; unfold turnV; split <;> simp <;> omega
  simp only [next]
  cases cellAt g k.r k.c with
  | none => exact ⟨h1, h2⟩
  | some c => simp only [turn]; split
              · exact key _ _ _ h1 h2
              · exact ⟨h1, h2⟩

theorem it_s {k} (h1 : 1 ≤ k.s) (h2 : k.s ≤ 2) : ∀ n, 1 ≤ (it g k n).s ∧ (it g k n).s ≤ 2 := by
  intro n; induction n with
  | zero => exact ⟨h1, h2⟩
  | succ n ih => exact next_s12 ih.1 ih.2

def P1 (v : Int) : Prop := 1 ≤ v ∧ VB v

/-- 저장 공간을 늘리는 자리: `밯` 이나 `ㅃ` -/
def Up (g : List (List Char)) (k : Ctl) : Prop := dl (fetch g k) = 1 ∧ 1 ≤ k.s ∧ k.s ≤ 2

/-- 읽지 않는 명령은 남은 입력과 상관없다. -/
theorem ex_inp {A o s l i f out s' l' i'} (ho : Okay A o) (hr : o ≠ .readChr) (h : vexec wrap64 o s l i = .ok f out s' l' i') :
    i' = i ∧ ∀ j, vexec wrap64 o s l j = .ok f out s' l' j := by
  rcases ho with e | e | e | e | e | e | e | e | ⟨_, eA⟩
  · subst e; cases h; exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases h
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · exact absurd e hr
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases h; exact ⟨rfl, fun _ => rfl⟩
  · exact (vexec_arith eA h).2

theorem ex_halt {o s l i} (ho : AddOp o) (h : vexec wrap64 o s l i = .halt) : o = .halt := by
  rcases ho with e | e | e | e | e | e | e | e | ⟨eA, _⟩
  · subst e; cases h
  · exact e
  · subst e; cases l <;> cases h
  · subst e; cases l <;> cases h
  · subst e; cases l <;> cases h
  · subst e; cases i <;> cases h
  · subst e; cases l <;> cases h
  · subst e; cases h
  · have e : o = .add := by simpa using eA
    subst e; rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> cases h

/-- 같은 곳을 두 번 지나지 않는 길에서 `밯` 의 수 -/
theorem reads_le {M} (hU : Card (Up g) M) {k L} (h1 : 1 ≤ k.s) (h2 : k.s ≤ 2)
    (hd : ∀ a b, a < b → b < L → it g k a ≠ it g k b) : Su ir g k L ≤ M := by
  classical
  have nd : ((List.range L).map (it g k)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := L))
    intro a b _ hb hab; exact hd a b hab (List.mem_range.1 hb)
  have h3 := hU.len (((List.range L).map (it g k)).filter fun x => decide (fetch g x = .readChr)) (nd.filter _) (by
    intro x hx
    obtain ⟨h3, h4⟩ := List.mem_filter.1 hx
    obtain ⟨n, _, e⟩ := List.mem_map.1 h3
    subst e
    exact ⟨by rw [of_decide_eq_true h4]; rfl, it_s h1 h2 n⟩)
  have h4 : ∀ m, Su ir g k m = ((((List.range m).map (it g k)).filter fun x => decide (fetch g x = .readChr)).length : Int) := by
    intro m; induction m with
    | zero => simp [Su]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
      simp only [Su, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, ih]
      by_cases h : fetch g (it g k m) = .readChr
      · simp [h, ir]
      · have : ir (fetch g (it g k m)) = 0 := by
          generalize fetch g (it g k m) = o at *; cases o <;> simp_all [ir]
        simp [h, this]
  rw [h4]; exact_mod_cast h3

theorem ex_out {o s l i f out s' l' i'} (ho : AddOp o) (hn : nd o ≤ l.length) (h : vexec wrap64 o s l i = .ok f out s' l' i') :
    (out.length : Int) = ip o := by
  rcases ho with e | e | e | e | e | e | e | e | ⟨eA, _⟩
  · subst e; cases h; rfl
  · subst e; cases h
  · subst e; cases l with
    | nil => simp [nd] at hn
    | cons a l => cases h; rfl
  · subst e; cases l <;> cases h <;> rfl
  · subst e; cases l <;> cases h <;> rfl
  · subst e; cases i <;> cases h <;> rfl
  · subst e; cases l <;> cases h <;> rfl
  · subst e; cases h; rfl
  · have e : o = .add := by simpa using eA
    subst e
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> cases h <;> rfl

theorem run_step {n k s l i T f out s' l' i'} (h : veval wrap64 g n k s l i = some T) (e : vexec wrap64 (fetch g k) s l i = .ok f out s' l' i') :
    ∃ m T', veval wrap64 g m (next g k f) s' l' i' = some T' ∧ T = out ++ T' := by
  cases n with
  | zero => simp [veval] at h
  | succ n =>
    simp only [veval, e] at h
    cases e3 : veval wrap64 g n (next g k f) s' l' i' with
    | none => rw [e3] at h; cases h
    | some T3 => rw [e3] at h; simp at h; exact ⟨n, T3, e3, h.symm⟩

theorem moved {o s l i f out s' l' i'} (ho : AddOp o) (h0 : s = 0) (h1 : s' = 21) (e : vexec wrap64 o s l i = .ok f out s' l' i') : ∃ j, o = .sel j := by
  rcases ho with e' | e' | e' | e' | e' | e' | e' | e' | ⟨eA, _⟩
  · subst e'; cases e; omega
  · subst e'; cases e
  · subst e'; cases l <;> cases e <;> omega
  · subst e'; cases l <;> cases e <;> omega
  · subst e'; cases l with
    | nil => cases e; omega
    | cons a l => simp only [vexec, VEff.ok.injEq] at e; omega
  · subst e'; cases i <;> cases e <;> omega
  · subst e'; cases l <;> cases e <;> omega
  · exact ⟨21, e'⟩
  · have e' : o = .add := by simpa using eA
    subst e'; rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> cases e <;> omega

/-- 아직 읽지 않은 부분만 다른 두 입력에서는, 입력이 남아 있는 동안 같은 글자를 찍는다. -/
theorem fwd (hok : ∀ k, AddOp (fetch g k)) {z z' : List Char} (hz : z ≠ []) :
    ∀ t k s l c T T2 n n2, (s = 0 ∨ s = 21) → (∀ v ∈ l, P1 v) → (∀ x ∈ c ++ z, P1 (x.toNat : Int)) → QA g k s l (c ++ z) →
      (∀ u, fetch g (it g k u) ≠ .halt) → (s = 21 ∨ ∀ u j, fetch g (it g k u) ≠ .sel j) →
      (∀ u, (nd (fetch g (it g k u)) : Int) ≤ l.length + Sm g k u) → Su ir g k t ≤ c.length →
      veval wrap64 g n k s l (c ++ z) = some T → veval wrap64 g n2 k s l (c ++ z') = some T2 →
      ∃ o T' T2', T = o ++ T' ∧ T2 = o ++ T2' ∧ (o.length : Int) = Su ip g k t := by
  intro t
  induction t with
  | zero => intro k s l c T T2 n n2 _ _ _ _ _ _ _ _ _ _; exact ⟨[], T, T2, rfl, rfl, rfl⟩
  | succ t ih =>
    intro k s l c T T2 n n2 hs hl hi hq hh hsel hn hr h h'
    have hn0 : nd (fetch g k) ≤ l.length := by have := hn 0; simp only [it, Sm] at this; omega
    have h0 : ∀ c, veval wrap64 g n k s l (c ++ z) = some T → ∃ f out s' l' i', vexec wrap64 (fetch g k) s l (c ++ z) = .ok f out s' l' i' := by
      intro c h
      cases n with
      | zero => simp [veval] at h
      | succ n =>
        cases e : vexec wrap64 (fetch g k) s l (c ++ z) with
        | halt => exact absurd (ex_halt (hok k) e) (hh 0)
        | stuck => simp [veval, e] at h
        | ok f out s' l' i' => exact ⟨_, _, _, _, _, rfl⟩
    obtain ⟨f, out, s', l', i', e⟩ := h0 c h
    have hx := (ex (hok k) hs e).2
    have hrf := su_front (f := ir) (g := g) k t
    have hir : ∀ u, 0 ≤ Su ir g (nx g k) u := by
      intro u; have := su_mono (g := g) (f := ir) (by intro o; cases o <;> simp [ir]) (nx g k) (Nat.zero_le u); simpa [Su] using this
    have h3 : ∃ c', i' = c' ++ z ∧ vexec wrap64 (fetch g k) s l (c ++ z') = .ok f out s' l' (c' ++ z') ∧ Su ir g (nx g k) t ≤ c'.length := by
      by_cases hr1 : fetch g k = .readChr
      · cases c with
        | nil => rw [hr1] at hrf; have := hir t; simp only [ir, List.length_nil] at *; omega
        | cons x c =>
          refine ⟨c, ?_, ?_, ?_⟩
          · rw [hr1] at e; cases e; rfl
          · rw [hr1] at e ⊢; cases e; rfl
          · rw [hr1] at hrf; simp only [ir, List.length_cons] at *; omega
      · obtain ⟨a, b⟩ := ex_inp (hok k) hr1 e
        refine ⟨c, a, b _, ?_⟩
        have : 0 ≤ ir (fetch g k) := by cases fetch g k <;> simp [ir]
        omega
    obtain ⟨c', ei, e', hr'⟩ := h3
    subst ei
    rcases hx with ⟨h1, _⟩ | ⟨_, hf, h3⟩
    · omega
    · have hf : f = true := by
        rcases hf with hf | ⟨t, _, h5⟩
        · exact hf
        · have := (hl 0 (by simp [h5])).1; omega
      subst hf
      obtain ⟨m, T1, g1, g2⟩ := run_step h e
      obtain ⟨m2, T3, g3, g4⟩ := run_step h' e'
      have hnh : fetch g k = .readChr → c ++ z ≠ [] := by intro _; simp [hz]
      obtain ⟨hl', hi'⟩ := ex_val (Q := P1) (hok k) e hl hi (fun a b => absurd b (hnh a)) (fun ha a b t hl2 => by
        have hv := hq.add ha (by simp [hz]) a b t hl2
        have ha' := hl a (by simp [hl2]); have hb' := hl b (by simp [hl2])
        rw [wrap_vb hv]; exact ⟨by have := ha'.1; have := hb'.1; omega, hv⟩)
      have i1 : ∀ t, it g (nx g k) t = it g k (t+1) := by intro t; rw [Nat.add_comm, it_add]; rfl
      rcases h3 with ⟨h4, h5, _⟩ | ⟨h4, h5, _⟩
      · subst h4
        obtain ⟨o, T', T2', a1, a2, a3⟩ := ih (nx g k) s' l' c' T1 T3 m m2 hs hl' hi' (hq.step e) (fun u => by rw [i1]; exact hh _)
          (hsel.imp id (fun h u => by rw [i1]; exact h _)) (fun u => by
            rw [i1]
            have := hn (u+1)
            rw [Nat.add_comm u 1, sm_add] at this
            have e1 : Sm g k 1 = dl (fetch g k) := by simp [Sm, it]
            have e2 : it g k 1 = nx g k := rfl
            rw [e1, e2] at this; rw [Nat.add_comm u 1]; omega) hr' g1 g3
        refine ⟨out ++ o, T', T2', by rw [g2, a1, List.append_assoc], by rw [g4, a2, List.append_assoc], ?_⟩
        rw [su_front, List.length_append, ← ex_out (hok k) hn0 e]; omega
      · exfalso
        rcases hsel with h | h
        · omega
        · have key := moved (hok k) (by omega) h4 e
          obtain ⟨j, hj⟩ := key
          exact h 0 j hj

/-- 큐의 앞부분 `A` 가 0 이 아니면, 한 걸음 뒤에도 그만큼 줄어든(또는 늘어난) 앞부분이 0 이 아니다. -/
theorem ex_pre {o i out s' l' i'} {A B : List Int} (ho : AddOp o) (hA : ∀ v ∈ A, v ≠ 0) (hn : nd o ≤ A.length)
    (h : vexec wrap64 o 21 (A ++ B) i = .ok true out s' l' i') :
    s' = 21 ∧ ∃ A' B', l' = A' ++ B' ∧ (∀ v ∈ A', v ≠ 0) ∧ (A'.length : Int) = A.length - cs o := by
  have q : ∀ v l, ins 21 v l = l ++ [v] := by intro v l; simp [ins]
  rcases ho with e | e | e | e | e | e | e | e | ⟨eA, _⟩
  · subst e; cases h; exact ⟨rfl, A, B, rfl, hA, by simp [cs]⟩
  · subst e; cases h
  · subst e; rcases A with _ | ⟨a, A⟩
    · simp [nd] at hn
    · cases h; exact ⟨rfl, A, B, rfl, fun v hv => hA v (by simp [hv]), by simp [cs]⟩
  · subst e; rcases A with _ | ⟨a, A⟩
    · simp [nd] at hn
    · cases h; exact ⟨rfl, A, B, rfl, fun v hv => hA v (by simp [hv]), by simp [cs]⟩
  · subst e; rcases A with _ | ⟨a, A⟩
    · simp [nd] at hn
    · simp only [List.cons_append, vexec, VEff.ok.injEq] at h
      obtain ⟨_, _, h2, h3, _⟩ := h
      exact ⟨h2.symm, A, B, h3.symm, fun v hv => hA v (by simp [hv]), by simp [cs]⟩
  · subst e; cases i with
    | nil => cases h; exact ⟨rfl, A, B ++ [-1], by rw [q, List.append_assoc], hA, by simp [cs]⟩
    | cons c i => cases h; exact ⟨rfl, A, B ++ [(c.toNat : Int)], by rw [q, List.append_assoc], hA, by simp [cs]⟩
  · subst e; rcases A with _ | ⟨a, A⟩
    · simp [nd] at hn
    · cases h; exact ⟨rfl, a :: a :: A, B, rfl, fun v hv => hA v (by simpa using hv), by simp [cs]⟩
  · subst e; cases h; exact ⟨rfl, A, B, by simp, hA, by simp [cs]⟩
  · have e : o = .add := by simpa using eA
    subst e
    rcases A with _ | ⟨a, _ | ⟨b, A⟩⟩
    · simp [nd] at hn
    · simp [nd] at hn
    · cases h; exact ⟨rfl, A, B ++ [wrap64 (b + a)], (q _ _).trans (List.append_assoc A B _), fun v hv => hA v (by simp [hv]), by simp [cs]; omega⟩

/-- 두 출력이 함께 시작하는 부분은 한 글자 이하이다. -/
def Apart (T T2 : List Char) : Prop := ∀ o T' T2', T = o ++ T' → T2 = o ++ T2' → o.length ≤ 1

/-- 큐를 고른 채 입력이 남아 있는데 값이 너무 많으면 자라는 순환이 있다. -/
theorem grow (hok : ∀ k, AddOp (fetch g k)) {M} (hU : Card (Up g) M) {k s l i} (hs0 : s = 21) (hw : Win g k s l)
    (hl : ∀ v ∈ l, P1 v) (hi : ∀ c ∈ i, P1 (c.toNat : Int)) (hq : QA g k s l i) (hlen : M + 1 < l.length)
    {c z z'} (hic : i = c ++ z) (hz : z ≠ []) (hcl : 3 * M ≤ c.length)
    {n T} (hr : veval wrap64 g n k s l i = some T) {n2 T2} (hr2 : veval wrap64 g n2 k s l (c ++ z') = some T2) (hap : Apart T T2) : GAt g k l := by
  classical
  have hs : s = 0 ∨ s = 21 := .inr hs0
  have hi0 : i ≠ [] := by rw [hic]; simp [hz]
  obtain ⟨κ, m, e, he, hk, hle, k1, k2, hp⟩ := hw
  have hbig : ¬ Sm g κ m ≤ M := by omega
  have hloop : ∃ i j, i < j ∧ j ≤ m ∧ it g κ i = it g κ j ∧ Sm g κ i < Sm g κ j := by
    apply Classical.byContradiction
    intro hn
    refine hbig (comb hU κ (fun n h => ⟨h, it_s k1 k2 n⟩) m (fun i j h1 h2 h3 => ?_))
    apply Classical.byContradiction
    intro h4; exact hn ⟨i, j, h1, h2, h3, by omega⟩
  obtain ⟨a, L, hL, haL, hc, hS, hdis⟩ := min_loop hloop
  -- 순환의 되풀이
  have per : ∀ t, it g κ (a + L + t) = it g κ (a + t) ∧ Sm g κ (a + L + t) = Sm g κ (a + t) + (Sm g κ (a+L) - Sm g κ a) := by
    intro t
    refine ⟨by rw [it_add, ← hc, ← it_add], ?_⟩
    rw [sm_add, sm_add κ a t, ← hc]; omega
  have all : ∀ t, (nd (fetch g (it g κ (a+t))) : Int) ≤ e + Sm g κ (a+t) ∧ ∃ t', t' < L ∧ it g κ (a+t) = it g κ (a+t') := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases h : t < L
      · exact ⟨(hp (a+t) (by omega)).1, t, h, rfl⟩
      · obtain ⟨p1, p2⟩ := per (t - L)
        rw [show a + L + (t - L) = a + t by omega] at p1 p2
        obtain ⟨q1, t', q2, q3⟩ := ih (t - L) (by omega)
        rw [p1]
        exact ⟨by omega, t', q2, q3⟩
  have hlast : ∀ t, it g k t = it g κ (a + (m - a + t)) := by intro t; rw [hk, ← it_add]; congr 1; omega
  have cond : ∀ (V : Ctl → Nat → List Int → List Char → Prop),
      (∀ k s l i t, V k s l i → fetch g k = .br → l ≠ 0 :: t) →
      (∀ k s l i out s' l' i', V k s l i → vexec wrap64 (fetch g k) s l i = .ok true out s' l' i' → V (nx g k) s' l' i') →
      V k s l i → False := by
    intro V v0 v1 v2
    have := add_trap hok V v0 v1 n k s l i hs v2 (fun t => by
        obtain ⟨_, t', h1, h2⟩ := all (m - a + t)
        rw [hlast, h2]; exact (hp (a+t') (by omega)).2.1) (by
        rcases hs with hs | hs
        · right; intro t j
          obtain ⟨_, t', h1, h2⟩ := all (m - a + t)
          rw [hlast, h2]
          rcases (hp (a+t') (by omega)).2.2 with h | h
          · omega
          · exact h j
        · exact .inl hs) (fun t => by
        have := (all (m - a + t)).1
        rw [← hlast] at this
        have e1 := sm_add (g := g) κ m t
        rw [show a + (m - a + t) = m + t by omega] at this
        rw [e1, ← hk] at this; omega)
    rw [this] at hr; cases hr
  have trans : ∀ o, (∀ t, t < L → fetch g (it g (it g κ a) t) ≠ o) → ∀ t, fetch g (it g k t) ≠ o := by
    intro o h t
    obtain ⟨_, t', h1, h2⟩ := all (m - a + t)
    rw [hlast, h2, it_add]; exact h t' h1
  have shift : ∀ (o : Op) k, (∀ t, fetch g (it g k t) ≠ o) → ∀ t, fetch g (it g (nx g k) t) ≠ o := by
    intro o k h t
    have : it g (nx g k) t = it g k (t+1) := by rw [Nat.add_comm, it_add]; rfl
    rw [this]; exact h _
  refine ⟨it g κ a, L, m - a, ⟨hL, by rw [← it_add]; exact hc.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, it_s k1 k2 a⟩, ?_, ?_⟩
  · intro x y hxy hy; rw [← it_add, ← it_add]; exact hdis x y hxy hy
  · have := sm_add (g := g) κ a L; omega
  · apply Classical.byContradiction
    intro hn
    refine cond (fun k _ l i => (∀ v ∈ l, v ≠ 0) ∧ (∀ c ∈ i, (c.toNat : Int) ≠ 0) ∧ ∀ t, fetch g (it g k t) ≠ .add) ?_ ?_ ?_
    · intro k s l i t h _ e; subst e; exact h.1 0 (by simp) rfl
    · intro k s l i out s' l' i' h e
      obtain ⟨h1, h2⟩ := ex_val (Q := fun v => v ≠ 0) (hok k) e h.1 h.2.1 (fun _ _ => by decide) (fun ha => absurd ha (h.2.2 0))
      exact ⟨h1, h2, shift _ _ h.2.2⟩
    · exact ⟨fun v hv => by have := (hl v hv).1; omega, fun c hc => by have := (hi c hc).1; omega,
        trans _ (fun t ht h => hn ⟨t, ht, h⟩)⟩
  · apply Classical.byContradiction
    intro hn
    refine cond (fun k _ _ _ => ∀ t, fetch g (it g k t) ≠ .br) ?_ ?_ ?_
    · intro k s l i t h e; exact absurd e (h 0)
    · intro k s l i out s' l' i' h _; exact shift _ _ h
    · exact trans _ (fun t ht h => hn ⟨t, ht, h⟩)
  · apply Classical.byContradiction
    intro hn
    refine cond (fun k s l i => (∀ v ∈ l, P1 v) ∧ (∀ c ∈ i, P1 (c.toNat : Int)) ∧ (QA g k s l i ∧ i ≠ []) ∧ ∀ t, fetch g (it g k t) ≠ .readChr) ?_ ?_ ?_
    · intro k s l i t h _ e; subst e; have := (h.1 0 (by simp)).1; omega
    · intro k s l i out s' l' i' h e
      obtain ⟨h1, h2⟩ := ex_val (Q := P1) (hok k) e h.1 h.2.1 (fun ha => absurd ha (h.2.2.2 0)) (fun ha a b t hl => by
        have hv := h.2.2.1.1.add ha h.2.2.1.2 a b t hl
        have ha' := h.1 a (by simp [hl]); have hb' := h.1 b (by simp [hl])
        rw [wrap_vb hv]; exact ⟨by have := ha'.1; have := hb'.1; omega, hv⟩)
      exact ⟨h1, h2, ⟨h.2.2.1.1.step e, by rw [(ex_inp (hok k) (h.2.2.2 0) e).1]; exact h.2.2.1.2⟩, shift _ _ h.2.2.2⟩
    · exact ⟨hl, hi, ⟨hq, hi0⟩, trans _ (fun t ht h => hn ⟨t, ht, h⟩)⟩
  · intro t ht
    refine ⟨by rw [← it_add]; exact (hp (a+t) (by omega)).2.1, fun hpr => ?_⟩
    -- 두 바퀴를 더 돌면 두 글자를 찍는다
    have hcyc : it g (it g κ a) L = it g κ a := by rw [← it_add]; exact hc.symm
    generalize hK : it g κ a = K at *
    let u := m - a
    obtain ⟨w, hwd⟩ : ∃ w, w = u / L + 1 := ⟨_, rfl⟩
    have hw1 : u < L * w := by have := Nat.div_add_mod u L; have := Nat.mod_lt u hL; rw [hwd, Nat.mul_succ]; omega
    have hw2 : L * (w - 1) ≤ u := by rw [hwd, Nat.add_sub_cancel]; exact Nat.mul_div_le u L
    have hkK : k = it g K u := by rw [hk, ← hK, ← it_add]; congr 1; omega
    have hle2 : u ≤ L * (w + 2) := by rw [Nat.mul_add]; omega
    have tr : ∀ f : Op → Int, Su f g k (L * (w+2) - u) = ((w+2 : Nat) : Int) * Su f g K L - Su f g K u := by
      intro f
      have := su_add (f := f) (g := g) K u (L * (w+2) - u)
      rw [show u + (L * (w+2) - u) = L * (w+2) by omega, su_per hcyc, ← hkK] at this
      omega
    have r1 : ((w - 1 : Nat) : Int) * Su ir g K L ≤ Su ir g K u := by
      rw [← su_per hcyc]; exact su_mono (by intro o; cases o <;> simp [ir]) K hw2
    have p1 : Su ip g K u ≤ (w : Int) * Su ip g K L := by
      rw [← su_per hcyc]; exact su_mono (by intro o; cases o <;> simp [ip]) K (by omega)
    have ks := it_s (g := g) k1 k2 a
    rw [hK] at ks
    have r2 : Su ir g K L ≤ M := reads_le hU ks.1 ks.2 (by
      intro x y hxy hy; rw [← hK, ← it_add, ← it_add]; exact hdis x y hxy hy)
    have p2 : 1 ≤ Su ip g K L := by
      have h1 := su_mono (g := g) (f := ip) (by intro o; cases o <;> simp [ip]) K (show t + 1 ≤ L by omega)
      have h2 := su_mono (g := g) (f := ip) (by intro o; cases o <;> simp [ip]) K (Nat.zero_le t)
      simp only [Su, hpr, ip] at h1 h2; omega
    have hw0 : ((w - 1 : Nat) : Int) = w - 1 := by
      have : 1 ≤ w := by rw [hwd]; exact Nat.le_add_left _ _
      omega
    have r3 := tr ir
    have p3 := tr ip
    rw [hw0] at r1
    simp only [Int.natCast_add, Int.add_mul, Int.sub_mul] at r1 r3 p3
    subst hic
    obtain ⟨o, T', T2', a1, a2, a3⟩ := fwd hok hz (L * (w+2) - u) k s l c T T2 n n2 hs hl hi hq
      (fun t => by
        obtain ⟨_, t', h1, h2⟩ := all (m - a + t)
        rw [hlast, h2]; exact (hp (a+t') (by omega)).2.1) (by
        rcases hs with hs | hs
        · right; intro t j
          obtain ⟨_, t', h1, h2⟩ := all (m - a + t)
          rw [hlast, h2]
          rcases (hp (a+t') (by omega)).2.2 with h | h
          · omega
          · exact h j
        · exact .inl hs) (fun t => by
        have := (all (m - a + t)).1
        rw [← hlast] at this
        have e1 := sm_add (g := g) κ m t
        rw [show a + (m - a + t) = m + t by omega] at this
        rw [e1, ← hk] at this; omega) (by omega) hr hr2
    have := hap o T' T2' a1 a2
    omega
  · apply Classical.byContradiction
    intro hneg
    have hP : ∀ o, 0 ≤ dl o + cs o := by intro o; cases o <;> simp [dl, cs]
    -- 앞으로 앞에서 빠질 양은 지금 있는 원소 수를 넘지 않는다
    have bd : ∀ j, a ≤ j → (nd (fetch g (it g κ j)) : Int) + Su cs g κ j ≤ e + Su (fun o => dl o + cs o) g κ m := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro haj
        by_cases hj : j < m
        · have h1 := (hp j hj).1
          have h2 := sm_su (g := g) κ j
          have h3 := su_mono (g := g) hP κ (show j ≤ m by omega)
          omega
        · have h1 := ih (j - L) (by omega) (by omega)
          have h2 := (per (j - L - a)).1
          rw [show a + L + (j - L - a) = j by omega, show a + (j - L - a) = j - L by omega] at h2
          have h3 := su_add (f := cs) (g := g) κ (a+L) (j - L - a)
          rw [show a + L + (j - L - a) = j by omega, ← hc] at h3
          have h4 := su_add (f := cs) (g := g) κ a (j - L - a)
          rw [show a + (j - L - a) = j - L by omega] at h4
          have h5 := su_add (f := cs) (g := g) κ a L
          rw [h2]; omega
    refine cond (fun k s l _ => s = 21 ∧ ∃ A B, l = A ++ B ∧ (∀ v ∈ A, v ≠ 0) ∧
      ∀ t, (nd (fetch g (it g k t)) : Int) + Su cs g k t ≤ A.length) ?_ ?_ ?_
    · rintro k s l i t ⟨_, A, B, h1, h2, h3⟩ e1 e2
      have := h3 0
      simp only [it, Su, e1, nd] at this
      rcases A with _ | ⟨x, A⟩
      · simp at this
      · rw [e2] at h1; simp at h1; exact h2 x (by simp) h1.1.symm
    · rintro k s l i out s' l' i' ⟨h0, A, B, h1, h2, h3⟩ e1
      subst h0; subst h1
      obtain ⟨g1, A', B', g2, g3, g4⟩ := ex_pre (hok k) h2 (by have := h3 0; simp only [it, Su] at this; omega) e1
      refine ⟨g1, A', B', g2, g3, fun t => ?_⟩
      have := h3 (t+1)
      rw [su_front] at this
      have i1 : it g (nx g k) t = it g k (t+1) := by rw [Nat.add_comm, it_add]; rfl
      rw [i1]; omega
    · refine ⟨hs0, l, [], by simp, fun v hv => by have := (hl v hv).1; omega, fun t => ?_⟩
      have h1 := bd (m + t) (by omega)
      rw [it_add, ← hk, su_add, ← hk] at h1
      have h2 := sm_su (g := g) κ m
      omega
  · rw [hk, ← it_add]; congr 1; omega
  · intro t
    have := (all (m - a + t)).1
    rw [← hlast] at this
    have e1 := sm_add (g := g) κ m t
    rw [show a + (m - a + t) = m + t by omega] at this
    rw [e1, ← hk] at this; omega

/-! ### 입력을 거의 다 읽을 때까지 -/

theorem win_step (hok : ∀ k, AddOp (fetch g k)) {k s l i f out s' l' i'} (hs : s = 0 ∨ s = 21) (hw : Win g k s l)
    (hl : ∀ v ∈ l, P1 v) (h1 : 1 ≤ k.s) (h2 : k.s ≤ 2)
    (e : vexec wrap64 (fetch g k) s l i = .ok f out s' l' i') : Win g (next g k f) s' l' := by
  obtain ⟨hh, hx⟩ := ex (hok k) hs e
  have hn := next_s12 (g := g) (f := f) h1 h2
  rcases hx with ⟨a1, _, a3⟩ | ⟨a1, a2, ⟨a3, a4, a5⟩ | ⟨_, _, a5⟩⟩
  · refine win_new ?_ hn.1 hn.2
    have : nd (fetch g k) ≤ 2 := by cases fetch g k <;> simp [nd]
    rw [a3]; omega
  · have hf : f = true := by
      rcases a2 with a2 | ⟨t, _, a2⟩
      · exact a2
      · have := (hl 0 (by simp [a2])).1; omega
    subst hf; subst a3
    obtain ⟨κ, m, c, he, hk, hle, k1, k2, hp⟩ := hw
    refine ⟨κ, m+1, c, he, by rw [hk]; rfl, ?_, k1, k2, ?_⟩
    · simp only [Sm]; rw [← hk]; omega
    · intro t ht
      by_cases h : t < m
      · exact hp t h
      · have : t = m := by omega
        subst this; rw [← hk]; exact ⟨by omega, hh, a5⟩
  · refine win_new (by simp [a5]) hn.1 hn.2

/-- `x` 를 다 읽은 때의 상태 -/
def Mid (g : List (List Char)) (M : Nat) (fin T : List Char) : Prop :=
  ∃ o k s l n T', T = o ++ T' ∧ o.length ≤ 1 ∧ veval wrap64 g n k s l fin = some T' ∧ AK g k ∧ (s = 0 ∨ s = 21) ∧ l.length ≤ M + 2 ∧
    ∀ v ∈ l, P1 v

theorem pass (hok : ∀ k, AddOp (fetch g k)) {M} (hU : Card (Up g) M) {I0 : List Char} (hno : ∀ k l i, Rch g I0 k 21 l i → i ≠ [] → ¬ GAt g k l) (y z z' : List Char) (hz : z ≠ []) (hy : 3 * M ≤ y.length) :
    ∀ n k s l x o0 T n2 T2, Rch g I0 k s l (x ++ (y ++ z)) → x ≠ [] → s = 21 → Win g k s l → (∀ v ∈ l, P1 v) → (∀ c ∈ x ++ (y ++ z), P1 (c.toNat : Int)) →
      QA g k s l (x ++ (y ++ z)) → 1 ≤ k.s → k.s ≤ 2 → veval wrap64 g n k s l (x ++ (y ++ z)) = some T →
      veval wrap64 g n2 k s l (x ++ (y ++ z')) = some T2 → Apart (o0 ++ T) (o0 ++ T2) → Mid g M (y ++ z) (o0 ++ T) ∨ T = T2 := by
  intro n
  induction n with
  | zero => intro k s l x o0 T n2 T2 _ _ _ _ _ _ _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro k s l x o0 T n2 T2 hR hx hs21 hw hl hi hq k1 k2 h h2 hap
    have hs : s = 0 ∨ s = 21 := .inr hs21
    have hap' : Apart T T2 := by
      intro o T' T2' e e'
      have := hap (o0 ++ o) T' T2' (by rw [e, List.append_assoc]) (by rw [e', List.append_assoc])
      rw [List.length_append] at this; omega
    have hlen : l.length ≤ M + 1 := by
      apply Classical.byContradiction
      intro hn
      exact hno _ _ _ (hs21 ▸ hR) (by simp [hx]) (grow hok hU hs21 hw hl hi hq (by omega) (c := x ++ y) (z := z) (z' := z') (by simp) hz (by simp; omega) h
        (by rw [List.append_assoc]; exact h2) hap')
    cases e : vexec wrap64 (fetch g k) s l (x ++ (y ++ z)) with
    | stuck => simp [veval, e] at h
    | halt =>
      right
      have eh := ex_halt (hok k) e
      simp only [veval, e] at h; cases h
      cases n2 with
      | zero => simp [veval] at h2
      | succ n2 => simp only [veval, eh, vexec] at h2; cases h2; rfl
    | ok f out s' l' i' =>
      have h0 := h
      simp only [veval, e] at h
      cases e1 : veval wrap64 g n (next g k f) s' l' i' with
      | none => rw [e1] at h; cases h
      | some T1 =>
        rw [e1] at h; simp at h
        have hs' : s' = 21 := by
          rcases (ex (hok k) hs e).2 with ⟨_, e, _⟩ | ⟨_, _, ⟨e, _⟩ | ⟨e, _⟩⟩
          · rw [e]; exact hs21
          · rw [e]; exact hs21
          · exact e
        have hw' := win_step hok hs hw hl k1 k2 e
        have hn12 := next_s12 (g := g) (f := f) k1 k2
        obtain ⟨hl', hi'⟩ := ex_val (Q := P1) (hok k) e hl hi (fun _ h => by simp [hx] at h) (fun ha a b t hl2 => by
          have hv := hq.add ha (by simp [hx]) a b t hl2
          have ha' := hl a (by simp [hl2]); have hb' := hl b (by simp [hl2])
          rw [wrap_vb hv]; exact ⟨by have := ha'.1; have := hb'.1; omega, hv⟩)
        have hq' := hq.step e
        have cont : ∀ x', x' ≠ [] → i' = x' ++ (y ++ z) → vexec wrap64 (fetch g k) s l (x ++ (y ++ z')) = .ok f out s' l' (x' ++ (y ++ z')) →
            Mid g M (y ++ z) (o0 ++ T) ∨ T = T2 := by
          intro x' hx' ei hj
          subst ei
          obtain ⟨m2, T3, g1, g2⟩ := run_step h2 hj
          rcases ih _ s' l' x' (o0 ++ out) T1 m2 T3 (hR.go (by simp [hx]) e) hx' hs' hw' hl' hi' hq' hn12.1 hn12.2 e1 g1
            (by rw [List.append_assoc, List.append_assoc, h, ← g2]; exact hap) with h1 | h1
          · left; rw [List.append_assoc, h] at h1; exact h1
          · right; rw [g2, ← h, h1]
        by_cases hr : fetch g k = .readChr
        · cases x with
          | nil => exact absurd rfl hx
          | cons c x' =>
            have hj : ∀ j, vexec wrap64 (fetch g k) s l (c :: x' ++ j) = .ok f out s' l' (x' ++ j) := by
              intro j; rw [hr] at e ⊢; cases e; rfl
            have ei : i' = x' ++ (y ++ z) := by rw [hr] at e; cases e; rfl
            by_cases hx' : x' = []
            · left
              subst hx'
              simp at ei; subst ei
              obtain ⟨m2, T3, g1, g2⟩ := run_step h2 (hj _)
              have hx2 := (ex (hok k) hs e).2
              refine ⟨o0 ++ out, next g k f, s', l', n, T1, by rw [List.append_assoc, h], ?_, e1, ⟨k, f, ⟨by rw [hr]; decide, k2⟩, rfl⟩, .inr hs', ?_, hl'⟩
              · exact hap (o0 ++ out) T1 T3 (by rw [List.append_assoc, h]) (by rw [g2, List.append_assoc])
              · rw [hr] at hx2; simp only [nd, dl] at hx2
                rcases hx2 with ⟨h1, _⟩ | ⟨_, _, ⟨_, h1, _⟩ | ⟨_, _, h1⟩⟩
                · omega
                · omega
                · simp [h1]
            · exact cont x' hx' ei (hj _)
        · obtain ⟨ei, hj⟩ := ex_inp (hok k) hr e
          exact cont x hx ei (hj _)

/-! ### `상` 에서 멈추는 코드로 나누기 -/

/-- `상` 뒤의 출력: 위치와 남은 입력만으로 정해진다. -/
def Tail (g : List (List Char)) (fin T : List Char) : Prop :=
  T = [] ∨ ∃ k i m, i <:+ fin ∧ AK g k ∧ veval wrap64 g m k 21 [] i = some T

/-- g' 은 g 의 `상` 을 `ㅎ` 으로 바꾼 코드이다. -/
structure Cut (g g' : List (List Char)) : Prop where
  sel : ∀ k, fetch g k = .sel 21 → fetch g' k = .halt
  same : ∀ k, fetch g k ≠ .sel 21 → fetch g' k = fetch g k ∧ ∀ f, next g' k f = next g k f

theorem ok_step {g n k s l i f out s' l' i' T} (h : veval wrap64 g n (next g k f) s' l' i' = some T) (e : vexec wrap64 (fetch g k) s l i = .ok f out s' l' i') :
    veval wrap64 g (n+1) k s l i = some (out ++ T) := by simp only [veval, e, h]; rfl

theorem sel_step {k l i} (e : fetch g k = .sel 21) : vexec wrap64 (fetch g k) 0 l i = .ok true [] 21 [] i := by rw [e]; rfl

theorem stay {A o l i f out s' l' i'} (ho : Okay A o) (hn : o ≠ .sel 21) (e : vexec wrap64 o 0 l i = .ok f out s' l' i') : s' = 0 := by
  rcases ho with h | h | h | h | h | h | h | h | ⟨_, h⟩
  · subst h; cases e; rfl
  · subst h; cases e
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases i <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · exact absurd h hn
  · exact (vexec_arith h e).1

theorem suf_ex {A o s l i f out s' l' i'} (ho : Okay A o) (e : vexec wrap64 o s l i = .ok f out s' l' i') : i' <:+ i := by
  by_cases h : o = .readChr
  · subst h; cases i with
    | nil => cases e; exact List.suffix_refl _
    | cons c i => cases e; exact List.suffix_cons _ _
  · rw [(ex_inp ho h e).1]; exact List.suffix_refl _

theorem splitB {g' A} (hc : Cut g g') (hok : ∀ k, Okay A (fetch g k)) : ∀ n k l i T, k.s ≤ 2 → veval wrap64 g n k 0 l i = some T →
    ∃ o T' m, veval wrap64 g' m k 0 l i = some o ∧ T = o ++ T' ∧ Tail g i T' := by
  intro n; induction n with
  | zero => intro k l i T _ h; simp [veval] at h
  | succ n ih =>
    intro k l i T hk h
    by_cases hs : fetch g k = .sel 21
    · obtain ⟨m, T1, h1, h2⟩ := run_step h (sel_step hs)
      refine ⟨[], T, 1, by simp [veval, hc.sel k hs, vexec], rfl, .inr ⟨_, i, m, List.suffix_refl _, ⟨k, true, ⟨by rw [hs]; decide, hk⟩, rfl⟩, by rw [h1, h2]; rfl⟩⟩
    · obtain ⟨c1, c2⟩ := hc.same k hs
      cases e : vexec wrap64 (fetch g k) 0 l i with
      | halt => simp only [veval, e] at h; cases h; exact ⟨[], [], 1, by simp [veval, c1, e], rfl, .inl rfl⟩
      | stuck => simp [veval, e] at h
      | ok f out s' l' i' =>
        have := stay (hok k) hs e; subst this
        obtain ⟨m, T1, h1, h2⟩ := run_step h e
        have h3 : ∃ o T' m, veval wrap64 g' m (next g k f) 0 l' i' = some o ∧ T1 = o ++ T' ∧ Tail g i' T' := by
          simp only [veval, e] at h
          cases e1 : veval wrap64 g n (next g k f) 0 l' i' with
          | none => rw [e1] at h; cases h
          | some T2 => have := veval_det _ _ _ _ _ _ _ _ e1 h1; subst this; exact ih _ _ _ _ (next_s hk) e1
        obtain ⟨o, T', m', a1, a2, a3⟩ := h3
        refine ⟨out ++ o, T', m'+1, ok_step (by rw [c2]; exact a1) (by rw [c1]; exact e), by rw [h2, a2, List.append_assoc], ?_⟩
        rcases a3 with a3 | ⟨k', i2, m2, b1, b2, b3⟩
        · exact .inl a3
        · exact .inr ⟨k', i2, m2, b1.trans (suf_ex (hok k) e), b2, b3⟩

/-- 입력 x 를 읽는 동안 `상` 을 만나거나, 그렇지 않으면 `상` 에서 멈추는 코드로 볼 수 있다. -/
theorem splitS {g' A} (hc : Cut g g') (hok : ∀ k, Okay A (fetch g k)) (fin : List Char) {I0 : List Char} : ∀ n k l x T, Rch g I0 k 0 l (x ++ fin) → 1 ≤ k.s → k.s ≤ 2 →
    veval wrap64 g n k 0 l (x ++ fin) = some T →
    (∃ o k' x', x' ≠ [] ∧ x' <:+ x ∧ (∀ z n T, veval wrap64 g n k 0 l (x ++ z) = some T → ∃ m T', veval wrap64 g m k' 21 [] (x' ++ z) = some T' ∧ T = o ++ T') ∧
      1 ≤ k'.s ∧ k'.s ≤ 2 ∧ Rch g I0 k' 21 [] (x' ++ fin)) ∨
    (∃ o T' m, veval wrap64 g' m k 0 l (x ++ fin) = some o ∧ T = o ++ T' ∧ Tail g fin T') := by
  intro n; induction n with
  | zero => intro k l x T _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro k l x T hR k1 k2 h
    by_cases hx : x = []
    · subst hx; right; exact splitB hc hok _ _ _ _ _ k2 h
    by_cases hs : fetch g k = .sel 21
    · left
      have hn := next_s12 (g := g) (f := true) k1 k2
      exact ⟨[], next g k true, x, hx, List.suffix_refl _, fun z n T h => run_step h (sel_step hs), hn.1, hn.2, hR.go (by simp [hx]) (sel_step hs)⟩
    · obtain ⟨c1, c2⟩ := hc.same k hs
      cases e : vexec wrap64 (fetch g k) 0 l (x ++ fin) with
      | halt => simp only [veval, e] at h; cases h; exact .inr ⟨[], [], 1, by simp [veval, c1, e], rfl, .inl rfl⟩
      | stuck => simp [veval, e] at h
      | ok f out s' l' i' =>
        have := stay (hok k) hs e; subst this
        have hn := next_s12 (g := g) (f := f) k1 k2
        have h3 : ∃ x', x' <:+ x ∧ i' = x' ++ fin ∧ ∀ z, vexec wrap64 (fetch g k) 0 l (x ++ z) = .ok f out 0 l' (x' ++ z) := by
          by_cases hr : fetch g k = .readChr
          · cases x with
            | nil => exact absurd rfl hx
            | cons c x' =>
              refine ⟨x', List.suffix_cons _ _, ?_, ?_⟩
              · rw [hr] at e; cases e; rfl
              · intro z; rw [hr] at e ⊢; cases e; rfl
          · obtain ⟨a, b⟩ := ex_inp (hok k) hr e
            exact ⟨x, List.suffix_refl _, a, fun z => b _⟩
        obtain ⟨x', hx', ei, e'⟩ := h3
        subst ei
        have h4 : ∃ T1, veval wrap64 g n (next g k f) 0 l' (x' ++ fin) = some T1 ∧ T = out ++ T1 := by
          simp only [veval, e] at h
          cases e1 : veval wrap64 g n (next g k f) 0 l' (x' ++ fin) with
          | none => rw [e1] at h; cases h
          | some T1 => rw [e1] at h; simp at h; exact ⟨T1, rfl, h.symm⟩
        obtain ⟨T1, a1, a2⟩ := h4
        rcases ih _ _ _ _ (hR.go (by simp [hx]) e) hn.1 hn.2 a1 with ⟨o, k', x2, d1, d2, d3, d5⟩ | ⟨o, T', m, d1, d2, d3⟩
        · left
          refine ⟨out ++ o, k', x2, d1, d2.trans hx', fun z n T h => ?_, d5⟩
          obtain ⟨m, T1, b1, b2⟩ := run_step h (e' z)
          obtain ⟨m2, T2, b3, b4⟩ := d3 z m T1 b1
          exact ⟨m2, T2, b3, by rw [b2, b4, List.append_assoc]⟩
        · right
          exact ⟨out ++ o, T', m+1, ok_step (by rw [c2]; exact d1) (by rw [c1]; exact e), by rw [a2, d2, List.append_assoc], d3⟩

theorem QA.reach {I0 k s l i} (h : Rch g I0 k s l i) (h0 : QA g start 0 [] I0) : QA g k s l i := by
  induction h with
  | st => exact h0
  | go _ _ e ih => exact ih.step e

end Aheui
