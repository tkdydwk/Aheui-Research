import PasA
import PasB
/-! # 통로와 큐를 쓰는 두 실행
  두 숫자 a, b 의 자리만 다른 두 입력을 나란히 돌린다. (a, b) 는 (2, 4) 이거나 (4, 6) 이다.
  갈라지지 않은 채로 a 나 b 를 찍으면 한쪽이 틀리고, 찍기 전에 버리면 끝낼 수 없다. 남는 것은 두 숫자가 모두 통로에 놓이는 때뿐이다(`Rs`). -/
set_option linter.unusedSectionVars false
namespace Aheui.Quot
open Wall

/-- 숫자를 막 넣은 때에 그 위에 놓이는 것은 그 숫자와 0, 1 뿐이다. -/
def ch0 (a b l0 : Nat) (tb : List (Ky × List Ky)) : Bool := tb.all fun e => !ke e.1 (l0, a, b) || e.2.all fun w => decide (l0 < w.1) || decide (w.2 = ((a : Int), (b : Int)) ∨ w.2.1 = w.2.2 ∧ 0 ≤ w.2.1 ∧ w.2.1 ≤ 1)
theorem ch0_of {a b l0 tb} (h : ch0 a b l0 tb = true) {u : Ky} (hu : Rn tb (l0, a, b) u) (e : u.1 ≤ l0) : u.2 = ((a : Int), (b : Int)) ∨ u.2.1 = u.2.2 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ 1 := by
  obtain ⟨l, h1, h2⟩ := hu
  have := List.all_eq_true.1 h _ h1
  rw [ke_iff.2 rfl] at this
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  exact (this u h2).resolve_left (by omega)
theorem A0 : ch0 50 52 1 tA = true := by decide +kernel
theorem B0 : ch0 52 54 3 tB = true := by decide +kernel

/-- 숫자를 읽기 전에 통로에 있을 수 있는 값: a, b 로 나눈 몫이 같다. -/
def E1 (a : Nat) (z : Int × Int) : Prop := z.1 = z.2 ∧ (0 ≤ z.1 ∧ z.1 < a ∨ 55 ≤ z.1 ∧ z.1 ≤ 57)
def Ag (a b : Nat) (z : Int × Int) : Prop := z.1.natAbs ≤ 57 ∧ z.2.natAbs ≤ 57 ∧ (z.1.natAbs = a ↔ z.2.natAbs = b) ∧ (z.1.natAbs = b ↔ z.2.natAbs = a)
inductive Cp (a b l0 : Nat) (K : Ky → Prop) (R : Ky → Ky → Prop) (t : Nat) : Nat → List (Int × Int) → Prop where
  | base {τ v D} : τ ≤ t → R (l0, a, b) (τ, v) → Ra a b v → (∀ d ∈ D, E1 a d) → Cp a b l0 K R t τ (v :: D)
  | up {τ τ' v u l} : Cp a b l0 K R t τ (v :: l) → R (τ, v) (τ', u) → τ' ≤ t → Cp a b l0 K R t τ' (u :: v :: l)
/-- 통로의 모습. μ 는 마지막에 넣은 글자의 번호이다. 숫자를 막 넣은 때에는 다시 꺼낼 수 있다. -/
def Ps (a b l0 : Nat) (cs : List (Nat × Int)) (K : Ky → Prop) (R : Ky → Ky → Prop) (μ : Nat) (l : List (Int × Int)) (la : Int × Int) : Prop :=
  (μ = l0 ∧ la = ((a : Int), (b : Int)) ∧ ((∀ z ∈ l, E1 a z) ∨ ∃ τ, Cp a b l0 K R μ τ l)) ∨ l0 < μ ∧ (∃ c, (μ, c) ∈ cs ∧ la = (c, c)) ∧ ∃ τ, Cp a b l0 K R μ τ l
def Lp (a b : Nat) (l : List (Int × Int)) (la : Int × Int) : Prop := (∀ z ∈ l, z.1.natAbs ≠ a ∧ z.2.natAbs ≠ b) ∧ la.1.natAbs ≠ a ∧ la.2.natAbs ≠ b

theorem dvr_tab : ∀ z < 58, ((z < 50 ∨ 55 ≤ z) → ((z : Nat) : Int).fdiv 50 = ((z : Nat) : Int).fdiv 52 ∧ (((z : Nat) : Int).fdiv 50 = 0 ∨ ((z : Nat) : Int).fdiv 50 = 1)) ∧
    ((z < 52 ∨ 55 ≤ z) → ((z : Nat) : Int).fdiv 52 = ((z : Nat) : Int).fdiv 54 ∧ (((z : Nat) : Int).fdiv 52 = 0 ∨ ((z : Nat) : Int).fdiv 52 = 1)) := by decide

section
variable {a b l0 : Nat} {cs : List (Nat × Int)} {K : Ky → Prop} {R : Ky → Ky → Prop} (tb : Tb a b l0 cs K R) (hab : a = 50 ∧ b = 52 ∨ a = 52 ∧ b = 54) (hcs : ∀ c ∈ cs, Eg a b (c.2, c.2))
variable (h00 : ∀ {u : Ky}, R (l0, a, b) u → u.1 ≤ l0 → u.2 = ((a : Int), (b : Int)) ∨ u.2.1 = u.2.2 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ 1)
variable {t τ μ : Nat} {u v z la : Int × Int} {l : List (Int × Int)}
include hab

theorem E1.eg (h : E1 a z) (hb : z.1.natAbs ≠ b) : Eg a b z := by unfold E1 at h; unfold Eg; omega
theorem E1.ne (h : E1 a z) : z.1.natAbs ≠ a ∧ z.2.natAbs ≠ b := by unfold E1 at h; omega
theorem E1.dvr (h : E1 a z) : E1 a (dv z ((a : Int), (b : Int))) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2; subst h1
  have t := dvr_tab x.toNat (by omega)
  rw [show ((x.toNat : Nat) : Int) = x by omega] at t
  unfold E1 dv
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := t.1 (by omega); refine ⟨this.1, ?_⟩; show 0 ≤ x.fdiv 50 ∧ x.fdiv 50 < _ ∨ _; omega
  · have := t.2 (by omega); refine ⟨this.1, ?_⟩; show 0 ≤ x.fdiv 52 ∧ x.fdiv 52 < _ ∨ _; omega
theorem E1.dv (hu : E1 a u) (hv : E1 a v) (h0 : u.1 ≠ 0) : E1 a (dv v u) := by
  obtain ⟨a1, a2⟩ := hu; obtain ⟨b1, b2⟩ := hv
  have ds := div_small (a := u.1) (b := v.1) (by omega) (by omega) h0
  have nn : 0 ≤ v.1.fdiv u.1 := Int.fdiv_nonneg (by omega) (by omega)
  refine ⟨by show v.1.fdiv u.1 = v.2.fdiv u.2; rw [a1, b1], ?_⟩
  show 0 ≤ v.1.fdiv u.1 ∧ v.1.fdiv u.1 < a ∨ 55 ≤ v.1.fdiv u.1 ∧ v.1.fdiv u.1 ≤ 57
  omega
theorem Ra.ne0 (h : Ra a b z) : z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1.natAbs = a ∧ z.2.natAbs = b := by rcases h with rfl | rfl <;> simp only <;> omega
theorem Eg.ag (h : Eg a b z) : Ag a b z := by unfold Eg at h; unfold Ag; omega
theorem Ra.ag (h : Ra a b z) : Ag a b z := by have := Ra.ne0 hab h; unfold Ag; omega
theorem Ag.sw (h : Ag a b (Sw z)) : Ag a b z := by unfold Ag Sw at h; unfold Ag; simp only at h; omega
theorem Da.ag (h : Da a b z) : Ag a b z := by
  rcases h with h | h | h
  · unfold Ag; omega
  · exact Ra.ag hab h
  · exact Eg.ag hab h
/-- a 를 다른 것으로 나누거나 a 로 나누면 a 가 없어진다. -/
theorem lost_dv (hv : v.1.natAbs ≤ 57) (hv' : v.2.natAbs ≤ 57) (h : Ra a b u) : (dv v u).1.natAbs ≤ 29 ∧ (dv v u).2.natAbs ≤ 29 := by
  have := Ra.ne0 hab h
  exact ⟨dv_big (by omega) hv this.1 (by omega), dv_big (by omega) hv' this.2.1 (by omega)⟩

theorem Cp.ne (h : Cp a b l0 K R t τ l) : ∃ v l', l = v :: l' := by cases h <;> exact ⟨_, _, rfl⟩
theorem Cp.mono {t'} (h : Cp a b l0 K R t τ l) (ht : t ≤ t') : Cp a b l0 K R t' τ l := by
  induction h with
  | base a b c d => exact .base (by omega) b c d
  | up _ b c ih => exact .up ih b (by omega)
include tb
theorem Cp.top (h : Cp a b l0 K R t τ (v :: l)) : K (τ, v) ∧ τ ≤ t ∧ (v.1 = 0 ↔ v.2 = 0) := by
  cases h with
  | base a b c d => exact ⟨tb.key b, a, by have := Ra.ne0 hab c; omega⟩
  | up a b c => exact ⟨tb.key b, c, tb.zero b⟩
theorem Cp.mem (h : Cp a b l0 K R t τ l) : (∃ z ∈ l, Ra a b z) ∧ ∀ z ∈ l, E1 a z ∨ Da a b z ∧ (t ≤ 2 → 0 ≤ z.1 ∧ z.1 ≤ 50) := by
  induction h with
  | base a b c d =>
    refine ⟨⟨_, by simp, c⟩, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inr ⟨.inr (.inl c), fun h => tb.pos b (by simp only; omega)⟩
    · exact .inl (d z hz)
  | up a b c ih =>
    obtain ⟨⟨z, h1, h2⟩, h3⟩ := ih
    refine ⟨⟨z, by simp only [List.mem_cons] at h1 ⊢; exact .inr h1, h2⟩, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inr ⟨tb.dig b, fun h => tb.pos b (by simp only; omega)⟩
    · exact h3 z hz

theorem Ps.has (h : Ps a b l0 cs K R μ l la) : (∃ z ∈ l, Ra a b z) ∨ Ra a b la := by
  rcases h with ⟨_, h, _⟩ | ⟨_, _, _, h⟩
  · exact .inr (.inl h)
  · exact .inl (Cp.mem tb hab h).1
theorem Ps.low (h : Ps a b l0 cs K R μ l la) : l0 ≤ μ := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
theorem Ps.zero (h : Ps a b l0 cs K R μ (v :: l) la) : v.1 = 0 ↔ v.2 = 0 := by
  rcases h with ⟨_, _, h | ⟨_, h⟩⟩ | ⟨_, _, _, h⟩
  · rw [(h v (by simp)).1]
  · exact (Cp.top tb hab h).2.2
  · exact (Cp.top tb hab h).2.2
omit tb in
theorem lp_of {D} (hla : ∃ c, (μ, c) ∈ cs ∧ la = (c, c)) (hcs : ∀ c ∈ cs, Eg a b (c.2, c.2)) (h : ∀ d ∈ D, d.1.natAbs ≠ a ∧ d.2.natAbs ≠ b) : Lp a b D la := by
  obtain ⟨c, h1, rfl⟩ := hla
  have := hcs _ h1; unfold Eg at this
  exact ⟨h, this.2.2.1, this.2.2.2⟩
include hcs
theorem Ps.tail (h : Ps a b l0 cs K R μ (v :: l) la) : Ps a b l0 cs K R μ l la ∨ Lp a b l la := by
  rcases h with ⟨h1, h2, h | ⟨_, h⟩⟩ | ⟨h1, h2, _, h⟩
  · exact .inl (.inl ⟨h1, h2, .inl fun z hz => h z (by simp [hz])⟩)
  · cases h with
    | base _ _ _ d => exact .inl (.inl ⟨h1, h2, .inl d⟩)
    | up a _ _ => exact .inl (.inl ⟨h1, h2, .inr ⟨_, a⟩⟩)
  · cases h with
    | base _ _ _ d => exact .inr (lp_of hab h2 hcs fun z hz => E1.ne hab (d z hz))
    | up a _ _ => exact .inl (.inr ⟨h1, h2, _, a⟩)
theorem Ps.dup (h : Ps a b l0 cs K R μ (v :: l) la) : Ps a b l0 cs K R μ (la :: v :: l) la := by
  rcases h with ⟨rfl, rfl, h | ⟨_, h⟩⟩ | ⟨h1, ⟨c, h2, rfl⟩, _, h⟩
  · exact .inl ⟨rfl, rfl, .inr ⟨_, .base (Nat.le_refl _) (tb.rt tb.root rfl) (.inl rfl) h⟩⟩
  · have k := Cp.top tb hab h
    have := tb.low k.1
    exact .inl ⟨rfl, rfl, .inr ⟨_, .up h (tb.rt k.1 (by simp only at this ⊢; omega)) (Nat.le_refl _)⟩⟩
  · have k := Cp.top tb hab h
    exact .inr ⟨h1, ⟨c, h2, rfl⟩, _, .up h (tb.ch k.1 h2 k.2.1) (Nat.le_refl _)⟩
include h00
theorem Cp.op (h : Cp a b l0 K R μ τ (u :: v :: l)) (h0 : u.1 ≠ 0) :
    (∃ τ', Cp a b l0 K R μ τ' (dv v u :: l)) ∨ (∀ z ∈ dv v u :: l, z.1.natAbs ≠ a ∧ z.2.natAbs ≠ b) ∧ (μ = l0 → ∀ z ∈ dv v u :: l, E1 a z) := by
  have top0 : ∀ {v τ}, R (l0, a, b) (τ, v) → τ ≤ μ → μ = l0 → v = ((a : Int), (b : Int)) ∨ E1 a v := fun {v τ} h1 h2 h3 => by
    rcases h00 h1 (by simp only; omega) with q | q
    · exact .inl q
    · simp only at q; right; unfold E1; omega
  cases h with
  | base h1 h2 h3 h4 =>
    have hv := h4 v (by simp)
    refine .inr ⟨fun z hz => ?_, fun hμ z hz => ?_⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · have := lost_dv hab (v := v) (by unfold E1 at hv; omega) (by unfold E1 at hv; omega) h3; omega
      · exact E1.ne hab (h4 z (by simp [hz]))
    · rcases List.mem_cons.1 hz with rfl | hz
      · rcases top0 h2 h1 hμ with rfl | q
        · exact E1.dvr hab hv
        · have := E1.ne hab q; have := Ra.ne0 hab h3; omega
      · exact h4 z (by simp [hz])
  | up h1 h2 h3 =>
    cases h1 with
    | up a' b' c' => exact .inl ⟨_, .up a' (tb.comb b' h2 h0) h3⟩
    | base a' b' c' d' =>
      have r := tb.comb b' h2 h0
      by_cases hr : Ra a b (dv v u)
      · exact .inl ⟨_, .base h3 r hr d'⟩
      · refine .inr ⟨fun z hz => ?_, fun hμ z hz => ?_⟩
        · rcases List.mem_cons.1 hz with rfl | hz
          · rcases tb.dig r with q | q | q
            · simp only at q; unfold dv; simp only; omega
            · exact absurd q hr
            · unfold Eg at q; unfold dv; simp only at q ⊢; omega
          · exact E1.ne hab (d' z hz)
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact (top0 r h3 hμ).resolve_left fun q => hr (.inl q)
          · exact d' z hz
theorem Ps.op (h : Ps a b l0 cs K R μ (u :: v :: l) la) (h0 : u.1 ≠ 0) : Ps a b l0 cs K R μ (dv v u :: l) la ∨ Lp a b (dv v u :: l) la := by
  rcases h with ⟨h1, h2, h | ⟨_, h⟩⟩ | ⟨h1, h2, _, h⟩
  · refine .inl (.inl ⟨h1, h2, .inl fun z hz => ?_⟩)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact E1.dv hab (h u (by simp)) (h v (by simp)) h0
    · exact h z (by simp [hz])
  · rcases Cp.op tb hab hcs h00 h h0 with q | ⟨_, q⟩
    · exact .inl (.inl ⟨h1, h2, .inr q⟩)
    · exact .inl (.inl ⟨h1, h2, .inl (q h1)⟩)
  · rcases Cp.op tb hab hcs h00 h h0 with q | ⟨q, _⟩
    · exact .inl (.inr ⟨h1, h2, q⟩)
    · exact .inr (lp_of hab h2 hcs q)
theorem Ps.rd {μ' c} (h : Ps a b l0 cs K R μ l la) (h1 : μ ≤ μ') (h2 : l0 < μ') (hc : (μ', c) ∈ cs) : Ps a b l0 cs K R μ' ((c, c) :: l) (c, c) ∨ Lp a b ((c, c) :: l) (c, c) := by
  have ec : c.natAbs ≠ a ∧ c.natAbs ≠ b := by have := hcs _ hc; unfold Eg at this; simp only at this; omega
  have up : (∃ τ, Cp a b l0 K R μ τ l) → Ps a b l0 cs K R μ' ((c, c) :: l) (c, c) := fun ⟨_, h⟩ => by
    obtain ⟨v, l', rfl⟩ := Cp.ne hab h
    have k := Cp.top tb hab h
    exact .inr ⟨h2, ⟨c, hc, rfl⟩, _, .up (Cp.mono hab h h1) (tb.ch k.1 hc (by have := k.2.1; simp only; omega)) (Nat.le_refl _)⟩
  rcases h with ⟨_, _, h | h⟩ | ⟨_, _, h⟩
  · refine .inr ⟨fun z hz => ?_, ec⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ec
    · exact E1.ne hab (h z hz)
  · exact .inl (up h)
  · exact .inl (up h)
theorem Ps.ag (h : Ps a b l0 cs K R μ l la) : (∀ z ∈ l, Ag a b z) ∧ Ag a b la := by
  have e1 : ∀ z, E1 a z → Ag a b z := fun z h => by unfold E1 at h; unfold Ag; omega
  have cp : ∀ {τ}, Cp a b l0 K R μ τ l → ∀ z ∈ l, Ag a b z := fun h z hz => ((Cp.mem tb hab h).2 z hz).elim (e1 z) fun q => Da.ag hab q.1
  rcases h with ⟨_, rfl, h | ⟨_, h⟩⟩ | ⟨_, ⟨c, hc, rfl⟩, _, h⟩
  · exact ⟨fun z hz => e1 z (h z hz), Ra.ag hab (.inl rfl)⟩
  · exact ⟨cp h, Ra.ag hab (.inl rfl)⟩
  · exact ⟨cp h, Eg.ag hab (hcs _ hc)⟩

/-! ### 통로: 두 숫자 가운데 많아야 하나가 있다 -/
/-- t 글자를 읽었을 때의 통로. y 는 둘째 숫자의 번호이다. -/
def Pp (a b l0 y : Nat) (cs : List (Nat × Int)) (K : Ky → Prop) (R : Ky → Ky → Prop) (t : Nat) (l : List (Int × Int)) (la : Int × Int) : Prop :=
  ((∀ z ∈ l, Eg a b z ∧ (t ≤ y → E1 a z)) ∧ Eg a b la ∧ (t ≤ y → E1 a la)) ∨
  (∃ μ, (μ ≤ 9 ∧ (t < 8 → μ ≤ t)) ∧ Ps a b l0 cs K R μ l la) ∨ (y < t ∧ ∃ μ, (μ ≤ 9 ∧ (t < 8 → μ ≤ t)) ∧ Ps a b l0 cs K R μ (l.map Sw) (Sw la))
/-- 첫 실행에서 숫자 하나가 통로에서 없어졌다. -/
def Lq (a b : Nat) (l : List (Int × Int)) (la : Int × Int) (l' : List (Int × Int)) (la' : Int × Int) : Prop :=
  ∃ c, (c = a ∨ c = b) ∧ ((∃ z ∈ l, z.1.natAbs = c) ∨ la.1.natAbs = c) ∧ (∀ z ∈ l', z.1.natAbs ≠ c) ∧ la'.1.natAbs ≠ c
variable {y : Nat} {l' : List (Int × Int)} {la' : Int × Int}
theorem lq_of (h : Ps a b l0 cs K R μ l la) (h' : Lp a b l' la') : Lq a b l la l' la' := by
  refine ⟨a, .inl rfl, ?_, fun z hz => (h'.1 z hz).1, h'.2.1⟩
  exact (Ps.has tb hab h).imp (fun ⟨z, h1, h2⟩ => ⟨z, h1, (Ra.ne0 hab h2).2.2.1⟩) fun h => (Ra.ne0 hab h).2.2.1
theorem lq_sw (h : Ps a b l0 cs K R μ (l.map Sw) (Sw la)) (h' : Lp a b (l'.map Sw) (Sw la')) : Lq a b l la l' la' := by
  refine ⟨b, .inr rfl, ?_, fun z hz => (h'.1 (Sw z) (List.mem_map_of_mem hz)).2, h'.2.2⟩
  refine (Ps.has tb hab h).imp (fun ⟨z, h1, h2⟩ => ?_) fun h => (Ra.ne0 hab h).2.2.2
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h1
  exact ⟨x, hx, (Ra.ne0 hab h2).2.2.2⟩
theorem Pp.tail (h : Pp a b l0 y cs K R t (v :: l) la) : Pp a b l0 y cs K R t l la ∨ Lq a b (v :: l) la l la := by
  rcases h with ⟨h, h'⟩ | ⟨μ, m, h⟩ | ⟨ht, μ, m, h⟩
  · exact .inl (.inl ⟨fun z hz => h z (by simp [hz]), h'⟩)
  · exact (Ps.tail tb hab hcs h).imp (fun q => .inr (.inl ⟨μ, m, q⟩)) (lq_of tb hab hcs h00 h)
  · exact (Ps.tail (v := Sw v) (l := l.map Sw) tb hab hcs h).imp (fun q => .inr (.inr ⟨ht, μ, m, q⟩)) (lq_sw (l := v :: l) tb hab hcs h00 h)
theorem Pp.dup (h : Pp a b l0 y cs K R t (v :: l) la) : Pp a b l0 y cs K R t (la :: v :: l) la := by
  rcases h with ⟨h, h'⟩ | ⟨μ, m, h⟩ | ⟨ht, μ, m, h⟩
  · refine .inl ⟨fun z hz => ?_, h'⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h'
    · exact h z hz
  · exact .inr (.inl ⟨μ, m, Ps.dup tb hab hcs h⟩)
  · exact .inr (.inr ⟨ht, μ, m, Ps.dup (v := Sw v) (l := l.map Sw) tb hab hcs h⟩)
theorem Pp.zero (h : Pp a b l0 y cs K R t (v :: l) la) : v.1 = 0 ↔ v.2 = 0 := by
  rcases h with ⟨h, _⟩ | ⟨μ, m, h⟩ | ⟨ht, μ, m, h⟩
  · rw [(h v (by simp)).1.1]
  · exact Ps.zero tb hab h
  · exact (Ps.zero (v := Sw v) (l := l.map Sw) tb hab h).symm
omit tb hab hcs h00 in
theorem Eg.dv (hu : Eg a b u) (hv : Eg a b v) (h0 : u.1 ≠ 0) (ha : 48 ≤ a ∧ 48 ≤ b) : Eg a b (dv v u) := by
  obtain ⟨a1, a2, a3, a4⟩ := hu; obtain ⟨b1, b2, b3, b4⟩ := hv
  have ds := div_small a2 b2 h0
  exact ⟨by show v.1.fdiv u.1 = v.2.fdiv u.2; rw [a1, b1], ds.1, by show (v.1.fdiv u.1).natAbs ≠ a; omega, by show (v.1.fdiv u.1).natAbs ≠ b; omega⟩
theorem Pp.op (h : Pp a b l0 y cs K R t (u :: v :: l) la) (h0 : u.1 ≠ 0) : Pp a b l0 y cs K R t (dv v u :: l) la ∨ Lq a b (u :: v :: l) la (dv v u :: l) la := by
  have h0' : u.2 ≠ 0 := fun e => h0 ((Pp.zero tb hab hcs h00 h).2 e)
  rcases h with ⟨h, h'⟩ | ⟨μ, m, h⟩ | ⟨ht, μ, m, h⟩
  · refine .inl (.inl ⟨fun z hz => ?_, h'⟩)
    have hu := h u (by simp); have hv := h v (by simp)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨hu.1.dv hv.1 h0 (by omega), fun q => E1.dv hab (hu.2 q) (hv.2 q) h0⟩
    · exact h z (by simp [hz])
  · exact (Ps.op tb hab hcs h00 h h0).imp (fun q => .inr (.inl ⟨μ, m, q⟩)) (lq_of tb hab hcs h00 h)
  · exact (Ps.op (u := Sw u) (v := Sw v) (l := l.map Sw) tb hab hcs h00 h h0').imp (fun q => .inr (.inr ⟨ht, μ, m, q⟩)) (lq_sw (l := u :: v :: l) (l' := dv v u :: l) tb hab hcs h00 h)
theorem Pp.ag (h : Pp a b l0 y cs K R t l la) : (∀ z ∈ l, Ag a b z) ∧ Ag a b la := by
  rcases h with ⟨h, h'⟩ | ⟨μ, m, h⟩ | ⟨ht, μ, m, h⟩
  · exact ⟨fun z hz => Eg.ag hab (h z hz).1, Eg.ag hab h'.1⟩
  · exact Ps.ag tb hab hcs h00 h
  · have := Ps.ag tb hab hcs h00 h
    exact ⟨fun z hz => Ag.sw hab (this.1 (Sw z) (List.mem_map_of_mem hz)), Ag.sw hab this.2⟩
/-- 두 실행에서 같은 글자를 읽는다. -/
theorem Pp.rd {t' μ' c} (h : Pp a b l0 y cs K R t l la) (h1 : t < 8 ∧ t' = t + 1 ∧ μ' = t + 1 ∨ t = 8 ∧ t' = 8 ∧ μ' = 9) (hl : l0 < μ') (hc : (μ', c) ∈ cs) (he : t' ≤ y → E1 a (c, c)) :
    Pp a b l0 y cs K R t' ((c, c) :: l) (c, c) ∨ Lq a b l la ((c, c) :: l) (c, c) := by
  have m' : ∀ {μ}, (μ ≤ 9 ∧ (t < 8 → μ ≤ t)) → μ ≤ μ' ∧ (μ' ≤ 9 ∧ (t' < 8 → μ' ≤ t')) := fun h => by omega
  rcases h with ⟨h, h'⟩ | ⟨μ, m, h⟩ | ⟨ht, μ, m, h⟩
  · refine .inl (.inl ⟨fun z hz => ?_, hcs _ hc, he⟩)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨hcs _ hc, he⟩
    · exact ⟨(h z hz).1, fun q => (h z hz).2 (by omega)⟩
  · exact (Ps.rd tb hab hcs h00 h (m' m).1 hl hc).imp (fun q => .inr (.inl ⟨μ', (m' m).2, q⟩)) (lq_of tb hab hcs h00 h)
  · exact (Ps.rd tb hab hcs h00 h (m' m).1 hl hc).imp (fun q => .inr (.inr ⟨by omega, μ', (m' m).2, q⟩)) (lq_sw (l' := (c, c) :: l) tb hab hcs h00 h)
end
end Aheui.Quot
