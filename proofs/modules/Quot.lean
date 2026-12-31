import Swap2
import Sieve
import TabQ
/-! # `나` 와 다른 저장 공간: 2 와 6 을 알아볼 수 없다
  입력 `3⏎2⏎6⏎0⏎` 과 `3⏎6⏎2⏎0⏎` 을 나란히 돌린다. 정답은 같다.
  스택에 든 2 (둘째 실행에서는 6) 위에는 그 사본과 나중에 읽은 글자로 만든 값만 놓인다. 그 값들은 표 `tb` 가 전부이고, 표에는 한쪽만 0 인 짝이 없다. 그래서 두 실행이 갈라지지 않는다. -/
set_option linter.unusedSectionVars false
namespace Aheui.Quot
open Wall

/-! ### 표 -/
def ke (a b : Ky) : Bool := a.1 == b.1 && a.2.1 == b.2.1 && a.2.2 == b.2.2
theorem ke_iff {a b : Ky} : ke a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp [ke, and_assoc]
def has (l : List Ky) (u : Ky) : Bool := l.any (ke u)
theorem has_iff {l u} : has l u = true ↔ u ∈ l := by
  simp only [has, List.any_eq_true, ke_iff]; exact ⟨fun ⟨x, h, e⟩ => e ▸ h, fun h => ⟨u, h, rfl⟩⟩
/-- 뿌리: 2 와 6 -/
def Rt (z : Int × Int) : Prop := z = (50, 54) ∨ z = (-50, -54)
instance {z} : Decidable (Rt z) := by unfold Rt; infer_instance
def Dg (z : Int × Int) : Prop := z.1.natAbs ≤ 49 ∧ z.2.natAbs ≤ 49 ∨ Rt z
instance {z} : Decidable (Dg z) := by unfold Dg; infer_instance
def chk : Bool := tb.all fun e => decide (3 ≤ e.1.1) && has e.2 e.1 && has e.2 (8, -1, -1) &&
  (decide (3 < e.1.1) || has e.2 (4, 10, 10)) && (decide (5 < e.1.1) || has e.2 (6, 10, 10)) && (decide (6 < e.1.1) || has e.2 (7, 48, 48)) && (decide (7 < e.1.1) || has e.2 (8, 10, 10)) &&
  e.2.all fun w => decide (w.2.1 = 0 ↔ w.2.2 = 0) && decide (Dg w.2) && (tb.any fun e' => ke e'.1 w) &&
    tb.all fun e' => !ke e'.1 w || e'.2.all fun u => decide (u.2.1 = 0) || has e.2 (u.1, w.2.1.fdiv u.2.1, w.2.2.fdiv u.2.2)
theorem tb_ok : chk = true := by decide +kernel
theorem roots : ∀ t < 9, 3 ≤ t → tb.any (fun e => ke e.1 (t, 50, 54)) = true := by decide +kernel

def Key (v : Ky) : Prop := ∃ l, (v, l) ∈ tb
/-- u 는 v 바로 위에 놓일 수 있다. -/
def R (v u : Ky) : Prop := ∃ l, (v, l) ∈ tb ∧ u ∈ l

theorem tb_at {v l} (h : (v, l) ∈ tb) : (3 ≤ v.1 ∧ v ∈ l ∧ (8, -1, -1) ∈ l ∧ (v.1 ≤ 3 → (4, 10, 10) ∈ l) ∧ (v.1 ≤ 5 → (6, 10, 10) ∈ l) ∧ (v.1 ≤ 6 → (7, 48, 48) ∈ l) ∧ (v.1 ≤ 7 → (8, 10, 10) ∈ l)) ∧
    ∀ w ∈ l, (w.2.1 = 0 ↔ w.2.2 = 0) ∧ Dg w.2 ∧ Key w ∧ ∀ u, R w u → u.2.1 ≠ 0 → (u.1, w.2.1.fdiv u.2.1, w.2.2.fdiv u.2.2) ∈ l := by
  have := List.all_eq_true.1 tb_ok _ h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, has_iff, List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := this
  refine ⟨⟨a1, a2, a3, fun q => a4.resolve_left (by omega), fun q => a5.resolve_left (by omega), fun q => a6.resolve_left (by omega), fun q => a7.resolve_left (by omega)⟩, fun w hw => ?_⟩
  obtain ⟨⟨⟨b1, b2⟩, ⟨e, b3, b3'⟩⟩, b4⟩ := a8 w hw
  refine ⟨b1, b2, ⟨e.2, by rw [← ke_iff.1 b3']; exact b3⟩, fun u ⟨l', c1, c2⟩ h0 => ?_⟩
  rcases b4 _ c1 with q | q
  · rw [ke_iff.2 rfl] at q; cases q
  · exact (q u c2).resolve_left h0

theorem R.low {v u} (h : R v u) : 3 ≤ v.1 := by obtain ⟨l, a, _⟩ := h; exact (tb_at a).1.1
theorem Key.low {v} (h : Key v) : 3 ≤ v.1 := by obtain ⟨l, a⟩ := h; exact (tb_at a).1.1
theorem Key.dup {v} (h : Key v) : R v v := by obtain ⟨l, a⟩ := h; exact ⟨l, a, (tb_at a).1.2.1⟩
theorem R.zero {v u} (h : R v u) : u.2.1 = 0 ↔ u.2.2 = 0 := by obtain ⟨l, a, b⟩ := h; exact ((tb_at a).2 u b).1
theorem R.dig {v u} (h : R v u) : Dg u.2 := by obtain ⟨l, a, b⟩ := h; exact ((tb_at a).2 u b).2.1
theorem R.key {v u} (h : R v u) : Key u := by obtain ⟨l, a, b⟩ := h; exact ((tb_at a).2 u b).2.2.1
theorem R.comb {v w u} (h : R v w) (h' : R w u) (h0 : u.2.1 ≠ 0) : R v (u.1, w.2.1.fdiv u.2.1, w.2.2.fdiv u.2.2) := by
  obtain ⟨l, a, b⟩ := h; exact ⟨l, a, ((tb_at a).2 w b).2.2.2 u h' h0⟩
/-- 다음에 읽는 글자 -/
def nxc (t : Nat) : Int := if t = 6 then 48 else if t < 8 then 10 else -1
theorem Key.chr {v} (h : Key v) {t} (ht : v.1 ≤ t) (h4 : t ≠ 4) (h8 : t ≤ 8) : R v (min (t+1) 8, nxc t, nxc t) := by
  obtain ⟨l, a⟩ := h; have := (tb_at a).1
  have h3 := this.1
  rcases (by omega : t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8) with e | e | e | e | e <;> subst e
  · exact ⟨l, a, this.2.2.2.1 ht⟩
  · exact ⟨l, a, this.2.2.2.2.1 ht⟩
  · exact ⟨l, a, this.2.2.2.2.2.1 ht⟩
  · exact ⟨l, a, this.2.2.2.2.2.2 ht⟩
  · exact ⟨l, a, this.2.2.1⟩
theorem key_rt {t} (h : 3 ≤ t) (h' : t ≤ 8) : Key (t, 50, 54) := by
  obtain ⟨e, a, b⟩ := List.any_eq_true.1 (roots t (by omega) h); exact ⟨e.2, by rw [← ke_iff.1 b]; exact a⟩

/-! ### 스택 하나 -/
/-- 두 실행에서 같고 2 도 6 도 아닌 값 -/
def E0 (z : Int × Int) : Prop := z.1 = z.2 ∧ z.1.natAbs ≤ 57 ∧ z.1.natAbs ≠ 50 ∧ z.1.natAbs ≠ 54
abbrev dv (v u : Int × Int) : Int × Int := (v.1.fdiv u.1, v.2.fdiv u.2)
/-- 맨 위의 시각이 τ 인 스택: 뿌리 위에는 표에 있는 것만 있다. -/
inductive Ch (t : Nat) : Nat → List (Int × Int) → Prop where
  | base {τ v D} : τ ≤ t → Key (τ, v) → Rt v → (∀ d ∈ D, E0 d) → Ch t τ (v :: D)
  | up {τ τ' v u l} : Ch t τ (v :: l) → R (τ, v) (τ', u) → τ' ≤ t → Ch t τ' (u :: v :: l)
/-- 2 가 없어졌다. -/
def Lost (l : List (Int × Int)) : Prop := ∀ z ∈ l, z.1.natAbs ≠ 50 ∧ z.2.natAbs ≠ 54
theorem E0.lost {l} (h : ∀ z ∈ l, E0 z) : Lost l := fun z hz => by have := h z hz; unfold E0 at this; omega
variable {t τ : Nat} {u v : Int × Int} {l : List (Int × Int)}

theorem Ch.top (h : Ch t τ (v :: l)) : Key (τ, v) ∧ τ ≤ t ∧ Dg v ∧ (v.1 = 0 ↔ v.2 = 0) := by
  cases h with
  | base a b c d => exact ⟨b, a, .inr c, by rcases c with rfl | rfl <;> decide⟩
  | up a b c => exact ⟨b.key, c, b.dig, b.zero⟩
theorem Ch.ne (h : Ch t τ l) : ∃ v l', l = v :: l' := by cases h <;> exact ⟨_, _, rfl⟩
theorem Ch.mono {t'} (h : Ch t τ l) (ht : t ≤ t') : Ch t' τ l := by
  induction h with
  | base a b c d => exact .base (by omega) b c d
  | up _ b c ih => exact .up ih b (by omega)
theorem Ch.dup (h : Ch t τ (v :: l)) : Ch t τ (v :: v :: l) := .up h h.top.1.dup h.top.2.1
theorem Ch.rd (h : Ch t τ l) (h4 : t ≠ 4) (h8 : t ≤ 8) : ∃ τ', Ch (min (t+1) 8) τ' ((nxc t, nxc t) :: l) := by
  obtain ⟨v, l', rfl⟩ := h.ne
  exact ⟨_, .up (h.mono (by omega)) (h.top.1.chr h.top.2.1 h4 h8) (Nat.le_refl _)⟩
theorem Ch.tail (h : Ch t τ (v :: l)) : Lost l ∨ ∃ τ', Ch t τ' l := by
  cases h with
  | base a b c d => exact .inl (E0.lost d)
  | up a b c => exact .inr ⟨_, a⟩
theorem Ch.op (h : Ch t τ (u :: v :: l)) (h0 : u.1 ≠ 0) : Lost (dv v u :: l) ∨ ∃ τ', Ch t τ' (dv v u :: l) := by
  cases h with
  | base a b c d =>
    have hv := d v (by simp); obtain ⟨v1, v2⟩ := v
    unfold E0 at hv; simp only at hv
    have f1 : (v1.fdiv u.1).natAbs ≤ 29 := dv_big (by rcases c with rfl | rfl <;> decide) hv.2.1 h0 (by rcases c with rfl | rfl <;> decide)
    have f2 : (v2.fdiv u.2).natAbs ≤ 29 := dv_big (by rcases c with rfl | rfl <;> decide) (by omega) (by rcases c with rfl | rfl <;> decide) (by rcases c with rfl | rfl <;> decide)
    refine .inl fun z hz => ?_
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨by show (v1.fdiv u.1).natAbs ≠ 50; omega, by show (v2.fdiv u.2).natAbs ≠ 54; omega⟩
    · exact E0.lost (fun z hz => d z (by simp [hz])) z hz
  | up a b c =>
    cases a with
    | up a' b' c' => exact .inr ⟨_, .up a' (b'.comb b h0) c⟩
    | base a' b' c' d' =>
      have r := b'.dup.comb b h0
      rcases r.dig with q | q
      · refine .inl fun z hz => ?_
        rcases List.mem_cons.1 hz with rfl | hz
        · have q' : (v.1.fdiv u.1).natAbs ≤ 49 ∧ (v.2.fdiv u.2).natAbs ≤ 49 := q
          exact ⟨by show (v.1.fdiv u.1).natAbs ≠ 50; omega, by show (v.2.fdiv u.2).natAbs ≠ 54; omega⟩
        · exact E0.lost d' z hz
      · exact .inr ⟨_, .base c r.key q d'⟩
theorem Ch.mem (h : Ch t τ l) : (∃ z ∈ l, Rt z) ∧ ∀ z ∈ l, E0 z ∨ Dg z := by
  induction h with
  | base a b c d =>
    refine ⟨⟨_, by simp, c⟩, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inr (.inr c)
    · exact .inl (d z hz)
  | up a b c ih =>
    obtain ⟨⟨z, h1, h2⟩, h3⟩ := ih
    refine ⟨⟨z, by simp only [List.mem_cons] at h1 ⊢; exact .inr h1, h2⟩, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact .inr b.dig
    · exact h3 z hz

/-! ### 실행 하나 -/
/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 나, 그리고 상 과 다른 곳 하나를 고르는 ㅅ -/
def Osd (j : Nat) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .div ∨ o = .sel 21 ∨ o = .sel j

/-- 한 걸음에 일어나는 일 -/
inductive Md (j : Nat) (m : Mem) : List Char → Mem → Prop where
  | id : Md j m [] m
  | sel {s} : s = 21 ∨ s = j → Md j m [] { m with sel := s }
  | pop {a l} : m.sto m.sel = a :: l → Md j m [] (m.set m.sel l)
  | pr {a l} : m.sto m.sel = a :: l → Md j m [chr a] (m.set m.sel l)
  | rd {c r} : m.inp = c :: r → Md j m [] ({ m with inp := r }.push m.sel (c.toNat : Int))
  | eof : m.inp = [] → Md j m [] (m.push m.sel (-1))
  | dup {a l} : m.sto m.sel = a :: l → Md j m [] (m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l))
  | div {a b l} : m.sto m.sel = a :: b :: l → a ≠ 0 → Md j m [] (m.set m.sel (ins m.sel (b.fdiv a) l))

variable {w : Int → Int} {g : List (List Char)} {j : Nat}

theorem md_of (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osd j (fetch g k)) {n k m T} (hr : ∀ v ∈ m.sto m.sel, v.natAbs ≤ 57) (h : eval w g (n+1) k m = some T) :
    T = [] ∨ ∃ o m' k' T', Md j m o m' ∧ eval w g n k' m' = some T' ∧ T = o ++ T' := by
  have ok : ∀ {f o m'}, exec w (fetch g k) m = .ok f o m' → Md j m o m' → T = [] ∨ ∃ o m' k' T', Md j m o m' ∧ eval w g n k' m' = some T' ∧ T = o ++ T' := fun {f o m'} e hm => by
    simp only [eval, e] at h
    obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨o, m', _, x, hm, e2, e3.symm⟩
  rcases hok k with e | e | e | e | e | e | e | e | e | e
  · exact ok (by rw [e]; rfl) .id
  · simp only [eval, e, exec] at h; cases h; exact .inl rfl
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.pr hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.pop hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.pop hs)
  · rcases hs : m.inp with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.eof hs)
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.rd hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.dup hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ok (by rw [e]; simp only [exec, bin, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, bin, hs] <;> rfl) .id
    · by_cases h0 : a = 0
      · simp only [eval, e, exec, bin, hs, h0, if_true] at h; cases h
      · have := div_small (hr a (by rw [hs]; simp)) (hr b (by rw [hs]; simp)) h0
        exact ok (f := true) (by rw [e]; simp only [exec, bin, hs, if_neg h0]; rw [hw _ (by omega) (by omega)]) (.div hs h0)
  · exact ok (by rw [e]; rfl) (.sel (.inl rfl))
  · exact ok (by rw [e]; rfl) (.sel (.inr rfl))

/-- 걸음 뒤의 값 v 는 전에 같은 곳에 크기가 같은 값이 있었거나, 48 보다 작거나, 새로 읽은 것이다. -/
theorem Md.mem {m : Mem} {o m'} (h : Md j m o m') (h27 : m.sel ≠ 27) (hr : ∀ v ∈ m.sto m.sel, v.natAbs ≤ 57) {s v} (hv : v ∈ m'.sto s) :
    (∃ v' ∈ m.sto s, v'.natAbs = v.natAbs) ∨ v.natAbs < 48 ∨ ∃ c ∈ m.inp, v = c.toNat := by
  cases h with
  | id => exact .inl ⟨v, hv, rfl⟩
  | sel => exact .inl ⟨v, hv, rfl⟩
  | pop e => rw [set_at] at hv; split at hv
             · rename_i h; subst h; exact .inl ⟨v, by rw [e]; simp [hv], rfl⟩
             · exact .inl ⟨v, hv, rfl⟩
  | pr e => rw [set_at] at hv; split at hv
            · rename_i h; subst h; exact .inl ⟨v, by rw [e]; simp [hv], rfl⟩
            · exact .inl ⟨v, hv, rfl⟩
  | rd e => rw [push_at] at hv; split at hv
            · rename_i h; subst h; rcases in_ins.1 hv with q | q
              · exact .inr (.inr ⟨_, by rw [e]; exact List.mem_cons_self .., q⟩)
              · exact .inl ⟨v, q, rfl⟩
            · exact .inl ⟨v, hv, rfl⟩
  | eof e => rw [push_at] at hv; split at hv
             · rename_i h; subst h; rcases in_ins.1 hv with q | q
               · exact .inr (.inl (by rw [q]; decide))
               · exact .inl ⟨v, q, rfl⟩
             · exact .inl ⟨v, hv, rfl⟩
  | @dup a l e => rw [set_at] at hv; split at hv
                  · rename_i h; subst h; try rw [if_neg h27] at hv
                    exact .inl ⟨v, by rw [e]; simpa using hv, rfl⟩
                  · exact .inl ⟨v, hv, rfl⟩
  | @div a b l e h0 =>
    rw [set_at] at hv; split at hv
    · rename_i h; subst h; rcases in_ins.1 hv with q | q
      · have := div_small (hr a (by rw [e]; simp)) (hr b (by rw [e]; simp)) h0
        rw [← q] at this
        rcases this.2 with r | r
        · exact .inl ⟨b, by rw [e]; simp, r.symm⟩
        · exact .inr (.inl r)
      · exact .inl ⟨v, by rw [e]; simp [q], rfl⟩
    · exact .inl ⟨v, hv, rfl⟩
theorem Md.sel27 {m : Mem} {o m'} (hj : j ≠ 27) (h : Md j m o m') (h27 : m.sel ≠ 27) : m'.sel ≠ 27 := by
  cases h with
  | @sel s e => show s ≠ 27; omega
  | _ => exact h27
theorem Md.inp {m : Mem} {o m'} (h : Md j m o m') : ∀ c ∈ m'.inp, c ∈ m.inp := by
  cases h with
  | rd e => intro c hc; rw [e]; exact List.mem_cons_of_mem _ hc
  | _ => exact fun _ h => h

/-- 값의 범위 -/
structure Rg (m : Mem) : Prop where
  sl : m.sel ≠ 27
  st : ∀ s, ∀ v ∈ m.sto s, v.natAbs ≤ 57
  ip : ∀ c ∈ m.inp, c.toNat ≤ 57
theorem Rg.step {m : Mem} {o m'} (hj : j ≠ 27) (r : Rg m) (h : Md j m o m') : Rg m' :=
  ⟨h.sel27 hj r.sl, fun s v hv => by
    rcases h.mem r.sl (r.st _) hv with ⟨v', a, b⟩ | a | ⟨c, a, b⟩
    · rw [← b]; exact r.st s v' a
    · omega
    · have := r.ip c a; omega, fun c hc => r.ip c (h.inp c hc)⟩

section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hj : j ≠ 27) (hok : ∀ k, Osd j (fetch g k))
include hw hj hok

/-- 없어진 숫자는 다시 나오지 않는다. -/
theorem goned {p : Char} (hp : 48 ≤ p.toNat ∧ p.toNat ≤ 57) : ∀ n k m T, Rg m → (∀ s, ∀ v ∈ m.sto s, v.natAbs ≠ p.toNat) → p ∉ m.inp → eval w g n k m = some T → p ∉ T := by
  intro n; induction n with
  | zero => intro k m T _ _ _ h; cases h
  | succ n ih =>
    intro k m T r h1 h3 h
    rcases md_of hw hok (r.st _) h with rfl | ⟨o, m', k', T', hm, ev, rfl⟩
    · simp
    · refine fun hT => (List.mem_append.1 hT).elim (fun ho => ?_) (ih k' m' T' (r.step hj hm) (fun s v hs => ?_) (fun h => h3 (hm.inp _ h)) ev)
      · cases hm with
        | @pr a l e =>
          have := h1 m.sel a (by rw [e]; simp)
          have := chr_code (v := a) (c := p) (by omega) (List.mem_singleton.1 ho).symm
          omega
        | _ => cases ho
      · rcases hm.mem r.sl (r.st _) hs with ⟨v', a, b⟩ | a | ⟨c, a, b⟩
        · rw [← b]; exact h1 s v' a
        · omega
        · intro q; exact h3 (by rw [show p = c from Char.ext (UInt32.toNat_inj.1 (show p.toNat = c.toNat by omega))]; exact a)

/-- 스택 s 에서 6 은 모두 2 위에 있고, 다른 데에는 2 도 6 도 없다. -/
structure Bk (s : Nat) (m : Mem) : Prop where
  rg : Rg m
  s21 : s ≠ 21
  ot : ∀ s', s' ≠ s → ∀ v ∈ m.sto s', v.natAbs ≠ 50 ∧ v.natAbs ≠ 54
  ip : ∀ c ∈ m.inp, c.toNat ≠ 50 ∧ c.toNat ≠ 54
  sp : ∃ U D, m.sto s = U ++ D ∧ (∀ v ∈ U, v.natAbs ≠ 50) ∧ ∀ v ∈ D, v.natAbs ≠ 54

/-- 그러면 2 를 먼저 찍을 수 없다. -/
theorem stuck {s : Nat} : ∀ n k m T, Bk s m → Bfr 50 54 T = true → eval w g n k m = some T → False := by
  intro n; induction n with
  | zero => intro k m T _ _ h; cases h
  | succ n ih =>
    intro k m T B hT h
    have six : ∃ d ∈ T, (d.toNat : Int) = 54 := (bfr_mem hT).2
    obtain ⟨U, D, hs, hU, hD⟩ := B.sp
    rcases U with _ | ⟨u, U⟩
    · obtain ⟨d, h1, h2⟩ := six
      refine goned hw hj hok (p := d) (by omega) _ _ _ _ B.rg (fun s' v hv => ?_) (fun hc => (B.ip d hc).2 (by omega)) h h1
      by_cases e : s' = s
      · subst e; rw [hs] at hv; have := hD v hv; omega
      · have := (B.ot s' e v hv).2; omega
    rcases md_of hw hok (B.rg.st _) h with rfl | ⟨o, m', k', T', hm, ev, rfl⟩
    · cases hT
    · have rg' := B.rg.step hj hm
      have ip' : ∀ c ∈ m'.inp, c.toNat ≠ 50 ∧ c.toNat ≠ 54 := fun c hc => B.ip c (hm.inp c hc)
      have ot' : ∀ s', s' ≠ s → ∀ v ∈ m'.sto s', v.natAbs ≠ 50 ∧ v.natAbs ≠ 54 := fun s' e v hv => by
        rcases hm.mem B.rg.sl (B.rg.st _) hv with ⟨v', a, b⟩ | a | ⟨c, a, b⟩
        · rw [← b]; exact B.ot s' e v' a
        · omega
        · have := B.ip c a; omega
      by_cases es : m.sel = s
      · have key : (∃ U D, m'.sto s = U ++ D ∧ (∀ v ∈ U, v.natAbs ≠ 50) ∧ ∀ v ∈ D, v.natAbs ≠ 54) := by
          have psh : ∀ {z}, z.natAbs ≠ 50 → ∃ U D, (ins m.sel z (m.sto m.sel)) = U ++ D ∧ (∀ v ∈ U, v.natAbs ≠ 50) ∧ ∀ v ∈ D, v.natAbs ≠ 54 := fun {z} hz => by
            refine ⟨z :: u :: U, D, by rw [es, hs]; unfold ins; rw [if_neg B.s21]; rfl, fun v hv => ?_, hD⟩
            rcases List.mem_cons.1 hv with rfl | hv
            · exact hz
            · exact hU v hv
          cases hm with
          | id => exact ⟨_, _, hs, hU, hD⟩
          | sel => exact ⟨_, _, hs, hU, hD⟩
          | pop e => rw [es, hs, List.cons_append, List.cons.injEq] at e
                     exact ⟨U, D, by rw [set_at, if_pos es.symm]; exact e.2.symm, fun v hv => hU v (by simp [hv]), hD⟩
          | pr e => rw [es, hs, List.cons_append, List.cons.injEq] at e
                    exact ⟨U, D, by rw [set_at, if_pos es.symm]; exact e.2.symm, fun v hv => hU v (by simp [hv]), hD⟩
          | rd e => rw [push_at, if_pos es.symm]; exact psh (by have := B.ip _ (by rw [e]; exact List.mem_cons_self ..); omega)
          | eof e => rw [push_at, if_pos es.symm]; exact psh (by decide)
          | dup e => rw [set_at, if_pos es.symm, if_neg B.rg.sl]
                     rw [es, hs, List.cons_append, List.cons.injEq] at e
                     refine ⟨u :: u :: U, D, by rw [← e.1, ← e.2]; rfl, fun v hv => hU v (by simpa using hv), hD⟩
          | @div a b l e h0 =>
            have ds := div_small (B.rg.st m.sel a (by rw [e]; simp)) (B.rg.st m.sel b (by rw [e]; simp)) h0
            rw [set_at, if_pos es.symm]; unfold ins; rw [es, if_neg B.s21]
            rw [es, hs, List.cons_append, List.cons.injEq] at e
            rcases U with _ | ⟨u2, U⟩
            · rw [List.nil_append] at e
              refine ⟨[], (b.fdiv a) :: l, rfl, by simp, fun v hv => ?_⟩
              rcases List.mem_cons.1 hv with rfl | hv
              · have := hD b (by rw [e.2]; simp); omega
              · exact hD v (by rw [e.2]; simp [hv])
            · rw [List.cons_append, List.cons.injEq] at e
              refine ⟨(b.fdiv a) :: U, D, by rw [← e.2.2]; rfl, fun v hv => ?_, hD⟩
              rcases List.mem_cons.1 hv with rfl | hv
              · have := hU b (by rw [← e.2.1]; simp); omega
              · exact hU v (by simp [hv])
        refine ih _ _ _ ⟨rg', B.s21, ot', ip', key⟩ ?_ ev
        cases hm with
        | @pr a l e =>
          rw [es, hs, List.cons_append, List.cons.injEq] at e
          have ha := hU a (by rw [← e.1]; simp)
          have r := B.rg.st s a (by rw [hs, ← e.1]; simp)
          simp only [List.cons_append, List.nil_append, Bfr] at hT
          split at hT
          · cases hT
          · split at hT
            · rename_i q; exact absurd (chr_code (v := a) (c := chr a) (by omega) rfl) (by omega)
            · exact hT
        | _ => exact hT
      · have key : m'.sto s = m.sto s := by
          cases hm with
          | id => rfl
          | sel => rfl
          | rd e => rw [push_at, if_neg fun h => es h.symm]
          | eof e => rw [push_at, if_neg fun h => es h.symm]
          | pop e => rw [set_at, if_neg fun h => es h.symm]
          | pr e => rw [set_at, if_neg fun h => es h.symm]
          | dup e => rw [set_at, if_neg fun h => es h.symm]
          | div e => rw [set_at, if_neg fun h => es h.symm]
        refine ih _ _ _ ⟨rg', B.s21, ot', ip', ⟨_, _, key.trans hs, hU, hD⟩⟩ ?_ ev
        cases hm with
        | @pr a l e =>
          have ha := B.ot m.sel es a (by rw [e]; simp)
          have r := B.rg.st m.sel a (by rw [e]; simp)
          simp only [List.cons_append, List.nil_append, Bfr] at hT
          split at hT
          · cases hT
          · split at hT
            · rename_i q; exact absurd (chr_code (v := a) (c := chr a) (by omega) rfl) (by omega)
            · exact hT
        | _ => exact hT
end

/-! ### 두 실행을 나란히 -/
abbrev Sw (z : Int × Int) : Int × Int := (z.2, z.1)
def Stk (t : Nat) (l : List (Int × Int)) : Prop := (∀ z ∈ l, E0 z) ∨ (∃ τ, Ch t τ l) ∨ (5 ≤ t ∧ ∃ τ, Ch t τ (l.map Sw))
def Dq (z : Int × Int) : Prop := E0 z ∨ Rt z ∨ Rt (Sw z)
def Qu (l : List (Int × Int)) : Prop := (∀ z ∈ l, Dq z) ∧ U2 50 54 (l.map Prod.fst) (l.map Prod.fst)
/-- 어떤 숫자가 l 에는 있었는데 l' 에는 없다. (첫 실행에서) -/
def Ls (l l' : List (Int × Int)) : Prop := ∃ c, (c = 50 ∨ c = 54) ∧ (∃ z ∈ l, z.1.natAbs = c) ∧ ∀ z ∈ l', z.1.natAbs ≠ c
/-- 두 실행의 값의 관계 -/
def Al (z : Int × Int) : Prop := z.1.natAbs ≤ 57 ∧ z.2.natAbs ≤ 57 ∧ (z.1.natAbs = 50 ↔ z.2.natAbs = 54) ∧ (z.1.natAbs = 54 ↔ z.2.natAbs = 50)
theorem E0.al {z} (h : E0 z) : Al z := by unfold E0 at h; unfold Al; omega
theorem Rt.al {z} (h : Rt z) : Al z := by rcases h with rfl | rfl <;> (unfold Al; decide)
theorem Al.sw {z} (h : Al (Sw z)) : Al z := by unfold Al Sw at h; unfold Al; simp only at h; omega
theorem Dg.al {z} (h : Dg z) : Al z := by
  rcases h with h | h
  · unfold Al; omega
  · exact h.al
theorem Dq.al {z} (h : Dq z) : Al z := by
  rcases h with h | h | h
  · exact h.al
  · exact h.al
  · exact h.al.sw
theorem Ch.al (h : Ch t τ l) : ∀ z ∈ l, Al z := fun z hz => (h.mem.2 z hz).elim E0.al Dg.al
theorem Stk.al (h : Stk t l) : ∀ z ∈ l, Al z := fun z hz => by
  rcases h with h | ⟨τ, h⟩ | ⟨_, τ, h⟩
  · exact (h z hz).al
  · exact h.al z hz
  · exact (h.al (Sw z) (List.mem_map_of_mem hz)).sw
theorem Stk.zero (h : Stk t (v :: l)) : v.1 = 0 ↔ v.2 = 0 := by
  rcases h with h | ⟨τ, h⟩ | ⟨_, τ, h⟩
  · rw [(h v (by simp)).1]
  · exact h.top.2.2.2
  · exact h.top.2.2.2.symm
theorem Dq.zero {z} (h : Dq z) : z.1 = 0 ↔ z.2 = 0 := by
  rcases h with h | h | h
  · rw [h.1]
  · rcases h with rfl | rfl <;> decide
  · have : Sw z = (50, 54) ∨ Sw z = (-50, -54) := h
    simp only [Sw, Prod.mk.injEq] at this; omega
theorem Stk.mono {t'} (h : Stk t l) (ht : t ≤ t') : Stk t' l := by
  rcases h with h | ⟨τ, h⟩ | ⟨a, τ, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨τ, h.mono ht⟩)
  · exact .inr (.inr ⟨by omega, τ, h.mono ht⟩)
theorem ls_of {l l'} (h : Ch t τ l) (h' : Lost l') : Ls l l' := by
  obtain ⟨z, a, b⟩ := h.mem.1
  exact ⟨50, .inl rfl, ⟨z, a, by rcases b with rfl | rfl <;> rfl⟩, fun z hz => (h' z hz).1⟩
theorem ls_sw {l l'} (h : Ch t τ (l.map Sw)) (h' : Lost (l'.map Sw)) : Ls l l' := by
  obtain ⟨z, a, b⟩ := h.mem.1
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 a
  have e : Sw y = (50, 54) ∨ Sw y = (-50, -54) := b
  simp only [Sw, Prod.mk.injEq] at e
  exact ⟨54, .inr rfl, ⟨y, hy, by omega⟩, fun z hz => (h' (Sw z) (List.mem_map_of_mem hz)).2⟩
theorem Stk.tail (h : Stk t (v :: l)) : Stk t l ∨ Ls (v :: l) l := by
  rcases h with h | ⟨τ, h⟩ | ⟨a, τ, h⟩
  · exact .inl (.inl fun z hz => h z (by simp [hz]))
  · rcases h.tail with q | q
    · exact .inr (ls_of h q)
    · exact .inl (.inr (.inl q))
  · rcases Ch.tail (v := Sw v) (l := l.map Sw) h with q | q
    · exact .inr (ls_sw h q)
    · exact .inl (.inr (.inr ⟨a, q⟩))
theorem Stk.dup (h : Stk t (v :: l)) : Stk t (v :: v :: l) := by
  rcases h with h | ⟨τ, h⟩ | ⟨a, τ, h⟩
  · exact .inl fun z hz => h z (by simpa using hz)
  · exact .inr (.inl ⟨τ, h.dup⟩)
  · exact .inr (.inr ⟨a, τ, Ch.dup (v := Sw v) (l := l.map Sw) h⟩)
theorem E0.dv {u v} (h : E0 u) (h' : E0 v) (h0 : u.1 ≠ 0) : E0 (dv v u) := by
  obtain ⟨a, b, c, d⟩ := h; obtain ⟨a', b', c', d'⟩ := h'
  have := div_small b b' h0
  exact ⟨by show v.1.fdiv u.1 = v.2.fdiv u.2; rw [a, a'], this.1, by show (v.1.fdiv u.1).natAbs ≠ 50; omega, by show (v.1.fdiv u.1).natAbs ≠ 54; omega⟩
theorem Stk.op (h : Stk t (u :: v :: l)) (h0 : u.1 ≠ 0) : Stk t (dv v u :: l) ∨ Ls (u :: v :: l) (dv v u :: l) := by
  have h0' : u.2 ≠ 0 := fun e => h0 (h.zero.2 e)
  rcases h with h | ⟨τ, h⟩ | ⟨a, τ, h⟩
  · refine .inl (.inl fun z hz => ?_)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (h u (by simp)).dv (h v (by simp)) h0
    · exact h z (by simp [hz])
  · rcases h.op h0 with q | q
    · exact .inr (ls_of h q)
    · exact .inl (.inr (.inl q))
  · rcases Ch.op (u := Sw u) (v := Sw v) (l := l.map Sw) h h0' with q | q
    · exact .inr (ls_sw h q)
    · exact .inl (.inr (.inr ⟨a, q⟩))
theorem Stk.rd {z} (h : Stk t l) (h4 : t ≠ 4) (h8 : t ≤ 8) (hz : E0 z) (h3 : 3 ≤ t → z = (nxc t, nxc t)) : Stk (min (t+1) 8) (z :: l) := by
  have low : ∀ {l τ}, Ch t τ l → 3 ≤ t := fun h => by obtain ⟨v, l', rfl⟩ := h.ne; have := h.top; have := this.1.low; simp only at this; omega
  rcases h with h | ⟨τ, h⟩ | ⟨a, τ, h⟩
  · refine .inl fun y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hz
    · exact h y hy
  · rw [h3 (low h)]; exact .inr (.inl (h.rd h4 h8))
  · rw [h3 (low h)]; exact .inr (.inr ⟨by omega, h.rd h4 h8⟩)

/-- 두 실행에서 자리가 바뀐 두 숫자 -/
def Ra (a b : Nat) (z : Int × Int) : Prop := z = ((a : Int), (b : Int)) ∨ z = (-(a : Int), -(b : Int))
instance {a b z} : Decidable (Ra a b z) := by unfold Ra; infer_instance
/-- 두 실행에서 같고 a 도 b 도 아닌 값 -/
def Eg (a b : Nat) (z : Int × Int) : Prop := z.1 = z.2 ∧ z.1.natAbs ≤ 57 ∧ z.1.natAbs ≠ a ∧ z.1.natAbs ≠ b
instance {a b z} : Decidable (Eg a b z) := by unfold Eg; infer_instance
def Ag (a b : Nat) (z : Int × Int) : Prop := z.1.natAbs ≤ 57 ∧ z.2.natAbs ≤ 57 ∧ (z.1.natAbs = a ↔ z.2.natAbs = b) ∧ (z.1.natAbs = b ↔ z.2.natAbs = a)
/-! ### 큐 -/
def Dh (a b : Nat) (z : Int × Int) : Prop := Eg a b z ∨ Ra a b z ∨ Ra a b (Sw z)
def Qg (a b : Nat) (l : List (Int × Int)) : Prop := (∀ z ∈ l, Dh a b z) ∧ U2 a b (l.map Prod.fst) (l.map Prod.fst)
def Lt (a b : Nat) (l l' : List (Int × Int)) : Prop := ∃ c, (c = a ∨ c = b) ∧ (∃ z ∈ l, z.1.natAbs = c) ∧ ∀ z ∈ l', z.1.natAbs ≠ c
section
variable {a b : Nat} (hab : 50 ≤ a ∧ a ≤ 57 ∧ 50 ≤ b ∧ b ≤ 57 ∧ a ≠ b) {u v z : Int × Int} {l : List (Int × Int)}
include hab
theorem Ra.ne0 (h : Ra a b z) : z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1.natAbs = a ∧ z.2.natAbs = b := by rcases h with rfl | rfl <;> simp only <;> omega
theorem Eg.ag (h : Eg a b z) : Ag a b z := by unfold Eg at h; unfold Ag; omega
theorem Ra.ag (h : Ra a b z) : Ag a b z := by have := Ra.ne0 hab h; unfold Ag; omega
theorem Ag.sw (h : Ag a b (Sw z)) : Ag a b z := by unfold Ag Sw at h; unfold Ag; simp only at h; omega
omit hab in
theorem Eg.dv (hu : Eg a b u) (hv : Eg a b v) (h0 : u.1 ≠ 0) (ha : 48 ≤ a ∧ 48 ≤ b) : Eg a b (dv v u) := by
  obtain ⟨a1, a2, a3, a4⟩ := hu; obtain ⟨b1, b2, b3, b4⟩ := hv
  have ds := div_small a2 b2 h0
  exact ⟨by show v.1.fdiv u.1 = v.2.fdiv u.2; rw [a1, b1], ds.1, by show (v.1.fdiv u.1).natAbs ≠ a; omega, by show (v.1.fdiv u.1).natAbs ≠ b; omega⟩
theorem Dh.ag {z} (h : Dh a b z) : Ag a b z := by
  rcases h with h | h | h
  · exact Eg.ag hab h
  · exact Ra.ag hab h
  · exact Ag.sw hab (Ra.ag hab h)
theorem Dh.zero {z} (h : Dh a b z) : z.1 = 0 ↔ z.2 = 0 := by
  rcases h with h | h | h
  · rw [h.1]
  · have := Ra.ne0 hab h; omega
  · have := Ra.ne0 hab h; unfold Sw at this; simp only at this; omega
theorem Qg.tail (h : Qg a b (v :: l)) : Qg a b l := ⟨fun z hz => h.1 z (by simp [hz]), U2.tail (x := v.1) h.2⟩
theorem Qg.dup (h : Qg a b (v :: l)) : Qg a b (v :: v :: l) := ⟨fun z hz => h.1 z (by simpa using hz), U2.dup (x := v.1) h.2⟩
theorem Qg.add {z} (h : Qg a b l) (hz : Eg a b z) : Qg a b (l ++ [z]) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with q | q
    · exact h.1 y q
    · rw [List.mem_singleton.1 q]; exact .inl hz
  · rw [List.map_append]
    refine U2.ins (t := l.map Prod.fst) (u := []) (z := z.1) (by rw [List.append_nil]; exact h.2) ?_
    obtain ⟨_, _, c, d⟩ := hz
    exact fun e => e.elim c d
/-- 큐에 없는 숫자를 넣는다. -/
theorem Qg.new {z} (h : Qg a b l) (hz : Dh a b z) (hn : ∀ y ∈ l, y.1.natAbs ≠ z.1.natAbs) : Qg a b (l ++ [z]) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with q | q
    · exact h.1 y q
    · rw [List.mem_singleton.1 q]; exact hz
  · obtain ⟨i, p, R, h1, h2, h3, h4⟩ := h.2
    have hR : cn z.1.natAbs R = 0 := cn_zero.2 fun x hx => by
      have : x ∈ l.map Prod.fst := by rw [h1]; exact List.mem_append_right _ hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 this
      exact hn y hy
    have e : ∀ c : Nat, cn c R ≤ 1 → cn c (R ++ [z.1]) ≤ 1 := fun c hc => by
      rw [cn_app, cn_cons, show cn c [] = 0 from rfl]
      by_cases q : z.1.natAbs = c
      · rw [q] at hR; rw [hR, if_pos q]; omega
      · rw [if_neg q]; omega
    refine ⟨i, p, R ++ [z.1], by rw [List.map_append, h1]; simp, h2.imp id fun ⟨a, R', b⟩ => ⟨by simp at a ⊢; omega, R' ++ [z.1], by rw [b]; rfl⟩, e _ h3, e _ h4⟩
theorem dh_big {z} (h : Dh a b z) (hd : z.1.natAbs = a ∨ z.1.natAbs = b) : z.1 = a ∧ z.2 = b ∨ z.1 = -a ∧ z.2 = -b ∨ z.1 = b ∧ z.2 = a ∨ z.1 = -b ∧ z.2 = -a := by
  rcases h with q | q | q
  · unfold Eg at q; omega
  · rcases q with rfl | rfl <;> simp
  · unfold Ra Sw at q; simp only [Prod.mk.injEq] at q; omega
theorem dh_mk {z : Int × Int} (h : z.1 = a ∧ z.2 = b ∨ z.1 = -a ∧ z.2 = -b ∨ z.1 = b ∧ z.2 = a ∨ z.1 = -b ∧ z.2 = -a) : Dh a b z := by
  right; unfold Ra Sw; obtain ⟨x, y⟩ := z; simp only [Prod.mk.injEq] at h ⊢; omega
theorem dh_eq (hu : Dh a b u) (hv : Dh a b v) (du : u.1.natAbs = a ∨ u.1.natAbs = b) (e : u.1 = v.1) : u.2 = v.2 := by
  have h1 := dh_big hab hu du; have h2 := dh_big hab hv (by rw [← e]; exact du)
  clear hu hv du
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega
theorem Qg.op (h : Qg a b (u :: v :: l)) (h0 : u.1 ≠ 0) : Qg a b (l ++ [dv v u]) ∨ Lt a b (u :: v :: l) (l ++ [dv v u]) := by
  have hu := h.1 u (by simp); have hv := h.1 v (by simp)
  have ab : 50 ≤ a ∧ 50 ≤ b := by omega
  have au : u.1.natAbs ≤ 57 ∧ u.2.natAbs ≤ 57 := ⟨(Dh.ag hab hu).1, (Dh.ag hab hu).2.1⟩
  have av : v.1.natAbs ≤ 57 ∧ v.2.natAbs ≤ 57 := ⟨(Dh.ag hab hv).1, (Dh.ag hab hv).2.1⟩
  have lose : ∀ c, (c = a ∨ c = b) → u.1 ≠ v.1 → (u.1.natAbs = c ∨ v.1.natAbs = c) → u.1.natAbs ≠ 1 → Lt a b (u :: v :: l) (l ++ [dv v u]) := fun c hc hne huv h1 => by
    have cnt := U2.two (p := u.1) (q := v.1) h.2 hne
    have cc : cn c (u.1 :: v.1 :: l.map Prod.fst) ≤ 1 := by rcases hc with rfl | rfl; exact cnt.1; exact cnt.2
    rw [cn_cons, cn_cons] at cc
    refine ⟨c, hc, ?_, fun z hz => ?_⟩
    · rcases huv with q | q
      · exact ⟨u, by simp, q⟩
      · exact ⟨v, by simp, q⟩
    · rcases List.mem_append.1 hz with q | q
      · refine (cn_zero (x := c) (S := l.map Prod.fst)).1 ?_ z.1 (List.mem_map_of_mem q)
        rcases huv with r | r <;> rw [if_pos r] at cc <;> omega
      · rw [List.mem_singleton.1 q]
        have := dv_big au.1 av.1 h0 h1
        have hc' : 50 ≤ c := by rcases hc with rfl | rfl; exact ab.1; exact ab.2
        show (v.1.fdiv u.1).natAbs ≠ c; clear hc huv cc cnt hab au av; omega
  have tt : Qg a b l := Qg.tail hab (Qg.tail hab h)
  by_cases du : u.1.natAbs = a ∨ u.1.natAbs = b
  · by_cases e : u.1 = v.1
    · left
      refine Qg.add hab tt ?_
      have e2 : u.2 = v.2 := dh_eq hab hu hv du e
      have r1 : v.1.fdiv u.1 = 1 := by rw [e]; exact dv_self av.1 (by omega)
      have r2 : v.2.fdiv u.2 = 1 := by rw [e2]; exact dv_self av.2 (fun q => h0 (e.trans ((Dh.zero hab hv).2 q)))
      show Eg a b (v.1.fdiv u.1, v.2.fdiv u.2)
      rw [r1, r2]; exact ⟨rfl, (by decide : (1 : Int).natAbs ≤ 57), by show 1 ≠ a; omega, by show 1 ≠ b; omega⟩
    · exact .inr (lose _ du e (.inl rfl) (by omega))
  · have eu : Eg a b u := by
      rcases hu with q | q | q
      · exact q
      · have := Ra.ne0 hab q; omega
      · have := Ra.ne0 hab q; unfold Sw at this; simp only at this; omega
    by_cases dv' : v.1.natAbs = a ∨ v.1.natAbs = b
    · have ne : u.1 ≠ v.1 := fun e => du (by rw [e]; exact dv')
      by_cases h1 : u.1.natAbs = 1
      · left
        have cnt := U2.two (p := u.1) (q := v.1) h.2 ne
        rw [cn_cons, cn_cons, cn_cons, cn_cons] at cnt
        have big := dh_big hab hv dv'
        have hz : (dv v u).1.natAbs = v.1.natAbs ∧ Dh a b (dv v u) := by
          have p1 : u.1 = 1 ∧ u.2 = 1 ∨ u.1 = -1 ∧ u.2 = -1 := by have := eu.1; omega
          rcases p1 with ⟨p, q⟩ | ⟨p, q⟩
          · have : dv v u = v := by show (v.1.fdiv u.1, v.2.fdiv u.2) = v; rw [p, q, (dv_one av.1).1, (dv_one av.2).1]
            rw [this]; exact ⟨rfl, hv⟩
          · have : dv v u = (-v.1, -v.2) := by show (v.1.fdiv u.1, v.2.fdiv u.2) = _; rw [p, q, (dv_one av.1).2, (dv_one av.2).2]
            rw [this]; refine ⟨by show (-v.1).natAbs = _; omega, dh_mk hab ?_⟩
            clear hu hv au av cnt lose tt h; simp only
            rcases big with ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r, r'] <;> omega
        refine Qg.new hab tt hz.2 fun y hy => ?_
        rw [hz.1]
        rcases dv' with q | q
        · have := cnt.1; rw [if_pos (show v.1.natAbs = (a : Int).natAbs from q)] at this
          have := (cn_zero (x := (a : Int).natAbs) (S := l.map Prod.fst)).1 (by omega) y.1 (List.mem_map_of_mem hy)
          rw [q]; exact this
        · have := cnt.2; rw [if_pos (show v.1.natAbs = (b : Int).natAbs from q)] at this
          have := (cn_zero (x := (b : Int).natAbs) (S := l.map Prod.fst)).1 (by omega) y.1 (List.mem_map_of_mem hy)
          rw [q]; exact this
      · exact .inr (lose _ dv' ne (.inr rfl) h1)
    · have ev : Eg a b v := by
        rcases hv with q | q | q
        · exact q
        · have := Ra.ne0 hab q; omega
        · have := Ra.ne0 hab q; unfold Sw at this; simp only at this; omega
      exact .inl (Qg.add hab tt (Eg.dv eu ev h0 (by omega)))
end

theorem d5 : 50 ≤ 50 ∧ 50 ≤ 57 ∧ 50 ≤ 54 ∧ 54 ≤ 57 ∧ 50 ≠ 54 := by decide

theorem Qu.tail (h : Qu (v :: l)) : Qu l := Qg.tail d5 h
theorem Qu.dup (h : Qu (v :: l)) : Qu (v :: v :: l) := Qg.dup d5 h
theorem Qu.add {z} (h : Qu l) (hz : E0 z) : Qu (l ++ [z]) := Qg.add d5 h hz
theorem Qu.new {z} (h : Qu l) (hz : Dq z) (hn : ∀ y ∈ l, y.1.natAbs ≠ z.1.natAbs) : Qu (l ++ [z]) := Qg.new d5 h hz hn
theorem Qu.op (h : Qu (u :: v :: l)) (h0 : u.1 ≠ 0) : Qu (l ++ [dv v u]) ∨ Ls (u :: v :: l) (l ++ [dv v u]) := Qg.op d5 h h0

/-- 두 입력을 한 글자씩 짝지은 것 -/
def I : List (Char × Char) := [('3', '3'), ('\n', '\n'), ('2', '6'), ('\n', '\n'), ('6', '2'), ('\n', '\n'), ('0', '0'), ('\n', '\n')]
/-- 두 실행의 저장 공간을 짝지은 것 -/
structure PM where
  sel : Nat
  sto : Nat → List (Int × Int)
def PM.put (p : PM) (l : List (Int × Int)) : PM := { p with sto := fun s => if s = p.sel then l else p.sto s }
/-- m 은 짝 p 의 한쪽이다. t 글자를 읽었다. -/
structure Pj (f : Int × Int → Int) (fc : Char × Char → Char) (t : Nat) (p : PM) (m : Mem) : Prop where
  sl : m.sel = p.sel
  st : ∀ s, m.sto s = (p.sto s).map f
  ip : m.inp = (I.drop t).map fc
theorem Pj.set {f fc t t' p m} {m1 : Mem} {l l0} (h : Pj f fc t p m) (e : l0 = l.map f) (h1 : m1.sel = m.sel) (h2 : ∀ s, m1.sto s = if s = m.sel then l0 else m.sto s) (h3 : m1.inp = (I.drop t').map fc) : Pj f fc t' (p.put l) m1 :=
  ⟨h1.trans h.sl, fun s => by
    rw [h2, h.sl]; show _ = (if s = p.sel then l else p.sto s).map f
    split
    · exact e
    · exact h.st s, h3⟩

structure Inv (t : Nat) (p : PM) : Prop where
  t8 : t ≤ 8
  sl : p.sel ≠ 27
  stk : ∀ s, s ≠ 21 → Stk t (p.sto s)
  que : Qu (p.sto 21)
  un : ∀ c, (c = 50 ∨ c = 54) → ∀ s s', ∀ z ∈ p.sto s, ∀ z' ∈ p.sto s', z.1.natAbs = c → z'.1.natAbs = c → s = s'
  ur : ∀ s, ∀ z ∈ p.sto s, (z.1.natAbs = 50 → 3 ≤ t) ∧ (z.1.natAbs = 54 → 5 ≤ t)
theorem Inv.al {t p} (h : Inv t p) : ∀ s, ∀ z ∈ p.sto s, Al z := fun s z hz => by
  by_cases e : s = 21
  · subst e; exact (h.que.1 z hz).al
  · exact (h.stk s e).al z hz
theorem Inv.put {t t' p l} (h : Inv t p) (ht : t ≤ t') (h8 : t' ≤ 8) (hs : p.sel ≠ 21 → Stk t' l) (hq : p.sel = 21 → Qu l)
    (hd : ∀ z ∈ l, ∀ c, (c = 50 ∨ c = 54) → z.1.natAbs = c → (∃ y ∈ p.sto p.sel, y.1.natAbs = c) ∨ (∀ s, ∀ y ∈ p.sto s, y.1.natAbs ≠ c) ∧ (c = 50 → 3 ≤ t') ∧ (c = 54 → 5 ≤ t')) : Inv t' (p.put l) := by
  have at_ : ∀ s, (p.put l).sto s = if s = p.sel then l else p.sto s := fun s => rfl
  refine ⟨h8, h.sl, fun s e => ?_, ?_, fun c hc s s' z hz z' hz' e e' => ?_, fun s z hz => ?_⟩
  · rw [at_]; split
    · rename_i q; subst q; exact hs e
    · exact (h.stk s e).mono ht
  · rw [at_]; split
    · rename_i q; exact hq q.symm
    · exact h.que
  · rw [at_] at hz hz'
    split at hz <;> split at hz'
    · rename_i a b; rw [a, b]
    · rename_i a b
      rcases hd z hz c hc e with ⟨y, y1, y2⟩ | ⟨q, _⟩
      · rw [a]; exact h.un c hc _ _ y y1 z' hz' y2 e'
      · exact absurd e' (q s' z' hz')
    · rename_i a b
      rcases hd z' hz' c hc e' with ⟨y, y1, y2⟩ | ⟨q, _⟩
      · rw [b]; exact h.un c hc _ _ z hz y y1 e y2
      · exact absurd e (q s z hz)
    · exact h.un c hc _ _ z hz z' hz' e e'
  · rw [at_] at hz; split at hz
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rcases hd z hz 50 (.inl rfl) e with ⟨y, y1, y2⟩ | ⟨_, q, _⟩
        · have := (h.ur _ y y1).1 y2; omega
        · exact q rfl
      · rcases hd z hz 54 (.inr rfl) e with ⟨y, y1, y2⟩ | ⟨_, _, q⟩
        · have := (h.ur _ y y1).2 y2; omega
        · exact q rfl
    · have := h.ur s z hz; omega

theorem Inv.tail {t p z l} (h : Inv t p) (e : p.sto p.sel = z :: l) : Inv t (p.put l) ∨ Ls (p.sto p.sel) l := by
  have fin : (p.sel ≠ 21 → Stk t l) → (p.sel = 21 → Qu l) → Inv t (p.put l) := fun a b =>
    h.put (Nat.le_refl _) h.t8 a b fun y hy c _ q => .inl ⟨y, by rw [e]; simp [hy], q⟩
  by_cases s21 : p.sel = 21
  · refine .inl (fin (fun q => absurd s21 q) fun _ => ?_)
    have := h.que; rw [← s21, e] at this; exact this.tail
  · have := h.stk _ s21; rw [e] at this ⊢
    exact this.tail.imp (fun q => fin (fun _ => q) fun q => absurd q s21) id
theorem Inv.dup {t p z l} (h : Inv t p) (e : p.sto p.sel = z :: l) : Inv t (p.put (z :: z :: l)) := by
  refine h.put (Nat.le_refl _) h.t8 (fun s21 => ?_) (fun s21 => ?_) fun y hy c _ q => .inl ⟨y, by rw [e]; simpa using hy, q⟩
  · have := h.stk _ s21; rw [e] at this; exact this.dup
  · have := h.que; rw [← s21, e] at this; exact this.dup
def pins (s : Nat) (z : Int × Int) (l : List (Int × Int)) : List (Int × Int) := if s = 21 then l ++ [z] else z :: l
theorem pins_mem {s z l y} : y ∈ pins s z l ↔ y = z ∨ y ∈ l := by unfold pins; split <;> simp [or_comm]
theorem pins_map {s z l} (f : Int × Int → Int) : (pins s z l).map f = ins s (f z) (l.map f) := by unfold pins ins; split <;> simp
theorem Inv.op {t p u v l} (h : Inv t p) (e : p.sto p.sel = u :: v :: l) (h0 : u.1 ≠ 0) : Inv t (p.put (pins p.sel (dv v u) l)) ∨ Ls (p.sto p.sel) (pins p.sel (dv v u) l) := by
  have au := h.al p.sel u (by rw [e]; simp); have av := h.al p.sel v (by rw [e]; simp)
  have ds := div_small au.1 av.1 h0
  have fin : (p.sel ≠ 21 → Stk t (pins p.sel (dv v u) l)) → (p.sel = 21 → Qu (pins p.sel (dv v u) l)) → Inv t (p.put (pins p.sel (dv v u) l)) := fun a b =>
    h.put (Nat.le_refl _) h.t8 a b fun y hy c hc q => by
      rcases pins_mem.1 hy with rfl | hy
      · exact .inl ⟨v, by rw [e]; simp, by have q' : (v.1.fdiv u.1).natAbs = c := q; omega⟩
      · exact .inl ⟨y, by rw [e]; simp [hy], q⟩
  by_cases s21 : p.sel = 21
  · have := h.que; rw [← s21, e] at this
    have E : pins p.sel (dv v u) l = l ++ [dv v u] := if_pos s21
    rw [E] at fin ⊢; rw [e]
    exact (this.op h0).imp (fun q => fin (fun r => absurd s21 r) fun _ => q) id
  · have := h.stk _ s21; rw [e] at this
    have E : pins p.sel (dv v u) l = dv v u :: l := if_neg s21
    rw [E] at fin ⊢; rw [e]
    exact (this.op h0).imp (fun q => fin (fun _ => q) fun r => absurd r s21) id
theorem Inv.zero {t p z l} (h : Inv t p) (e : p.sto p.sel = z :: l) : z.1 = 0 ↔ z.2 = 0 := by
  by_cases s21 : p.sel = 21
  · have := h.que; rw [← s21, e] at this; exact (this.1 z (by simp)).zero
  · have := h.stk _ s21; rw [e] at this; exact this.zero

/-- 숫자가 아닌 글자를 읽는다. -/
theorem Inv.rd {t p z} (h : Inv t p) (h4 : t ≠ 4) (hz : E0 z) (h3 : 3 ≤ t → z = (nxc t, nxc t)) : Inv (min (t+1) 8) (p.put (pins p.sel z (p.sto p.sel))) := by
  have := h.t8
  refine h.put (by omega) (by omega) (fun s21 => ?_) (fun s21 => ?_) fun y hy c hc q => ?_
  · unfold pins; rw [if_neg s21]; exact (h.stk _ s21).rd h4 h.t8 hz h3
  · unfold pins; rw [if_pos s21]; have := h.que; rw [← s21] at this; exact this.add hz
  · rcases pins_mem.1 hy with rfl | hy
    · unfold E0 at hz; omega
    · exact .inl ⟨y, hy, q⟩
/-- 첫 숫자를 읽는다. -/
theorem Inv.rd2 {p} (h : Inv 2 p) : Inv 3 (p.put (pins p.sel (50, 54) (p.sto p.sel))) := by
  have none : ∀ s, ∀ y ∈ p.sto s, y.1.natAbs ≠ 50 := fun s y hy e => by have := (h.ur s y hy).1 e; omega
  refine h.put (by decide) (by decide) (fun s21 => ?_) (fun s21 => ?_) fun y hy c hc q => ?_
  · unfold pins; rw [if_neg s21]
    have low : ∀ {l τ}, Ch 2 τ l → False := fun h => by obtain ⟨v, l', rfl⟩ := h.ne; have := h.top; have := this.1.low; simp only at this; omega
    rcases h.stk _ s21 with q | ⟨τ, q⟩ | ⟨a, _⟩
    · exact .inr (.inl ⟨3, .base (Nat.le_refl _) (key_rt (by decide) (by decide)) (.inl rfl) q⟩)
    · exact (low q).elim
    · omega
  · unfold pins; rw [if_pos s21]; have := h.que; rw [← s21] at this
    exact this.new (.inr (.inl (.inl rfl))) (none _)
  · rcases pins_mem.1 hy with rfl | hy
    · have : c = 50 := by have q' : (50 : Int).natAbs = c := q; exact q'.symm
      subst this; exact .inr ⟨none, fun _ => Nat.le_refl _, fun h => by cases h⟩
    · exact .inl ⟨y, hy, q⟩
/-- 둘째 숫자를 읽는다. 첫 숫자와 같은 스택이면 안 된다. -/
theorem Inv.rd6 {p} (h : Inv 4 p) : Inv 5 (p.put (pins p.sel (54, 50) (p.sto p.sel))) ∨ p.sel ≠ 21 ∧ ∃ z ∈ p.sto p.sel, z.1.natAbs = 50 := by
  have none : ∀ s, ∀ y ∈ p.sto s, y.1.natAbs ≠ 54 := fun s y hy e => by have := (h.ur s y hy).2 e; omega
  have dig : ∀ y ∈ pins p.sel (54, 50) (p.sto p.sel), ∀ c, (c = 50 ∨ c = 54) → y.1.natAbs = c → (∃ y ∈ p.sto p.sel, y.1.natAbs = c) ∨ (∀ s, ∀ y ∈ p.sto s, y.1.natAbs ≠ c) ∧ (c = 50 → 3 ≤ 5) ∧ (c = 54 → 5 ≤ 5) := fun y hy c hc q => by
    rcases pins_mem.1 hy with rfl | hy
    · have : c = 54 := by have q' : (54 : Int).natAbs = c := q; exact q'.symm
      subst this; exact .inr ⟨none, by decide, by decide⟩
    · exact .inl ⟨y, hy, q⟩
  by_cases s21 : p.sel = 21
  · refine .inl (h.put (by decide) (by decide) (fun q => absurd s21 q) (fun _ => ?_) dig)
    unfold pins; rw [if_pos s21]; have := h.que; rw [← s21] at this
    exact this.new (.inr (.inr (.inl rfl))) (none _)
  · rcases h.stk _ s21 with q | ⟨τ, q⟩ | ⟨a, _⟩
    · refine .inl (h.put (by decide) (by decide) (fun _ => ?_) (fun q => absurd q s21) dig)
      unfold pins; rw [if_neg s21]
      refine .inr (.inr ⟨Nat.le_refl _, 5, .base (Nat.le_refl _) (key_rt (by decide) (by decide)) (.inl rfl) fun d hd => ?_⟩)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd
      have := q y hy; unfold E0 at this ⊢; unfold Sw; simp only; omega
    · refine .inr ⟨s21, ?_⟩
      obtain ⟨z, a, b⟩ := q.mem.1
      exact ⟨z, a, by rcases b with rfl | rfl <;> rfl⟩
    · omega

theorem inp_ok : ∀ t < 9, (∀ c ∈ (I.drop t).map Prod.fst, c.toNat ≤ 57 ∧ (3 ≤ t → c.toNat ≠ 50) ∧ (5 ≤ t → c.toNat ≠ 54)) := by decide
theorem evo {op : Op} {f o k m m1 n T} (e : exec w op m = .ok f o m1) (ho : fetch g k = op) (h : eval w g (n+1) k m = some T) : ∃ y, eval w g n (next g k f) m1 = some y ∧ T = o ++ y := by
  subst ho; simp only [eval, e] at h
  obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
  exact ⟨x, e2, e3.symm⟩

section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hj : j ≠ 27) (hok : ∀ k, Osd j (fetch g k))
include hw hj hok

/-- 필요한 숫자를 버리면 끝낼 수 없다. -/
theorem lose {t p m l l0 n k T} (h : Inv t p) (pj : Pj Prod.fst Prod.fst t p m) (e : l0 = l.map Prod.fst) (hr : ∀ z ∈ l, z.1.natAbs ≤ 57) (hl : Ls (p.sto p.sel) l)
    (ev : eval w g n k (m.set m.sel l0) = some T) (hT : Bfr 50 54 T = true) : False := by
  obtain ⟨c, hc, ⟨z, h1, h2⟩, h3⟩ := hl
  have h8 := h.t8
  have hd : ∃ d ∈ T, d.toNat = c := by
    rcases hc with rfl | rfl
    · obtain ⟨d, a, b⟩ := (bfr_mem hT).1; exact ⟨d, a, by omega⟩
    · obtain ⟨d, a, b⟩ := (bfr_mem hT).2; exact ⟨d, a, by omega⟩
  obtain ⟨d, d1, d2⟩ := hd
  have hi := inp_ok t (by omega)
  refine goned hw hj hok (p := d) (by omega) _ _ _ _ ⟨?_, fun s v hv => ?_, fun x hx => ?_⟩ (fun s v hv => ?_) (fun hx => ?_) ev d1
  · show m.sel ≠ 27; rw [pj.sl]; exact h.sl
  · rw [set_at] at hv; split at hv
    · rw [e] at hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; exact hr y hy
    · rw [pj.st] at hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; exact (h.al s y hy).1
  · have hx' : x ∈ m.inp := hx
    rw [pj.ip] at hx'; exact (hi x hx').1
  · rw [set_at] at hv; split at hv
    · rw [e] at hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; rw [d2]; exact h3 y hy
    · rename_i ns
      rw [pj.st] at hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      intro q; exact ns ((h.un c hc s p.sel y hy z h1 (by omega) h2).trans pj.sl.symm)
  · have hx' : d ∈ m.inp := hx
    rw [pj.ip] at hx'; have := hi d hx'
    have u := h.ur _ z h1
    rcases hc with rfl | rfl
    · exact this.2.1 (u.1 h2) d2
    · exact this.2.2 (u.2 h2) d2

/-- 두 입력을 모두 풀 수는 없다. -/
theorem pairq : ∀ n n' k t p m m' T T' v v', Inv t p → Pj Prod.fst Prod.fst t p m → Pj Prod.snd Prod.snd t p m' → T ++ nlv v = T' ++ nlv v' → (∀ c ∈ T, c.toNat ≤ 57) → Bfr 50 54 T = true →
    eval w g n k m = some T → eval w g n' k m' = some T' → False := by
  intro n; induction n with
  | zero => intro n' k t p m m' T T' v v' _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro n' k t p m m' T T' v v' H pj pj' hT hc hB h h'
    rcases n' with _ | n'
    · cases h'
    have ip8 : t = 8 → I.drop t = [] := fun e => by rw [e]; rfl
    -- 출력 없는 나란한 걸음
    have go : ∀ {op f t1 p1 m1 m1'}, fetch g k = op → exec w op m = .ok f [] m1 → exec w op m' = .ok f [] m1' → Inv t1 p1 → Pj Prod.fst Prod.fst t1 p1 m1 → Pj Prod.snd Prod.snd t1 p1 m1' → False :=
      fun e e1 e2 H1 q q' => by
        obtain ⟨y, r1, r2⟩ := evo e1 e h; obtain ⟨y', r1', r2'⟩ := evo e2 e h'
        rw [List.nil_append] at r2 r2'; subst r2; subst r2'
        exact ih _ _ _ _ _ _ _ _ _ _ H1 q q' hT hc hB r1 r1'
    have same : ∀ {op f}, fetch g k = op → exec w op m = .ok f [] m → exec w op m' = .ok f [] m' → False := fun e e1 e2 => go e e1 e2 H pj pj'
    have a1 : ∀ {l}, p.sto p.sel = l → m.sto m.sel = l.map Prod.fst := fun e => by rw [pj.st, pj.sl, e]
    have a2 : ∀ {l}, p.sto p.sel = l → m'.sto m'.sel = l.map Prod.snd := fun e => by rw [pj'.st, pj'.sl, e]
    have st1 : ∀ l, Pj Prod.fst Prod.fst t (p.put l) (m.set m.sel (l.map Prod.fst)) := fun l => pj.set rfl rfl (fun s => rfl) pj.ip
    have st2 : ∀ l, Pj Prod.snd Prod.snd t (p.put l) (m'.set m'.sel (l.map Prod.snd)) := fun l => pj'.set rfl rfl (fun s => rfl) pj'.ip
    have rl : ∀ {z l}, p.sto p.sel = z :: l → ∀ y ∈ l, y.1.natAbs ≤ 57 := fun e y hy => (H.al _ y (by rw [e]; simp [hy])).1
    have selj : ∀ s, s = 21 ∨ s = j → fetch g k = .sel s → False := fun s hs e => by
      refine go (f := true) (t1 := t) (p1 := { p with sel := s }) (m1 := { m with sel := s }) (m1' := { m' with sel := s }) e rfl rfl ⟨H.t8, ?_, H.stk, H.que, H.un, H.ur⟩ ⟨rfl, pj.st, pj.ip⟩ ⟨rfl, pj'.st, pj'.ip⟩
      show s ≠ 27; omega
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact same (f := true) e rfl rfl
    · simp only [eval, e, exec] at h; cases h; cases hB
    · -- 맣
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · obtain ⟨y, r1, r2⟩ := evo (f := true) (o := [chr z.1]) (m1 := m.set m.sel (l.map Prod.fst)) (by simp only [exec, a1 hl]; rfl) e h
        obtain ⟨y', r1', r2'⟩ := evo (f := true) (o := [chr z.2]) (m1 := m'.set m'.sel (l.map Prod.snd)) (by simp only [exec, a2 hl]; rfl) e h'
        subst r2; subst r2'
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hT
        have az := H.al _ z (by rw [hl]; simp)
        unfold Al at az
        have c57 := hc (chr z.1) (by simp)
        have x1 : z.1 = (chr z.1).toNat := chr_code (by omega) rfl
        have x2 : z.2 = (chr z.1).toNat := chr_code (by omega) hT.1.symm
        have nd : z.1.natAbs ≠ 50 ∧ z.1.natAbs ≠ 54 := by omega
        rcases H.tail hl with q | ⟨c, q1, ⟨x, q2, q3⟩, q4⟩
        · refine ih _ _ _ _ _ _ _ _ _ _ q (st1 l) (st2 l) hT.2 (fun c h => hc c (by simp [h])) ?_ r1 r1'
          simp only [List.cons_append, List.nil_append, Bfr] at hB
          split at hB
          · cases hB
          · split at hB
            · omega
            · exact hB
        · rw [hl] at q2
          rcases List.mem_cons.1 q2 with rfl | q2
          · omega
          · exact q4 x q2 q3
    · -- 마
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · have e1 : exec w .pop m = .ok true [] (m.set m.sel (l.map Prod.fst)) := by simp only [exec, a1 hl]; rfl
        rcases H.tail hl with q | q
        · exact go e e1 (by simp only [exec, a2 hl]; rfl) q (st1 l) (st2 l)
        · obtain ⟨y, r1, r2⟩ := evo e1 e h; rw [List.nil_append] at r2; subst r2
          exact lose hw hj hok H pj rfl (rl hl) q r1 hB
    · -- ㅊ
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · have e1 : exec w .br m = .ok (decide (z.1 ≠ 0)) [] (m.set m.sel (l.map Prod.fst)) := by simp only [exec, a1 hl]; rfl
        have e2 : exec w .br m' = .ok (decide (z.1 ≠ 0)) [] (m'.set m'.sel (l.map Prod.snd)) := by
          rw [show decide (z.1 ≠ 0) = decide (z.2 ≠ 0) from decide_eq_decide.2 (not_congr (H.zero hl))]; simp only [exec, a2 hl]; rfl
        rcases H.tail hl with q | q
        · exact go e e1 e2 q (st1 l) (st2 l)
        · obtain ⟨y, r1, r2⟩ := evo e1 e h; rw [List.nil_append] at r2; subst r2
          exact lose hw hj hok H pj rfl (rl hl) q r1 hB
    · -- 밯
      have rdc : ∀ c r, I.drop t = c :: r → I.drop (t+1) = r → ∀ z : Int × Int, z = ((c.1.toNat : Int), (c.2.toNat : Int)) →
          exec w .readChr m = .ok true [] ({ m with inp := r.map Prod.fst }.push m.sel z.1) ∧ exec w .readChr m' = .ok true [] ({ m' with inp := r.map Prod.snd }.push m'.sel z.2) ∧
          Pj Prod.fst Prod.fst (t+1) (p.put (pins p.sel z (p.sto p.sel))) ({ m with inp := r.map Prod.fst }.push m.sel z.1) ∧ Pj Prod.snd Prod.snd (t+1) (p.put (pins p.sel z (p.sto p.sel))) ({ m' with inp := r.map Prod.snd }.push m'.sel z.2) := fun c r e1 e2 z hz => by
        have i1 := pj.ip; have i2 := pj'.ip; rw [e1] at i1 i2
        refine ⟨by simp only [exec, i1, List.map_cons, hz], by simp only [exec, i2, List.map_cons, hz], pj.set (l0 := ins m.sel z.1 (m.sto m.sel)) ?_ rfl (fun s => rfl) (by rw [e2]; rfl), pj'.set (l0 := ins m'.sel z.2 (m'.sto m'.sel)) ?_ rfl (fun s => rfl) (by rw [e2]; rfl)⟩
        · rw [pins_map, a1 rfl, pj.sl]
        · rw [pins_map, a2 rfl, pj'.sl]
      have eqc : ∀ (c : Char) r, I.drop t = (c, c) :: r → I.drop (t+1) = r → t < 8 → t ≠ 4 → E0 ((c.toNat : Int), (c.toNat : Int)) → (3 ≤ t → ((c.toNat : Int), (c.toNat : Int)) = (nxc t, nxc t)) → False := fun c r e1 e2 h8 h4 he h3 => by
        obtain ⟨q1, q2, q3, q4⟩ := rdc _ _ e1 e2 _ rfl
        have := H.rd h4 he h3
        rw [show min (t+1) 8 = t+1 by omega] at this
        exact go e q1 q2 this q3 q4
      have h8 := H.t8
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8) with r | r | r | r | r | r | r | r | r <;> subst r
      · exact eqc '3' _ rfl rfl (by decide) (by decide) (by unfold E0; decide) (by decide)
      · exact eqc '\n' _ rfl rfl (by decide) (by decide) (by unfold E0; decide) (by decide)
      · obtain ⟨q1, q2, q3, q4⟩ := rdc ('2', '6') _ rfl rfl (50, 54) (by decide)
        exact go e q1 q2 H.rd2 q3 q4
      · exact eqc '\n' _ rfl rfl (by decide) (by decide) (by unfold E0; decide) (by decide)
      · obtain ⟨q1, q2, q3, q4⟩ := rdc ('6', '2') _ rfl rfl (54, 50) (by decide)
        rcases H.rd6 with q | ⟨s21, z, z1, z2⟩
        · exact go e q1 q2 q q3 q4
        · -- 첫 실행에서 6 이 2 위에 놓였다
          obtain ⟨y, r1, r2⟩ := evo q1 e h; rw [List.nil_append] at r2; subst r2
          have no6 : ∀ s, ∀ y ∈ p.sto s, y.1.natAbs ≠ 54 := fun s y hy e => by have := (H.ur s y hy).2 e; omega
          have put_ : ∀ s, (p.put (pins p.sel (54, 50) (p.sto p.sel))).sto s = if s = p.sel then (54, 50) :: p.sto p.sel else p.sto s := fun s => by
            show (if s = p.sel then _ else _) = _; unfold pins; rw [if_neg s21]
          refine stuck hw hj hok (s := p.sel) _ _ _ _ ⟨⟨by rw [q3.sl]; exact H.sl, fun s v hv => ?_, fun c hc => ?_⟩, s21, fun s hs v hv => ?_, fun c hc => ?_, [54], (p.sto p.sel).map Prod.fst, ?_, by decide, fun v hv => ?_⟩ hB r1
          · rw [q3.st, put_] at hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
            split at hy
            · rcases List.mem_cons.1 hy with rfl | hy
              · decide
              · exact (H.al _ y hy).1
            · exact (H.al _ y hy).1
          · rw [q3.ip] at hc; exact (inp_ok 5 (by decide) c hc).1
          · rw [q3.st, put_, if_neg hs] at hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
            exact ⟨fun q => hs (H.un 50 (.inl rfl) _ _ y hy z z1 q z2), no6 s y hy⟩
          · rw [q3.ip] at hc; have := inp_ok 5 (by decide) c hc
            exact ⟨this.2.1 (by decide), this.2.2 (by decide)⟩
          · rw [q3.st, put_, if_pos rfl]; rfl
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; exact no6 _ y hy
      · exact eqc '\n' _ rfl rfl (by decide) (by decide) (by unfold E0; decide) (by decide)
      · exact eqc '0' _ rfl rfl (by decide) (by decide) (by unfold E0; decide) (by decide)
      · exact eqc '\n' _ rfl rfl (by decide) (by decide) (by unfold E0; decide) (by decide)
      · have i1 : m.inp = [] := pj.ip; have i2 : m'.inp = [] := pj'.ip
        have q := H.rd (z := (-1, -1)) (by decide) (by unfold E0; decide) (fun _ => rfl)
        refine go (f := true) (m1 := m.push m.sel (-1)) (m1' := m'.push m'.sel (-1)) e (by simp only [exec, i1]) (by simp only [exec, i2]) q (pj.set (l0 := ins m.sel (-1) (m.sto m.sel)) ?_ rfl (fun s => rfl) pj.ip) (pj'.set (l0 := ins m'.sel (-1) (m'.sto m'.sel)) ?_ rfl (fun s => rfl) pj'.ip)
        · rw [pins_map, a1 rfl, pj.sl]
        · rw [pins_map, a2 rfl, pj'.sl]
    · -- ㅃ
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · refine go (f := true) e ?_ ?_ (H.dup hl) (st1 _) (st2 _)
        · simp only [exec, a1 hl, List.map_cons, if_neg (show m.sel ≠ 27 from pj.sl ▸ H.sl)]
        · simp only [exec, a2 hl, List.map_cons, if_neg (show m'.sel ≠ 27 from pj'.sl ▸ H.sl)]
    · -- 나
      rcases hl : p.sto p.sel with _ | ⟨u, _ | ⟨x, l⟩⟩
      · exact same (f := false) e (by simp only [exec, bin, a1 hl]; rfl) (by simp only [exec, bin, a2 hl]; rfl)
      · exact same (f := false) e (by simp only [exec, bin, a1 hl]; rfl) (by simp only [exec, bin, a2 hl]; rfl)
      · by_cases h0 : u.1 = 0
        · simp only [eval, e, exec, bin, a1 hl, List.map_cons, h0, if_true] at h; cases h
        have h0' : u.2 ≠ 0 := fun r => h0 ((H.zero hl).2 r)
        have au := H.al _ u (by rw [hl]; simp); have ax := H.al _ x (by rw [hl]; simp)
        have d1 := div_small au.1 ax.1 h0; have d2 := div_small au.2.1 ax.2.1 h0'
        have e1 : exec w .div m = .ok true [] (m.set m.sel ((pins p.sel (dv x u) l).map Prod.fst)) := by
          simp only [exec, bin, a1 hl, List.map_cons, if_neg h0]; rw [hw _ (by omega) (by omega), pins_map, pj.sl]
        have e2 : exec w .div m' = .ok true [] (m'.set m'.sel ((pins p.sel (dv x u) l).map Prod.snd)) := by
          simp only [exec, bin, a2 hl, List.map_cons, if_neg h0']; rw [hw _ (by omega) (by omega), pins_map, pj'.sl]
        rcases H.op hl h0 with q | q
        · exact go e e1 e2 q (st1 _) (st2 _)
        · obtain ⟨y, r1, r2⟩ := evo e1 e h; rw [List.nil_append] at r2; subst r2
          refine lose hw hj hok H pj rfl (fun y hy => ?_) q r1 hB
          rcases pins_mem.1 hy with rfl | hy
          · exact d1.1
          · exact rl hl y (by simp [hy])
    · exact selj 21 (.inl rfl) e
    · exact selj j (.inr rfl) e
end
end Aheui.Quot

namespace Aheui
open Quot Wall
/-- **산술이 `나` 뿐이고 `ㅆ` 이 없으면, 통로가 아닌 저장 공간을 하나 더 골라 써도 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 이다. 글자가 몇 개든, 배치가 어떻든 그렇다. -/
theorem no_div_shelf {w : Int → Int} {j : Nat} {src : List Char} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hj : j ≠ 27) (hok : ∀ k, Osd j (fetch (rows src) k)) : ¬ Solves w src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [2, 6, 0] (by unfold Valid; decide)
  obtain ⟨n', T', e', a'⟩ := h [6, 2, 0] (by unfold Valid; decide)
  obtain ⟨v, hv⟩ := acc a; obtain ⟨v', hv'⟩ := acc a'
  have s1 : text (sort [2, 6, 0]) = "0\n2\n6".toList ++ ['\n'] := by decide
  have s2 : text (sort [6, 2, 0]) = "0\n2\n6".toList ++ ['\n'] := by decide
  have hT : T = "0\n2\n6".toList ∨ T = "0\n2\n6".toList ++ ['\n'] := by
    rw [s1] at hv; cases v
    · exact .inl (List.append_cancel_right (show T ++ ['\n'] = _ from hv))
    · exact .inr ((List.append_nil T).symm.trans hv)
  refine pairq hw hj hok n n' start 0 ⟨0, fun _ => []⟩ (mem0 _) (mem0 _) T T' v v' ⟨by decide, by decide, fun s _ => .inl (by simp), ⟨by simp, .of (by decide) (by decide)⟩, (fun c _ s s' z hz => by cases hz), fun s z hz => by cases hz⟩
    ⟨rfl, fun _ => rfl, by decide⟩ ⟨rfl, fun _ => rfl, by decide⟩ (by rw [hv, hv', s1, s2]) ?_ ?_ e e'
  · rcases hT with rfl | rfl <;> decide
  · rcases hT with rfl | rfl <;> decide
end Aheui
#print axioms Aheui.no_div_shelf
