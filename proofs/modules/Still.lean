import Tape
import Early
/-! # `자` 와 `파`
  산술이 `자` 이면 결과는 0 과 1 뿐이다. 그러니 없어진 글자는 다시 나오지 않는다. 입력은 `4⏎6⏎44⏎82⏎0⏎` 하나이고 정답은 `0⏎6⏎44⏎82⏎` 이다.
  * 큐: `0` 을 먼저 찍어야 하는데 8 과 2 가 그 앞에 있다. `파` 는 하나만 붙들 수 있으므로 하나는 없어진다.
  * 기본 스택: 8 이나 2 의 위에 6 과 4 가 함께 있는 일은 없다(`파` 는 맨 위의 둘만 바꾼다). 6 을 찍을 때 6 이 맨 위에 있으므로 4 는 8 과 2 의 아래에만 있다. 그러면 4 를 찍기 전에 8 이나 2 가 없어진다.
  * 중간에 `상` 을 지나면 그때까지 읽은 글자가 없어진다. -/
namespace Aheui
open Wall

/-- 값의 크기만 적는다. l 은 고른 곳, i 는 남은 입력이다. -/
structure Sb where
  l : List Nat
  i : List Nat

/-- 산술의 결과는 글자가 아니다. -/
def Ju (z : Nat) : Prop := z < 48 ∨ 57 < z

/-- 한 걸음. u 는 값을 넣는 법이다(스택이면 앞에, 큐이면 뒤에). -/
inductive Sm (u : Nat → List Nat → List Nat) (σ : Sb) : Option Nat → Sb → Prop where
  | id : Sm u σ none σ
  | pop {x l} : σ.l = x :: l → Sm u σ none { σ with l := l }
  | pr {x l} : σ.l = x :: l → Sm u σ (some x) { σ with l := l }
  | rd {c r} : σ.i = c :: r → Sm u σ none ⟨u c σ.l, r⟩
  | eof : σ.i = [] → Sm u σ none { σ with l := u 1 σ.l }
  | dup {x l} : σ.l = x :: l → Sm u σ none { σ with l := x :: x :: l }
  | op {p q l z} : σ.l = p :: q :: l → Ju z → Sm u σ none { σ with l := u z l }
  | sw {p q l} : σ.l = p :: q :: l → Sm u σ none { σ with l := q :: p :: l }

def us (v : Nat) (l : List Nat) : List Nat := v :: l
def uq (v : Nat) (l : List Nat) : List Nat := l ++ [v]

/-- G0 는 기본 스택에서, G1 은 `상` 을 지난 뒤의 실행이다. -/
structure Runs3 (G0 G1 : Nat → Sb → List Char → Prop) : Prop where
  z0 : ∀ σ T, ¬ G0 0 σ T
  z1 : ∀ σ T, ¬ G1 0 σ T
  s0 : ∀ n σ T, G0 (n+1) σ T → T = [] ∨ (∃ σ', Sm us σ none σ' ∧ G0 n σ' T) ∨ (∃ x σ' c T', Hd x T c T' ∧ Sm us σ (some x) σ' ∧ G0 n σ' T') ∨ G1 n { σ with l := [] } T
  s1 : ∀ n σ T, G1 (n+1) σ T → T = [] ∨ (∃ σ', Sm uq σ none σ' ∧ G1 n σ' T) ∨ ∃ x σ' c T', Hd x T c T' ∧ Sm uq σ (some x) σ' ∧ G1 n σ' T'

variable {G0 G1 : Nat → Sb → List Char → Prop}

theorem Sm.keep {u σ o σ' p} (h : Sm u σ o σ') (hu : ∀ v l x, x ∈ u v l → x = v ∨ x ∈ l) (hp : 48 ≤ p ∧ p ≤ 57) (h1 : p ∉ σ.l) (h3 : p ∉ σ.i) : p ∉ σ'.l ∧ p ∉ σ'.i := by
  cases h with
  | id => exact ⟨h1, h3⟩
  | pop e => rw [e] at h1; exact ⟨fun h => h1 (by simp [h]), h3⟩
  | pr e => rw [e] at h1; exact ⟨fun h => h1 (by simp [h]), h3⟩
  | rd e =>
    rw [e] at h3
    exact ⟨fun h => (hu _ _ _ h).elim (fun q => h3 (by simp [q])) h1, fun h => h3 (by simp [h])⟩
  | eof e => exact ⟨fun h => (hu _ _ _ h).elim (fun q => by omega) h1, h3⟩
  | dup e => exact ⟨fun h => h1 (by rw [e]; rcases List.mem_cons.1 h with q | q; simp [q]; exact q), h3⟩
  | op e hz =>
    refine ⟨fun h => (hu _ _ _ h).elim (fun q => ?_) fun q => h1 (by rw [e]; simp [q]), h3⟩
    unfold Ju at hz; omega
  | sw e => exact ⟨fun h => h1 (by rw [e]; simp only [List.mem_cons] at h ⊢; rcases h with q | q | q <;> simp [q]), h3⟩

theorem uq_mem : ∀ v l x, x ∈ uq v l → x = v ∨ x ∈ l := fun v l x h => by simpa [uq, or_comm] using h
theorem us_mem : ∀ v l x, x ∈ us v l → x = v ∨ x ∈ l := fun _ _ _ h => List.mem_cons.1 h

/-- 없어진 글자는 다시 나오지 않는다. -/
theorem gone_q (H : Runs3 G0 G1) {p : Nat} (hp : 48 ≤ p ∧ p ≤ 57) : ∀ n σ T, p ∉ σ.l → p ∉ σ.i → G1 n σ T → ∀ c ∈ T, c.toNat ≠ p := by
  intro n; induction n with
  | zero => intro σ T _ _ h; exact absurd h (H.z1 _ _)
  | succ n ih =>
    intro σ T h1 h3 h
    rcases H.s1 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩
    · simp
    · obtain ⟨a, c⟩ := hm.keep uq_mem hp h1 h3; exact ih _ _ a c e
    · obtain ⟨a1, c1⟩ := hm.keep uq_mem hp h1 h3
      intro d hd
      rcases List.mem_cons.1 hd with q | q
      · subst q; intro e'
        have := hc p e' (by omega) (by omega)
        subst this
        cases hm with
        | pr e1 => exact h1 (by rw [e1]; simp)
      · exact ih _ _ a1 c1 e d q
theorem gone_s (H : Runs3 G0 G1) {p : Nat} (hp : 48 ≤ p ∧ p ≤ 57) : ∀ n σ T, p ∉ σ.l → p ∉ σ.i → G0 n σ T → ∀ c ∈ T, c.toNat ≠ p := by
  intro n; induction n with
  | zero => intro σ T _ _ h; exact absurd h (H.z0 _ _)
  | succ n ih =>
    intro σ T h1 h3 h
    rcases H.s0 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩ | e
    · simp
    · obtain ⟨a, c⟩ := hm.keep us_mem hp h1 h3; exact ih _ _ a c e
    · obtain ⟨a1, c1⟩ := hm.keep us_mem hp h1 h3
      intro d hd
      rcases List.mem_cons.1 hd with q | q
      · subst q; intro e'
        have := hc p e' (by omega) (by omega)
        subst this
        cases hm with
        | pr e1 => exact h1 (by rw [e1]; simp)
      · exact ih _ _ a1 c1 e d q
    · exact gone_q H hp n { σ with l := [] } T (fun h => by cases h) h3 e

/-! ### 큐 -/

/-- 8 과 2 가 `0` 의 앞에 있다. -/
structure Kq (σ : Sb) (X Y : List Nat) : Prop where
  s : σ.l ++ σ.i = X ++ Y
  x : ∀ v ∈ X, v ≠ 48
  y : ∀ v ∈ Y, v ≠ 50 ∧ v ≠ 56

theorem putn {v : Nat} {t u X Y : List Nat} (h : t ++ u = X ++ Y) : ∃ X' Y', t ++ (v :: u) = X' ++ Y' ∧ (∀ x ∈ X', x ∈ X ∨ x = v) ∧ ∀ y ∈ Y', y ∈ Y ∨ y = v := by
  rcases List.append_eq_append_iff.1 h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact ⟨t ++ (v :: m), Y, by simp, fun x hx => by simp at hx ⊢; rcases hx with h | h | h <;> simp [h], fun v hv => .inl hv⟩
  · exact ⟨X, m ++ (v :: u), by simp, fun x hx => .inl hx, fun x hx => by simp at hx ⊢; rcases hx with h | h | h <;> simp [h]⟩

theorem q_no (H : Runs3 G0 G1) : ∀ n σ X Y T, Kq σ X Y → (∃ d ∈ T, d.toNat = 50) → (∃ d ∈ T, d.toNat = 56) → G1 n σ ('0' :: T) → False := by
  intro n; induction n with
  | zero => intro σ X Y T _ _ _ h; exact H.z1 _ _ h
  | succ n ih =>
    intro σ X Y T K t1 t2 h
    have inX : ∀ p, (p = 50 ∨ p = 56) → p ∈ X := fun p hp => by
      apply Classical.byContradiction; intro hn
      have hS : p ∉ σ.l ++ σ.i := fun h => by
        rw [K.s] at h
        rcases List.mem_append.1 h with q | q
        · exact hn q
        · have := K.y p q; omega
      have g := gone_q H (p := p) (by omega) _ _ _ (fun h => hS (List.mem_append_left _ h)) (fun h => hS (List.mem_append_right _ h)) h
      rcases hp with rfl | rfl
      · obtain ⟨d, hd, e⟩ := t1; exact g d (by simp [hd]) e
      · obtain ⟨d, hd, e⟩ := t2; exact g d (by simp [hd]) e
    obtain ⟨x1, x2, X, rfl⟩ : ∃ x1 x2 X', X = x1 :: x2 :: X' := by
      have a := inX 50 (.inl rfl); have b := inX 56 (.inr rfl)
      rcases X with _ | ⟨x1, _ | ⟨x2, X⟩⟩
      · cases a
      · simp at a b; omega
      · exact ⟨x1, x2, X, rfl⟩
    have hx1 := K.x x1 (by simp); have hx2 := K.x x2 (by simp)
    have hd : ∀ {x l}, σ.l = x :: l → x = x1 ∧ l ++ σ.i = x2 :: X ++ Y := fun e => by
      have := K.s; rw [e] at this; simp only [List.cons_append, List.cons.injEq] at this; exact this
    rcases H.s1 n σ _ h with h | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨h, hc⟩, hm, e⟩
    · cases h
    · cases hm with
      | id => exact ih _ _ _ T K t1 t2 e
      | pop e1 =>
        exact ih _ (x2 :: X) Y T ⟨(hd e1).2, fun v hv => K.x v (by simp only [List.mem_cons] at hv ⊢; rcases hv with q | q <;> simp [q]), K.y⟩ t1 t2 e
      | rd e1 =>
        refine ih _ _ _ T ⟨?_, K.x, K.y⟩ t1 t2 e
        rw [← K.s, e1]; simp [uq]
      | eof e1 =>
        refine ih _ (x1 :: x2 :: X) (Y ++ [1]) T ⟨?_, K.x, fun v hv => ?_⟩ t1 t2 e
        · have := K.s; simp only [e1, List.append_nil] at this ⊢
          show uq 1 σ.l = _; unfold uq; rw [this]; simp
        · rcases List.mem_append.1 hv with q | q
          · exact K.y v q
          · rw [List.mem_singleton.1 q]; decide
      | @dup x l e1 =>
        refine ih _ (x1 :: x1 :: x2 :: X) Y T ⟨?_, fun v hv => ?_, K.y⟩ t1 t2 e
        · obtain ⟨rfl, q⟩ := hd e1
          show x :: x :: l ++ σ.i = _; simp only [List.cons_append]; rw [q]; rfl
        · rcases List.mem_cons.1 hv with q | q
          · rw [q]; exact hx1
          · exact K.x v q
      | @op p q l z e1 hz =>
        obtain ⟨rfl, r⟩ := hd e1
        simp only [List.cons_append, List.cons.injEq] at r
        obtain ⟨rfl, r⟩ := r
        unfold Ju at hz
        obtain ⟨X', Y', s1, s2, s3⟩ := putn (v := z) r
        refine ih _ X' Y' T ⟨?_, fun v hv => ?_, fun v hv => ?_⟩ t1 t2 e
        · rw [← s1]; simp [uq]
        · rcases s2 v hv with q | q
          · exact K.x v (by simp [q])
          · omega
        · rcases s3 v hv with q | q
          · exact K.y v q
          · omega
      | @sw p q l e1 =>
        obtain ⟨rfl, r⟩ := hd e1
        simp only [List.cons_append, List.cons.injEq] at r
        obtain ⟨rfl, r⟩ := r
        refine ih _ (q :: p :: X) Y T ⟨?_, fun v hv => K.x v ?_, K.y⟩ t1 t2 e
        · show q :: p :: l ++ σ.i = _; simp [r]
        · simp only [List.mem_cons] at hv ⊢; rcases hv with q | q | q <;> simp [q]
    · cases h
      have := hc 48 (by decide) (by omega) (by omega)
      subst this
      cases hm with
      | pr e1 => exact hx1 (hd e1).1.symm

/-! ### 기본 스택 -/

/-- 6 을 찍은 뒤: 4 는 8 과 2 의 위에 없다. -/
theorem s2_no (H : Runs3 G0 G1) : ∀ n σ T, σ.l.Pairwise (fun u v => ¬ (u = 52 ∧ (v = 50 ∨ v = 56))) → (∀ c ∈ σ.i, c < 48) → Bfr 52 50 T = true → Bfr 52 56 T = true → G0 n σ T → False := by
  intro n; induction n with
  | zero => intro σ T _ _ _ _ h; exact H.z0 _ _ h
  | succ n ih =>
    intro σ T P hi t1 t2 h
    have ih : ∀ {σ T}, G0 n σ T → σ.l.Pairwise (fun u v => ¬ (u = 52 ∧ (v = 50 ∨ v = 56))) → (∀ c ∈ σ.i, c < 48) → Bfr 52 50 T = true → Bfr 52 56 T = true → False := fun h a b c d => ih _ _ a b c d h
    have dead : ∀ {n σ T} p, (p = 50 ∨ p = 56) → p ∉ σ.l → (∀ c ∈ σ.i, c < 48) → (∃ d ∈ T, d.toNat = p) → G0 n σ T → False := fun p hp h1 h2 ⟨d, d1, d2⟩ h =>
      gone_s H (p := p) (by omega) _ _ _ h1 (fun q => by have := h2 p q; omega) h d d1 d2
    have m1 := bfr_in t1; have m2 := bfr_in t2
    have cv : ∀ {T : List Char} {p : Nat}, (∃ d ∈ T, (d.toNat : Int) = (p : Int)) → ∃ d ∈ T, d.toNat = p := fun ⟨d, a, b⟩ => ⟨d, a, by omega⟩
    have cons : ∀ {v l}, l.Pairwise (fun u v => ¬ (u = 52 ∧ (v = 50 ∨ v = 56))) → v ≠ 52 → (v :: l).Pairwise (fun u v => ¬ (u = 52 ∧ (v = 50 ∨ v = 56))) :=
      fun h1 h2 => List.pairwise_cons.2 ⟨fun a _ e => h2 e.1, h1⟩
    rcases H.s0 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩ | e
    · cases t1
    · cases hm with
      | id => exact ih e P hi t1 t2
      | pop e1 => rw [e1] at P; exact ih e (List.pairwise_cons.1 P).2 hi t1 t2
      | @rd c r e1 =>
        have := hi c (by rw [e1]; simp)
        exact ih e (cons P (by omega)) (fun d hd => hi d (by rw [e1]; simp [hd])) t1 t2
      | eof e1 => exact ih e (cons P (by omega)) hi t1 t2
      | @dup x l e1 =>
        rw [e1] at P
        refine ih e (List.pairwise_cons.2 ⟨fun b hb q => ?_, P⟩) hi t1 t2
        rcases List.mem_cons.1 hb with r | r
        · omega
        · exact (List.pairwise_cons.1 P).1 b r q
      | @op p q l z e1 hz =>
        rw [e1] at P
        have P1 := List.pairwise_cons.1 P; have P2 := List.pairwise_cons.1 P1.2
        unfold Ju at hz
        exact ih e (cons P2.2 (by omega)) hi t1 t2
      | @sw p q l e1 =>
        rw [e1] at P
        have P1 := List.pairwise_cons.1 P; have P2 := List.pairwise_cons.1 P1.2
        by_cases hq : q = 52 ∧ (p = 50 ∨ p = 56)
        · -- 4 가 올라왔으면 8 이나 2 가 없다
          have np : ∀ v, (v = 50 ∨ v = 56) → v ∉ l := fun v hv h => P2.1 v h ⟨hq.1, hv⟩
          by_cases hp : p = 50
          · exact dead (σ := { σ with l := q :: p :: l }) 56 (.inr rfl) (by show 56 ∉ q :: p :: l; simp only [List.mem_cons, not_or]; exact ⟨by omega, by omega, np 56 (.inr rfl)⟩) hi (cv m2) e
          · exact dead (σ := { σ with l := q :: p :: l }) 50 (.inl rfl) (by show 50 ∉ q :: p :: l; simp only [List.mem_cons, not_or]; exact ⟨by omega, by omega, np 50 (.inl rfl)⟩) hi (cv m1) e
        · refine ih e (List.pairwise_cons.2 ⟨fun b hb r => ?_, List.pairwise_cons.2 ⟨fun b hb => P1.1 b (by simp [hb]), P2.2⟩⟩) hi t1 t2
          rcases List.mem_cons.1 hb with r' | r'
          · subst r'; exact hq r
          · exact P2.1 b r' r
    · cases hm with
      | @pr _ l e1 =>
        rw [e1] at P
        have P1 := List.pairwise_cons.1 P
        by_cases h52 : c.toNat = 52
        · have ha := hc 52 h52 (by omega) (by omega)
          exact dead (σ := { σ with l := l }) 50 (.inl rfl) (fun q => P1.1 50 q ⟨ha, .inl rfl⟩) hi (cv (bfr_hd t1 (by omega))) e
        · exact ih e P1.2 hi (bfr_tl t1 (by omega)).1 (bfr_tl t2 (by omega)).1
    · exact absurd (cv m1) fun ⟨d, d1, d2⟩ => gone_q H (p := 50) (by omega) n { σ with l := [] } T (fun h => by cases h) (fun q => by have := hi 50 q; omega) e d d1 d2

/-- 8 이나 2 의 위에 6 과 4 가 함께 있지 않다. -/
def P2 (l : List Nat) : Prop := ∀ p v q, l = p ++ v :: q → (v = 50 ∨ v = 56) → ¬ (54 ∈ p ∧ 52 ∈ p)
theorem P2.cons {c l} (h : P2 l) (hc : (c = 54 ∨ c = 52) → 50 ∉ l ∧ 56 ∉ l) : P2 (c :: l) := by
  intro p v q e hv ⟨h1, h2⟩
  rcases p with _ | ⟨x, p⟩
  · cases h1
  · simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    have hv' : v ∈ l := by rw [e]; simp
    by_cases h3 : c = 54 ∨ c = 52
    · have := hc h3
      rcases hv with rfl | rfl
      · exact this.1 hv'
      · exact this.2 hv'
    · refine h p v q e hv ⟨(List.mem_cons.1 h1).resolve_left (by omega), (List.mem_cons.1 h2).resolve_left (by omega)⟩
theorem P2.tail {c l} (h : P2 (c :: l)) : P2 l := fun p v q e hv hh => h (c :: p) v q (by rw [e]; rfl) hv ⟨List.mem_cons_of_mem _ hh.1, List.mem_cons_of_mem _ hh.2⟩
theorem P2.dup {a l} (h : P2 (a :: l)) : P2 (a :: a :: l) := by
  intro p v q e hv ⟨h1, h2⟩
  rcases p with _ | ⟨x, p⟩
  · cases h1
  · simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, e⟩ := e
    rcases p with _ | ⟨y, p⟩
    · simp at h1 h2; omega
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact h (a :: p) v q (by rw [e]; rfl) hv ⟨by simpa using h1, by simpa using h2⟩
theorem P2.swap {a b l} (h : P2 (a :: b :: l)) : P2 (b :: a :: l) := by
  intro p v q e hv ⟨h1, h2⟩
  rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩
  · cases h1
  · simp at h1 h2; omega
  · simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    refine h (a :: b :: p) v q (by rw [e]; rfl) hv ⟨?_, ?_⟩
    · simp only [List.mem_cons] at h1 ⊢; rcases h1 with r | r | r <;> simp [r]
    · simp only [List.mem_cons] at h2 ⊢; rcases h2 with r | r | r <;> simp [r]

/-- 순서쌍마다의 조건은 뒤의 것에서 자른 꼴로 볼 수 있다. -/
theorem pw_split {R : Nat → Nat → Prop} : ∀ {l : List Nat}, (∀ p u v q, l = p ++ v :: q → u ∈ p → R u v) → l.Pairwise R
  | [], _ => .nil
  | x :: l, h => List.pairwise_cons.2 ⟨fun b hb => by
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hb
      exact h (x :: p) x b q rfl (by simp), pw_split fun p u v q e hu => h (x :: p) u v q (by rw [e]; rfl) (by simp [hu])⟩

/-- 6 을 찍기 전 -/
structure S1 (σ : Sb) (T : List Char) : Prop where
  p : P2 σ.l
  io : σ.i.Pairwise fun a b => (a = 50 ∨ a = 56) → ¬ (b = 54 ∨ b = 52)
  un : (∃ c ∈ σ.i, c = 54 ∨ c = 52) → 50 ∉ σ.l ∧ 56 ∉ σ.l
  w : ((∃ T', T = '0' :: T') ∧ 48 ∉ σ.l ∧ ∃ X Y, σ.i = X ++ 48 :: Y ∧ (∀ v ∈ X, v ≠ 48) ∧ ∀ v ∈ Y, v < 48) ∨ ∀ c ∈ σ.i, c < 48
  t1 : Bfr 54 52 T = true
  t2 : Bfr 52 50 T = true
  t3 : Bfr 52 56 T = true

theorem s1_no (H : Runs3 G0 G1) : ∀ n σ T, S1 σ T → G0 n σ T → False := by
  intro n; induction n with
  | zero => intro σ T _ h; exact H.z0 _ _ h
  | succ n ih =>
    intro σ T S h
    obtain ⟨p, io, un, wt, t1, t2, t3⟩ := S
    have cv : ∀ {T : List Char} {p : Nat}, (∃ d ∈ T, (d.toNat : Int) = (p : Int)) → ∃ d ∈ T, d.toNat = p := fun ⟨d, a, b⟩ => ⟨d, a, by omega⟩
    rcases H.s0 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩ | e
    · cases t1
    · -- 값이 넣기 전에도 있던 것이거나 작은 것일 때
      have same : ∀ {l}, P2 l → (∀ v ∈ l, 48 ≤ v → v ≤ 57 → v ∈ σ.l) → S1 { σ with l := l } T := fun h1 h2 =>
        ⟨h1, io, fun h => ⟨fun q => (un h).1 (h2 _ q (by omega) (by omega)), fun q => (un h).2 (h2 _ q (by omega) (by omega))⟩, wt.imp (fun h => ⟨h.1, fun q => h.2.1 (h2 _ q (by omega) (by omega)), h.2.2⟩) id, t1, t2, t3⟩
      cases hm with
      | id => exact ih _ _ ⟨p, io, un, wt, t1, t2, t3⟩ e
      | pop e1 => rw [e1] at p same; exact ih _ _ (same p.tail fun v hv _ _ => by simp [hv]) e
      | @rd c r e1 =>
        rw [e1] at io un wt
        have io' := List.pairwise_cons.1 io
        refine ih _ _ ⟨p.cons fun h => un ⟨c, by simp, h⟩, io'.2, fun hh => ?_, ?_, t1, t2, t3⟩ e
        · obtain ⟨d, hd, h⟩ := hh
          have := un ⟨d, by simp [hd], h⟩
          have h' := fun q => io'.1 d hd q h
          refine ⟨fun q => (List.mem_cons.1 q).elim (fun q => h' (.inl q.symm)) this.1, fun q => (List.mem_cons.1 q).elim (fun q => h' (.inr q.symm)) this.2⟩
        · rcases wt with ⟨w1, w2, X, Y, w3, w4, w5⟩ | wt
          · rcases X with _ | ⟨x, X⟩
            · simp only [List.nil_append, List.cons.injEq] at w3
              exact .inr fun d hd => w5 d (w3.2 ▸ hd)
            · simp only [List.cons_append, List.cons.injEq] at w3
              obtain ⟨rfl, w3⟩ := w3
              refine .inl ⟨w1, fun q => ?_, X, Y, w3, fun v hv => w4 v (by simp [hv]), w5⟩
              rcases List.mem_cons.1 q with q | q
              · exact w4 c (by simp) q.symm
              · exact w2 q
          · exact .inr fun d hd => wt d (by simp [hd])
      | eof e1 => exact ih _ _ (same (p.cons fun h => by omega) fun v hv h _ => (List.mem_cons.1 hv).resolve_left (by omega)) e
      | dup e1 =>
        rw [e1] at p same
        exact ih _ _ (same p.dup fun v hv _ _ => by rcases List.mem_cons.1 hv with q | q; simp [q]; exact q) e
      | @op a b l z e1 hz =>
        rw [e1] at p same
        unfold Ju at hz
        refine ih _ _ (same (l := z :: l) (p.tail.tail.cons fun h => by omega) fun v hv h1 h2 => ?_) e
        rcases List.mem_cons.1 hv with q | q
        · omega
        · simp [q]
      | sw e1 =>
        rw [e1] at p same
        exact ih _ _ (same p.swap fun v hv _ _ => by simp only [List.mem_cons] at hv ⊢; rcases hv with q | q | q <;> simp [q]) e
    · cases hm with
      | @pr _ l e1 =>
        have wt : ∀ c ∈ σ.i, c < 48 := by
          rcases wt with ⟨⟨t, w0⟩, w1, _⟩ | wt
          · cases w0; exact absurd (hc 48 (by decide) (by omega) (by omega)) fun q => w1 (by rw [e1]; simp [q])
          · exact wt
        rw [e1] at p
        by_cases h54 : c.toNat = 54
        · have ha := hc 54 h54 (by omega) (by omega)
          subst ha
          refine s2_no H n { σ with l := l } T' ?_ wt (bfr_tl t2 (by omega)).1 (bfr_tl t3 (by omega)).1 e
          -- 6 이 맨 위에 있으므로 4 는 8 과 2 의 위에 없다
          refine pw_split fun p' u v q e' hu ⟨h1, h2⟩ => ?_
          subst h1
          exact p (54 :: p') v q (by have e' : l = p' ++ v :: q := e'; rw [e']; rfl) h2 ⟨by simp, List.mem_cons_of_mem _ hu⟩
        · have r1 := bfr_tl t1 (by omega)
          have r2 := bfr_tl t2 (by omega)
          have r3 := bfr_tl t3 (by omega)
          exact ih { σ with l := l } T' ⟨p.tail, io, fun ⟨d, hd, h⟩ => absurd (wt d hd) (by omega), .inr wt, r1.1, r2.1, r3.1⟩ e
    · rcases wt with ⟨⟨T', rfl⟩, _, X, Y, w3, w4, w5⟩ | wt
      · have z : (('0' : Char).toNat : Int) = 48 := by decide
        refine q_no H n { σ with l := [] } X (48 :: Y) T' ⟨w3, w4, fun v hv => ?_⟩ (cv (bfr_in (bfr_tl t2 (by omega)).1)) (cv (bfr_in (bfr_tl t3 (by omega)).1)) e
        rcases List.mem_cons.1 hv with q | q
        · omega
        · have := w5 v q; omega
      · obtain ⟨d, d1, d2⟩ := cv (p := 50) (bfr_in t2)
        exact gone_q H (p := 50) (by omega) n { σ with l := [] } T (fun h => by cases h) (fun q => by have := wt 50 q; omega) e d d1 d2


/-! ### 실제 실행 -/

/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 파, 그리고 산술 A -/
def Ost (A : Op) (o : Op) : Prop := o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel 21 ∨ o = .swap ∨ o = A

variable {w : Int → Int} {g : List (List Char)} {A : Op}

/-- 저장 공간의 값마다 I 가 지켜지고, 그런 값끼리의 결과가 `Ju` 이면 위의 논증을 쓸 수 있다. -/
theorem runs3_of {f : Int → Int → Option Int} (hf : binFun w A = some f) (hok : ∀ k, Ost A (fetch g k)) {I : Int → Prop} {C : Char → Prop}
    (rd : ∀ c, C c → I c.toNat) (m1 : I (-1)) (op : ∀ a b v, I a → I b → f b a = some v → I v ∧ Ju v.natAbs) :
    Runs3 (fun n σ T => ∃ k l i, (∀ v ∈ l, I v) ∧ (∀ c ∈ i, C c) ∧ (⟨nab l, i.map Char.toNat⟩ : Sb) = σ ∧ veval w g n k 0 l i = some T)
      (fun n σ T => ∃ k l i, (∀ v ∈ l, I v) ∧ (∀ c ∈ i, C c) ∧ (⟨nab l, i.map Char.toNat⟩ : Sb) = σ ∧ veval w g n k 21 l i = some T) := by
  -- 한 걸음: 고르는 것이 아니면 u 로 넣는 걸음이다
  have step : ∀ s u, (∀ v (l : List Int), nab (ins s v l) = u v.natAbs (nab l)) → ∀ n k l i T, (∀ v ∈ l, I v) → (∀ c ∈ i, C c) → veval w g (n+1) k s l i = some T →
      T = [] ∨ (∃ σ', Sm u ⟨nab l, i.map Char.toNat⟩ none σ' ∧ ∃ k l i, (∀ v ∈ l, I v) ∧ (∀ c ∈ i, C c) ∧ (⟨nab l, i.map Char.toNat⟩ : Sb) = σ' ∧ veval w g n k s l i = some T) ∨
      (∃ x σ' c T', Hd x T c T' ∧ Sm u ⟨nab l, i.map Char.toNat⟩ (some x) σ' ∧ ∃ k l i, (∀ v ∈ l, I v) ∧ (∀ c ∈ i, C c) ∧ (⟨nab l, i.map Char.toNat⟩ : Sb) = σ' ∧ veval w g n k s l i = some T') ∨
      s ≠ 21 ∧ ∃ k l, (∀ v ∈ l, I v) ∧ l = [] ∧ veval w g n k 21 l i = some T := by
    intro s u hu n k l i T hl hi h
    have mi : ∀ {v l}, I v → (∀ x ∈ l, I x) → ∀ x ∈ ins s v l, I x := fun h1 h2 x hx => by
      rcases in_ins.1 hx with q | q
      · rw [q]; exact h1
      · exact h2 x q
    have go : ∀ {f l' i'}, vexec w (fetch g k) s l i = .ok f [] s l' i' → (∀ v ∈ l', I v) → (∀ c ∈ i', C c) → Sm u ⟨nab l, i.map Char.toNat⟩ none ⟨nab l', i'.map Char.toNat⟩ → _ := fun {f l' i'} e a b c =>
      (by obtain ⟨y, e1, e2⟩ := veval_ok e h
          exact ⟨_, c, _, l', i', a, b, rfl, by rw [e1, e2]; rfl⟩ :
        ∃ σ', Sm u ⟨nab l, i.map Char.toNat⟩ none σ' ∧ ∃ k l i, (∀ v ∈ l, I v) ∧ (∀ c ∈ i, C c) ∧ (⟨nab l, i.map Char.toNat⟩ : Sb) = σ' ∧ veval w g n k s l i = some T)
    have t2 : ∀ {a : Int} {l' : List Int}, l = a :: l' → ∀ v ∈ l', I v := fun e v hv => hl v (by rw [e]; simp [hv])
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact .inr (.inl (go (f := true) (by rw [e]; rfl) hl hi .id))
    · simp only [veval, e, vexec] at h; cases h; exact .inl rfl
    · rcases hc : l with _ | ⟨a, t⟩
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e]; rfl) hl hi .id))
      · obtain ⟨y, e1, rfl⟩ := veval_ok (f := true) (o := [chr a]) (s' := s) (l' := t) (i' := i) (by rw [e, hc]; rfl) h
        refine .inr (.inr (.inl ⟨a.natAbs, _, chr a, y, ⟨rfl, fun p hp h2 h3 => ?_⟩, .pr rfl, _, t, i, t2 hc, hi, rfl, e1⟩))
        have := chr_code (v := a) (c := chr a) (by omega) rfl; omega
    · rcases hc : l with _ | ⟨a, t⟩
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e]; rfl) hl hi .id))
      · exact .inr (.inl (hc ▸ go (f := true) (by rw [e, hc]; rfl) (t2 hc) hi (by rw [hc]; exact .pop rfl)))
    · rcases hc : l with _ | ⟨a, t⟩
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e]; rfl) hl hi .id))
      · exact .inr (.inl (hc ▸ go (f := decide (a ≠ 0)) (by rw [e, hc]; rfl) (t2 hc) hi (by rw [hc]; exact .pop rfl)))
    · rcases hc : i with _ | ⟨c, r⟩
      · exact .inr (.inl (hc ▸ go (f := true) (l' := ins s (-1) l) (i' := []) (by rw [e, hc]; rfl) (mi m1 hl) (by simp) (by rw [hu, hc]; exact .eof rfl)))
      · exact .inr (.inl (hc ▸ go (f := true) (l' := ins s (c.toNat : Int) l) (i' := r) (by rw [e, hc]; rfl) (mi (rd c (hi c (by rw [hc]; simp))) hl) (fun d hd => hi d (by rw [hc]; simp [hd])) (by rw [hu, hc]; exact .rd rfl)))
    · rcases hc : l with _ | ⟨a, t⟩
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e]; rfl) hl hi .id))
      · exact .inr (.inl (hc ▸ go (f := true) (l' := a :: a :: t) (by rw [e, hc]; rfl) (fun v hv => hl v (by rw [hc]; simpa using hv)) hi (by rw [hc]; exact .dup rfl)))
    · by_cases hs : s = 21
      · subst hs; exact .inr (.inl (go (f := true) (by rw [e]; rfl) hl hi .id))
      · obtain ⟨y, e1, e2⟩ := veval_ok (f := true) (o := []) (s' := 21) (l' := []) (i' := i) (by rw [e]; simp only [vexec, if_neg hs]) h
        exact .inr (.inr (.inr ⟨hs, _, [], by simp, rfl, by rw [e1, e2]; rfl⟩))
    · rcases hc : l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e]; rfl) hl hi .id))
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e]; rfl) hl hi .id))
      · exact .inr (.inl (hc ▸ go (f := true) (l' := b :: a :: t) (by rw [e, hc]; rfl) (fun v hv => hl v (by rw [hc]; simp only [List.mem_cons] at hv ⊢; rcases hv with q | q | q <;> simp [q])) hi (by rw [hc]; exact .sw rfl)))
    · have eb : vexec w A s l i = vbin f s l i := vexec_bin hf s l i
      rcases hc : l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e, eb]; rfl) hl hi .id))
      · subst hc; exact .inr (.inl (go (f := false) (by rw [e, eb]; rfl) hl hi .id))
      · cases hv : f b a with
        | none =>
          have ex : vexec w A s l i = .stuck := by rw [eb, hc]; simp only [vbin, hv]
          simp only [veval, e, ex] at h; cases h
        | some v =>
          have o := op a b v (hl a (by rw [hc]; simp)) (hl b (by rw [hc]; simp)) hv
          exact .inr (.inl (hc ▸ go (f := true) (l' := ins s v t) (by rw [e, eb, hc]; simp only [vbin, hv]) (mi o.1 fun x hx => hl x (by rw [hc]; simp [hx])) hi (by rw [hu, hc]; exact .op rfl o.2)))
  refine ⟨fun σ T h => ?_, fun σ T h => ?_, fun n σ T h => ?_, fun n σ T h => ?_⟩
  · obtain ⟨_, _, _, _, _, _, h⟩ := h; cases h
  · obtain ⟨_, _, _, _, _, _, h⟩ := h; cases h
  · obtain ⟨k, l, i, a, b, rfl, h⟩ := h
    rcases step 0 us (fun v l => rfl) n k l i T a b h with h | h | h | ⟨_, k', l', _, rfl, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨k', [], i, by simp, b, rfl, h⟩))
  · obtain ⟨k, l, i, a, b, rfl, h⟩ := h
    rcases step 21 uq (fun v l => by unfold ins; rw [if_pos rfl]; simp [nab, uq]) n k l i T a b h with h | h | h | ⟨h, _⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact absurd rfl h


theorem still_no {src : List Char} {f : Int → Int → Option Int} (hf : binFun w A = some f) (hok : ∀ k, Ost A (fetch (rows src) k)) {I : Int → Prop} {C : Char → Prop}
    (hC : ∀ c ∈ inputText [6, 44, 82, 0], C c) (rd : ∀ c, C c → I c.toNat) (m1 : I (-1)) (op : ∀ a b v, I a → I b → f b a = some v → I v ∧ Ju v.natAbs) :
    ¬ Solves w src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [6, 44, 82, 0] (by unfold Valid; decide)
  have hv0 : View (mem0 [6, 44, 82, 0]) 0 [] (inputText [6, 44, 82, 0]) := ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  have hokw : ∀ k, Okw arith (fetch (rows src) k) := fun k => by
    rcases hok k with q | q | q | q | q | q | q | q | q | q
    any_goals (rw [q]; simp [Okw, Okn, Okay]; done)
    rw [q]
    have : A ∈ arith := by cases A <;> simp [binFun, arith] at hf ⊢
    exact .inl (.inl (by unfold Okay; simp [this]))
  rw [eval_vieww hokw n _ _ _ _ _ hv0] at e
  have hT : (∃ T', T = '0' :: T') ∧ Bfr 54 52 T = true ∧ Bfr 52 50 T = true ∧ Bfr 52 56 T = true := by
    obtain ⟨v, hv⟩ := acc a
    have hs : text (sort [6, 44, 82, 0]) = "0\n6\n44\n82".toList ++ ['\n'] := by decide
    rw [hs] at hv
    cases v
    · have := List.append_cancel_right (show T ++ ['\n'] = _ from hv)
      subst this; exact ⟨⟨_, rfl⟩, by decide, by decide, by decide⟩
    · have : T = "0\n6\n44\n82".toList ++ ['\n'] := (List.append_nil T).symm.trans hv
      subst this; exact ⟨⟨_, rfl⟩, by decide, by decide, by decide⟩
  have hin : (inputText [6, 44, 82, 0]).map Char.toNat = [52, 10, 54, 10, 52, 52, 10, 56, 50, 10] ++ 48 :: [10] := by decide
  refine s1_no (runs3_of hf hok rd m1 op) n ⟨nab [], (inputText [6, 44, 82, 0]).map Char.toNat⟩ T
    ⟨fun p v q e => ?_, ?_, fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩, .inl ⟨hT.1, (fun h => by cases h), _, _, hin, by decide, by decide⟩, hT.2.1, hT.2.2.1, hT.2.2.2⟩ ⟨_, [], _, by simp, hC, rfl, e⟩
  · cases p <;> cases e
  · rw [hin]; decide

/-- **산술이 `자` 뿐이면 `파` 를 함께 써도 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 이다. 글자가 몇 개든, 배치가 어떻든 그렇다. -/
theorem no_cmp_swap {src : List Char} (hok : ∀ k, Ost .cmp (fetch (rows src) k)) : ¬ Solves w src :=
  still_no (A := .cmp) rfl hok (I := fun _ => True) (C := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) trivial
    fun a b v _ _ h => ⟨trivial, by cases h; split <;> exact .inl (by decide)⟩

end Aheui
#print axioms Aheui.no_cmp_swap
