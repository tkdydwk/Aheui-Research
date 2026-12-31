import Rack
/-! # 기본 스택에서 한 스택으로 한 번만 옮길 수 있을 때
  산술이 `나` 나 `자` 이고, 고르는 곳은 스택 i 하나, 옮기는 `ㅆ` 도 i 로 가는 것뿐이다. i 를 고르기 전에는 i 에 쌓기만 하고 볼 수 없으며, 고른 뒤에는 기본 스택으로 돌아갈 수 없다.
  입력 `7⏎1⏎3⏎4⏎2⏎5⏎6⏎0⏎` 을 쓴다. `0` 을 읽기 전에는 아무것도 찍을 수 없다.
  * 1 은 2 보다 먼저 읽으므로 기본 스택에서 1 을 찍으면 2 는 거기에 없다. 그러니 2 는 i 에서 찍는다.
  * 기본 스택에서 3, 4 는 2 의 아래에 있고, 5, 6 은 나중에 읽는다. 그래서 3 이나 4 를 5 나 6 보다 위에 쌓으려면 2 를 이미 버렸어야 한다. 곧 i 에서 2 의 아래에는 "3·4 가 5·6 의 위에 있는" 일이 없다.
  * 2 를 찍고 나면 5, 6 이 모두 3, 4 의 위에 있다. 통로(ㅎ)는 값 하나를 더 기억하지만, 3 과 4 가운데 기억하지 않은 것을 찍을 때 5 와 6 가운데 하나는 없어진다. -/
namespace Aheui
open Wall

/-- 고르기 전인가, 기본 스택, 스택 i, 통로의 마지막 값, 남은 입력. 고른 뒤에는 기본 스택을 비워 둔다. -/
structure Tb where
  a : List Nat
  b : List Nat
  la : Nat
  i : List Nat

/-- 산술의 결과: 둘째 값 그대로이거나 숫자가 아니다. -/
abbrev Jk (z b : Nat) : Prop := z = b ∨ z < 48

/-- 고르기 전의 걸음. R 은 i 가 통로라는 뜻이다. -/
inductive T0 (R : Prop) [Decidable R] (σ : Tb) : Option Nat → Tb → Prop where
  | id : T0 R σ none σ
  | pop {x l} : σ.a = x :: l → T0 R σ none { σ with a := l }
  | pr {x l} : σ.a = x :: l → T0 R σ (some x) { σ with a := l }
  | rd {c r} : σ.i = c :: r → T0 R σ none { σ with a := c :: σ.a, i := r }
  | eof : σ.i = [] → T0 R σ none { σ with a := 1 :: σ.a }
  | dup {x l} : σ.a = x :: l → T0 R σ none { σ with a := x :: x :: l }
  | op {p q l z} : σ.a = p :: q :: l → Jk z q → T0 R σ none { σ with a := z :: l }
  | mv {x l} : σ.a = x :: l → T0 R σ none { σ with a := l, b := x :: σ.b, la := if R then x else σ.la }
/-- 고른 뒤의 걸음 -/
inductive T1 (R : Prop) [Decidable R] (σ : Tb) : Option Nat → Tb → Prop where
  | id : T1 R σ none σ
  | pop {x l} : σ.b = x :: l → T1 R σ none { σ with b := l }
  | pr {x l} : σ.b = x :: l → T1 R σ (some x) { σ with b := l }
  | rd {c r} : σ.i = c :: r → T1 R σ none { σ with b := c :: σ.b, la := if R then c else σ.la, i := r }
  | eof : σ.i = [] → T1 R σ none { σ with b := 1 :: σ.b, la := if R then 1 else σ.la }
  | dup {x l} : σ.b = x :: l → T1 R σ none { σ with b := (if R then σ.la else x) :: x :: l }
  | op {p q l z} : σ.b = p :: q :: l → Jk z q → T1 R σ none { σ with b := z :: l }
  | mv {x l} : σ.b = x :: l → T1 R σ none { σ with la := if R then x else σ.la }

variable {R : Prop} [Decidable R]

def Hd (a : Nat) (T : List Char) (c : Char) (T' : List Char) : Prop := T = c :: T' ∧ ∀ p, c.toNat = p → 2 ≤ p → p ≤ 57 → a = p

/-- G0, G1: 고르기 전과 뒤의 상태에서 n 걸음 안에 멈추고 T 를 찍는 실행이 있다. -/
structure Runs2 (R : Prop) [Decidable R] (G0 G1 : Nat → Tb → List Char → Prop) : Prop where
  z0 : ∀ σ T, ¬ G0 0 σ T
  z1 : ∀ σ T, ¬ G1 0 σ T
  s0 : ∀ n σ T, G0 (n+1) σ T → T = [] ∨ (∃ σ', T0 R σ none σ' ∧ G0 n σ' T) ∨ (∃ x σ' c T', Hd x T c T' ∧ T0 R σ (some x) σ' ∧ G0 n σ' T') ∨ G1 n { σ with a := [] } T
  s1 : ∀ n σ T, G1 (n+1) σ T → T = [] ∨ (∃ σ', T1 R σ none σ' ∧ G1 n σ' T) ∨ ∃ x σ' c T', Hd x T c T' ∧ T1 R σ (some x) σ' ∧ G1 n σ' T'

variable {G0 G1 : Nat → Tb → List Char → Prop}

theorem T1.keep {σ o σ' p} (h : T1 R σ o σ') (hp : 49 ≤ p) (h1 : p ∉ σ.b) (h2 : σ.la ≠ p) (h3 : p ∉ σ.i) : p ∉ σ'.b ∧ σ'.la ≠ p ∧ p ∉ σ'.i := by
  cases h with
  | id => exact ⟨h1, h2, h3⟩
  | pop e | pr e => rw [e] at h1; exact ⟨fun h => h1 (by simp [h]), h2, h3⟩
  | rd e =>
    rw [e] at h3
    refine ⟨fun h => ?_, ?_, fun h => h3 (by simp [h])⟩
    · rcases List.mem_cons.1 h with q | q
      · exact h3 (by simp [q])
      · exact h1 q
    · show (if R then _ else _) ≠ _
      split
      · exact fun q => h3 (by simp [q])
      · exact h2
  | eof e =>
    refine ⟨fun h => ?_, ?_, h3⟩
    · rcases List.mem_cons.1 h with q | q
      · omega
      · exact h1 q
    · show (if R then _ else _) ≠ _
      split
      · omega
      · exact h2
  | dup e =>
    refine ⟨fun h => ?_, h2, h3⟩
    rcases List.mem_cons.1 h with q | q
    · split at q
      · exact h2 q.symm
      · exact h1 (by rw [e]; simp [q])
    · exact h1 (by rw [e]; exact q)
  | op e hz =>
    refine ⟨fun h => ?_, h2, h3⟩
    rcases List.mem_cons.1 h with q | q
    · rcases hz with hz | hz
      · exact h1 (by rw [e]; simp [q, hz])
      · omega
    · exact h1 (by rw [e]; simp [q])
  | mv e =>
    refine ⟨h1, ?_, h3⟩
    show (if R then _ else _) ≠ _
    split
    · exact fun q => h1 (by rw [e]; simp [q])
    · exact h2

/-- 고른 뒤: 없어진 글자는 다시 나오지 않는다. -/
theorem gone_1 (H : Runs2 R G0 G1) {p : Nat} (hp : 49 ≤ p ∧ p ≤ 57) :
    ∀ n σ T, p ∉ σ.b → σ.la ≠ p → p ∉ σ.i → G1 n σ T → ∀ c ∈ T, c.toNat ≠ p := by
  intro n; induction n with
  | zero => intro σ T _ _ _ h; exact absurd h (H.z1 _ _)
  | succ n ih =>
    intro σ T h1 h2 h3 h
    rcases H.s1 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩
    · simp
    · obtain ⟨a, b, c⟩ := hm.keep hp.1 h1 h2 h3; exact ih _ _ a b c e
    · obtain ⟨a1, b1, c1⟩ := hm.keep hp.1 h1 h2 h3
      intro d hd
      rcases List.mem_cons.1 hd with q | q
      · subst q; intro e'
        have := hc p e' (by omega) (by omega)
        subst this
        cases hm with
        | pr e1 => exact h1 (by rw [e1]; simp)
      · exact ih _ _ a1 b1 c1 e d q

abbrev isX (v : Nat) : Prop := v = 51 ∨ v = 52
abbrev isZ (v : Nat) : Prop := v = 53 ∨ v = 54

theorem bfr_in {x y : Int} {T} (h : Bfr x y T = true) : ∃ d ∈ T, (d.toNat : Int) = y := (bfr_mem h).2
theorem bfr_tl {x y : Int} {c T} (h : Bfr x y (c :: T) = true) (h1 : (c.toNat : Int) ≠ x) : Bfr x y T = true ∧ (c.toNat : Int) ≠ y := by
  unfold Bfr at h; split at h
  · cases h
  · exact ⟨by first | exact h | (rw [if_neg h1] at h; exact h), ‹_›⟩
theorem bfr_hd {x y : Int} {c T} (h : Bfr x y (c :: T) = true) (h1 : (c.toNat : Int) = x) : ∃ d ∈ T, (d.toNat : Int) = y := by
  unfold Bfr at h; split at h
  · cases h
  · obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 h
    exact ⟨d, hd, of_decide_eq_true hd'⟩

/-- 2 를 찍은 뒤: x 가 5, 6 의 위에 없으면 끝낼 수 없다. -/
theorem last_no (H : Runs2 R G0 G1) {x : Nat} (hx : isX x) :
    ∀ n σ T, σ.b.Pairwise (fun a b => ¬ (a = x ∧ isZ b)) → σ.la ≠ x → (∀ c ∈ σ.i, ¬ (49 ≤ c ∧ c ≤ 54)) → Bfr x 53 T = true → Bfr x 54 T = true → G1 n σ T → False := by
  intro n; induction n with
  | zero => intro σ T _ _ _ _ _ h; exact H.z1 _ _ h
  | succ n ih =>
    intro σ T h1 h2 h3 t1 t2 h
    have ih : ∀ {σ T}, G1 n σ T → σ.b.Pairwise (fun a b => ¬ (a = x ∧ isZ b)) → σ.la ≠ x → (∀ c ∈ σ.i, ¬ (49 ≤ c ∧ c ≤ 54)) → Bfr x 53 T = true → Bfr x 54 T = true → False := fun h a b c d e => ih _ _ a b c d e h
    -- 둘 가운데 하나가 없으면 끝이다
    have dead : ∀ {n σ T}, 53 ∉ σ.b → 54 ∉ σ.b → (∀ c ∈ σ.i, ¬ (49 ≤ c ∧ c ≤ 54)) → (∃ d ∈ T, (d.toNat : Int) = 53) → (∃ d ∈ T, (d.toNat : Int) = 54) → G1 n σ T → False := by
      intro n σ T a1 a2 a3 ⟨d, d1, d2⟩ ⟨e, e1, e2⟩ h
      by_cases hl : σ.la = 53
      · exact gone_1 H (p := 54) (by omega) n σ T a2 (by omega) (fun q => a3 _ q (by omega)) h e e1 (by omega)
      · exact gone_1 H (p := 53) (by omega) n σ T a1 hl (fun q => a3 _ q (by omega)) h d d1 (by omega)
    have cons : ∀ {v l}, l.Pairwise (fun a b => ¬ (a = x ∧ isZ b)) → v ≠ x → (v :: l).Pairwise (fun a b => ¬ (a = x ∧ isZ b)) :=
      fun h1 h2 => List.pairwise_cons.2 ⟨fun a _ e => h2 e.1, h1⟩
    rcases H.s1 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩
    · cases t1
    · cases hm with
      | id => exact ih e h1 h2 h3 t1 t2
      | pop e1 => rw [e1] at h1; exact ih e (List.pairwise_cons.1 h1).2 h2 h3 t1 t2
      | rd e1 =>
        have hc := h3 _ (by rw [e1]; exact List.mem_cons_self ..)
        refine ih e (cons h1 (by omega)) ?_ (fun d hd => h3 d (by rw [e1]; simp [hd])) t1 t2
        show (if R then _ else _) ≠ _
        split
        · omega
        · exact h2
      | eof e1 =>
        refine ih e (cons h1 (by omega)) ?_ h3 t1 t2
        show (if R then _ else _) ≠ _
        split
        · omega
        · exact h2
      | @dup y l e1 =>
        rw [e1] at h1
        refine ih e (List.pairwise_cons.2 ⟨fun b hb q => ?_, h1⟩) h2 h3 t1 t2
        split at q
        · exact h2 q.1
        · rcases List.mem_cons.1 hb with r | r
          · have := q.1; have := q.2; omega
          · exact (List.pairwise_cons.1 h1).1 b r q
      | op e1 hz =>
        rw [e1] at h1
        have p2 := (List.pairwise_cons.1 h1).2
        rcases hz with hz | hz
        · exact ih e (by simp only [hz]; exact p2) h2 h3 t1 t2
        · exact ih e (cons (List.pairwise_cons.1 p2).2 (by omega)) h2 h3 t1 t2
      | @mv y l e1 =>
        by_cases hy : y = x
        · rw [e1] at h1
          have p := (List.pairwise_cons.1 h1).1
          refine dead (σ := { σ with la := if R then y else σ.la }) (fun q => ?_) (fun q => ?_) h3 (bfr_in t1) (bfr_in t2) e
          · have q : 53 ∈ σ.b := q
            rw [e1] at q; rcases List.mem_cons.1 q with r | r
            · omega
            · exact p _ r ⟨hy, .inl rfl⟩
          · have q : 54 ∈ σ.b := q
            rw [e1] at q; rcases List.mem_cons.1 q with r | r
            · omega
            · exact p _ r ⟨hy, .inr rfl⟩
        · refine ih e h1 ?_ h3 t1 t2
          show (if R then _ else _) ≠ _
          split
          · exact hy
          · exact h2
    · cases hm with
      | @pr _ l e1 =>
        rw [e1] at h1
        have p := List.pairwise_cons.1 h1
        by_cases hx' : (c.toNat : Int) = x
        · have ha : a = x := hc x (by omega) (by omega) (by omega)
          exact dead (σ := { σ with b := l }) (fun q => p.1 _ q ⟨ha, .inl rfl⟩) (fun q => p.1 _ q ⟨ha, .inr rfl⟩) h3 (bfr_hd t1 hx') (bfr_hd t2 hx') e
        · exact ih e p.2 h2 h3 (bfr_tl t1 hx').1 (bfr_tl t2 hx').1

/-- 3·4 가 5·6 의 위에 없다. -/
def PF (l : List Nat) : Prop := l.Pairwise fun a b => ¬ (isX a ∧ isZ b)
/-- 2 의 아래에서는 3·4 가 5·6 의 위에 없다. -/
def NT : List Nat → Prop
  | [] => True
  | c :: l => (c = 50 → PF l) ∧ NT l
theorem PF.cons {c l} (h : PF l) (hc : ¬ isX c) : PF (c :: l) := List.pairwise_cons.2 ⟨fun _ _ q => hc q.1, h⟩
theorem PF.nz {l} (h : ∀ v ∈ l, ¬ isZ v) : PF l := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact List.pairwise_cons.2 ⟨fun b hb q => h b (by simp [hb]) q.2, ih fun v hv => h v (by simp [hv])⟩

/-- 읽는 차례에서 지켜지는 것 -/
def Ri (a b : Nat) : Prop := ¬ (isZ a ∧ b = 50) ∧ ¬ (a = 50 ∧ (isX b ∨ b = 49)) ∧ ¬ (a = 48 ∧ 49 ≤ b ∧ b ≤ 54)
/-- 찍을 것에 대한 조건 (2 를 찍기 전) -/
structure Ct (T : List Char) : Prop where
  x1 : Bfr 50 51 T = true
  x2 : Bfr 50 52 T = true
  z1 : Bfr 50 53 T = true
  z2 : Bfr 50 54 T = true
  a1 : Bfr 51 53 T = true
  a2 : Bfr 51 54 T = true
  b1 : Bfr 52 53 T = true
  b2 : Bfr 52 54 T = true
theorem Ct.tl {c T} (h : Ct (c :: T)) (hc : c.toNat ≠ 50) : Ct T ∧ ¬ (51 ≤ c.toNat ∧ c.toNat ≤ 54) := by
  have h1 := bfr_tl h.x1 (by omega); have h2 := bfr_tl h.x2 (by omega); have h3 := bfr_tl h.z1 (by omega); have h4 := bfr_tl h.z2 (by omega)
  have q : ¬ (51 ≤ c.toNat ∧ c.toNat ≤ 54) := by omega
  exact ⟨⟨h1.1, h2.1, h3.1, h4.1, (bfr_tl h.a1 (by omega)).1, (bfr_tl h.a2 (by omega)).1, (bfr_tl h.b1 (by omega)).1, (bfr_tl h.b2 (by omega)).1⟩, q⟩

/-- 고른 뒤, 2 를 찍기 전 -/
structure P1 (R : Prop) (σ : Tb) (T : List Char) : Prop where
  nt : NT σ.b
  la : σ.la = 50 → PF σ.b
  r : ¬ R → σ.la = 0
  un : 50 ∈ σ.i → (∀ v ∈ σ.b, ¬ isZ v) ∧ ¬ isZ σ.la
  io : σ.i.Pairwise Ri
  w : (∀ c ∈ σ.i, ¬ (49 ≤ c ∧ c ≤ 54)) ∨ (∃ T', T = '0' :: T') ∧ 48 ∉ σ.b ∧ σ.la ≠ 48
  ct : Ct T

theorem p1_no (H : Runs2 R G0 G1) : ∀ n σ T, P1 R σ T → G1 n σ T → False := by
  intro n; induction n with
  | zero => intro σ T _ h; exact H.z1 _ _ h
  | succ n ih =>
    intro σ T P h
    obtain ⟨nt, la, r0, un, io, wt, ct⟩ := P
    rcases H.s1 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩
    · exact absurd ct.x1 (by simp [Bfr])
    · refine ih σ' T ?_ e
      cases hm with
      | id => exact ⟨nt, la, r0, un, io, wt, ct⟩
      | pop e1 =>
        rw [e1] at nt la un wt
        exact ⟨nt.2, fun h => (List.pairwise_cons.1 (la h)).2, r0, fun h => ⟨fun v hv => (un h).1 v (by simp [hv]), (un h).2⟩, io, wt.imp id fun h => ⟨h.1, fun q => h.2.1 (by simp [q]), h.2.2⟩, ct⟩
      | @rd c r e1 =>
        rw [e1] at un io wt
        have io' := List.pairwise_cons.1 io
        have pf : c = 50 → PF σ.b := fun h => .nz (un (by simp [h])).1
        have cz : 50 ∈ r → ¬ isZ c := fun h hz => (io'.1 50 h).1 ⟨hz, rfl⟩
        refine ⟨⟨pf, nt⟩, fun h => ?_, fun h => ?_, fun h => ⟨fun v hv => ?_, ?_⟩, io'.2, ?_, ct⟩
        · have h : (if R then c else σ.la) = 50 := h
          split at h
          · exact (pf h).cons (by omega)
          · have := r0 ‹_›; omega
        · show (if R then _ else _) = _; rw [if_neg h]; exact r0 h
        · rcases List.mem_cons.1 hv with q | q
          · subst q; exact cz h
          · exact (un (by simp [h])).1 v q
        · show ¬ isZ (if R then _ else _)
          split
          · exact cz h
          · exact (un (by simp [h])).2
        · by_cases hs : ∀ d ∈ r, ¬ (49 ≤ d ∧ d ≤ 54)
          · exact .inl hs
          · rcases wt with wt | ⟨t, w1, w2⟩
            · exact absurd (fun d hd => wt d (by simp [hd])) hs
            · have c48 : c ≠ 48 := fun h => hs fun d hd q => (io'.1 d hd).2.2 ⟨h, q⟩
              refine .inr ⟨t, fun q => ?_, ?_⟩
              · rcases List.mem_cons.1 q with q | q
                · exact c48 q.symm
                · exact w1 q
              · show (if R then _ else _) ≠ _
                split
                · exact c48
                · exact w2
      | eof e1 =>
        have ni : ∀ c, c ∉ σ.i := fun c => by rw [e1]; simp
        refine ⟨⟨fun h => by omega, nt⟩, fun h => ?_, fun h => ?_, fun h => absurd h (ni _), io, .inl fun c hc => absurd hc (ni c), ct⟩
        · have h : (if R then 1 else σ.la) = 50 := h
          split at h
          · omega
          · have := r0 ‹_›; omega
        · show (if R then _ else _) = _; rw [if_neg h]; exact r0 h
      | @dup x l e1 =>
        rw [e1] at nt la un wt
        refine ⟨⟨fun h => ?_, nt⟩, fun h => ?_, r0, fun h => ⟨fun v hv => ?_, (un h).2⟩, io, wt.imp id fun h => ⟨h.1, fun q => ?_, h.2.2⟩, ct⟩
        · split at h
          · exact la h
          · exact PF.cons (c := x) (nt.1 h) (by rintro (q | q) <;> omega)
        · by_cases hR : R
          · have h : σ.la = 50 := h
            rw [if_pos hR]; exact PF.cons (c := σ.la) (la h) (by rintro (q | q) <;> omega)
          · have h : σ.la = 50 := h
            have := r0 hR; omega
        · rcases List.mem_cons.1 hv with q | q
          · split at q
            · rw [q]; exact (un h).2
            · rw [q]; exact (un h).1 x (by simp)
          · exact (un h).1 v q
        · rcases List.mem_cons.1 q with q | q
          · split at q
            · exact h.2.2 q.symm
            · exact h.2.1 (by simp [q])
          · exact h.2.1 q
      | @op p q l z e1 hz =>
        rw [e1] at nt la un wt
        refine ⟨?_, fun h => ?_, r0, fun h => ⟨fun v hv => ?_, (un h).2⟩, io, wt.imp id fun h => ⟨h.1, fun hq => ?_, h.2.2⟩, ct⟩
        · rcases hz with hz | hz
          · simp only [hz]; exact nt.2
          · exact ⟨fun h => by omega, nt.2.2⟩
        · have p2 := (List.pairwise_cons.1 (la h)).2
          rcases hz with hz | hz
          · simp only [hz]; exact p2
          · exact PF.cons (List.pairwise_cons.1 p2).2 (by omega)
        · rcases List.mem_cons.1 hv with q | q
          · rcases hz with hz | hz
            · exact (un h).1 v (by simp [q, hz])
            · omega
          · exact (un h).1 v (by simp [q])
        · rcases List.mem_cons.1 hq with q | q
          · rcases hz with hz | hz
            · exact h.2.1 (by simp [q, hz])
            · omega
          · exact h.2.1 (by simp [q])
      | @mv x l e1 =>
        have hx : x ∈ σ.b := by rw [e1]; simp
        refine ⟨nt, fun h => ?_, fun h => ?_, fun h => ⟨(un h).1, ?_⟩, io, wt.imp id fun h => ⟨h.1, h.2.1, ?_⟩, ct⟩
        · have h : (if R then x else σ.la) = 50 := h
          split at h
          · show PF σ.b
            rw [e1] at nt ⊢; exact (nt.1 h).cons (by omega)
          · have := r0 ‹_›; omega
        · show (if R then _ else _) = _; rw [if_neg h]; exact r0 h
        · show ¬ isZ (if R then _ else _)
          split
          · exact (un h).1 x hx
          · exact (un h).2
        · show (if R then _ else _) ≠ _
          split
          · exact fun q => h.2.1 (q ▸ hx)
          · exact h.2.2
    · cases hm with
      | @pr _ l e1 =>
        rw [e1] at nt la un wt
        have wt : ∀ c ∈ σ.i, ¬ (49 ≤ c ∧ c ≤ 54) := by
          rcases wt with wt | ⟨⟨t, w0⟩, w1, w2⟩
          · exact wt
          · cases w0; exact absurd (hc 48 (by decide) (by omega) (by omega)) fun q => w1 (by simp [q])
        by_cases h50 : c.toNat = 50
        · have ha := hc 50 h50 (by omega) (by omega)
          have pf := nt.1 ha
          have t1 := (bfr_tl ct.a1 (by omega)).1; have t2 := (bfr_tl ct.a2 (by omega)).1
          have t3 := (bfr_tl ct.b1 (by omega)).1; have t4 := (bfr_tl ct.b2 (by omega)).1
          by_cases h51 : σ.la = 51
          · exact last_no H (x := 52) (.inr rfl) n { σ with b := l } T' (pf.imp fun {a b} h (q : a = 52 ∧ isZ b) => h ⟨.inr q.1, q.2⟩) (by show σ.la ≠ 52; omega) wt t3 t4 e
          · exact last_no H (x := 51) (.inl rfl) n { σ with b := l } T' (pf.imp fun {a b} h (q : a = 51 ∧ isZ b) => h ⟨.inl q.1, q.2⟩) h51 wt t1 t2 e
        · exact ih { σ with b := l } _ ⟨nt.2, fun h => (List.pairwise_cons.1 (la h)).2, r0, fun h => absurd (wt 50 h) (by omega), io, .inl wt, (ct.tl h50).1⟩ e

/-- 고르기 전 -/
structure P0 (R : Prop) (σ : Tb) (T : List Char) : Prop where
  nt : NT σ.b
  la : σ.la = 50 → PF σ.b
  r : ¬ R → σ.la = 0
  p : 50 ∈ σ.a → PF σ.b
  o : σ.a.Pairwise fun a b => ¬ ((isX a ∨ a = 49) ∧ b = 50)
  un : 50 ∈ σ.i → (∀ v ∈ σ.a, ¬ isZ v) ∧ (∀ v ∈ σ.b, ¬ isZ v) ∧ ¬ isZ σ.la
  ux : ∀ c ∈ σ.i, isX c ∨ c = 49 → 50 ∉ σ.a
  io : σ.i.Pairwise Ri
  w : (∀ c ∈ σ.i, ¬ (49 ≤ c ∧ c ≤ 54)) ∨ (∃ T', T = '0' :: T') ∧ 48 ∉ σ.a ∧ 48 ∉ σ.b ∧ σ.la ≠ 48
  t : Bfr 49 50 T = true ∨ 50 ∉ σ.a ∧ 50 ∉ σ.i
  ct : Ct T

theorem p0_no (H : Runs2 R G0 G1) : ∀ n σ T, P0 R σ T → G0 n σ T → False := by
  intro n; induction n with
  | zero => intro σ T _ h; exact H.z0 _ _ h
  | succ n ih =>
    intro σ T P h
    obtain ⟨nt, la, r0, p, o, un, ux, io, wt, t, ct⟩ := P
    rcases H.s0 n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', ⟨rfl, hc⟩, hm, e⟩ | e
    · exact absurd ct.x1 (by simp [Bfr])
    · refine ih σ' T ?_ e
      cases hm with
      | id => exact ⟨nt, la, r0, p, o, un, ux, io, wt, t, ct⟩
      | pop e1 =>
        rw [e1] at p o un ux wt t
        exact ⟨nt, la, r0, fun h => p (by simp [h]), (List.pairwise_cons.1 o).2, fun h => ⟨fun v hv => (un h).1 v (by simp [hv]), (un h).2⟩, fun c hc h q => ux c hc h (by simp [q]), io,
          wt.imp id fun h => ⟨h.1, fun q => h.2.1 (by simp [q]), h.2.2⟩, t.imp id fun h => ⟨fun q => h.1 (by simp [q]), h.2⟩, ct⟩
      | @rd c r e1 =>
        rw [e1] at un ux io wt t
        have io' := List.pairwise_cons.1 io
        refine ⟨nt, la, r0, fun h => ?_, List.pairwise_cons.2 ⟨fun b hb q => ux c (by simp) q.1 (q.2 ▸ hb), o⟩, fun h => ⟨fun v hv => ?_, (un (by simp [h])).2⟩, fun d hd h q => ?_, io'.2, ?_, t.imp id fun h => ⟨fun q => ?_, fun q => h.2 (by simp [q])⟩, ct⟩
        · rcases List.mem_cons.1 h with q | q
          · exact .nz (un (by simp [q])).2.1
          · exact p q
        · rcases List.mem_cons.1 hv with q | q
          · subst q; exact fun hz => (io'.1 50 h).1 ⟨hz, rfl⟩
          · exact (un (by simp [h])).1 v q
        · rcases List.mem_cons.1 q with q | q
          · exact (io'.1 d hd).2.1 ⟨q.symm, h⟩
          · exact ux d (by simp [hd]) h q
        · by_cases hs : ∀ d ∈ r, ¬ (49 ≤ d ∧ d ≤ 54)
          · exact .inl hs
          · rcases wt with wt | ⟨t, w1, w2⟩
            · exact absurd (fun d hd => wt d (by simp [hd])) hs
            · have c48 : c ≠ 48 := fun h => hs fun d hd q => (io'.1 d hd).2.2 ⟨h, q⟩
              refine .inr ⟨t, fun q => ?_, w2⟩
              rcases List.mem_cons.1 q with q | q
              · exact c48 q.symm
              · exact w1 q
        · rcases List.mem_cons.1 q with q | q
          · exact h.2 (by simp [q])
          · exact h.1 q
      | eof e1 =>
        have ni : ∀ c, c ∉ σ.i := fun c => by rw [e1]; simp
        have n1 : ∀ {v}, v ∈ 1 :: σ.a → v = 1 ∨ v ∈ σ.a := List.mem_cons.1
        exact ⟨nt, la, r0, fun h => p ((n1 h).resolve_left (by omega)), List.pairwise_cons.2 ⟨fun b hb q => by omega, o⟩, fun h => absurd h (ni _), fun c hc => absurd hc (ni c), io,
          .inl fun c hc => absurd hc (ni c), t.imp id fun h => ⟨fun q => h.1 ((n1 q).resolve_left (by omega)), h.2⟩, ct⟩
      | @dup x l e1 =>
        have n1 : ∀ {v}, v ∈ x :: x :: l → v ∈ σ.a := fun h => by rw [e1]; rcases List.mem_cons.1 h with h | h; simp [h]; exact h
        refine ⟨nt, la, r0, fun h => p (n1 h), ?_, fun h => ⟨fun v hv => (un h).1 v (n1 hv), (un h).2⟩, fun c hc h q => ux c hc h (n1 q), io,
          wt.imp id fun h => ⟨h.1, fun q => h.2.1 (n1 q), h.2.2⟩, t.imp id fun h => ⟨fun q => h.1 (n1 q), h.2⟩, ct⟩
        rw [e1] at o
        refine List.pairwise_cons.2 ⟨fun b hb q => ?_, o⟩
        rcases List.mem_cons.1 hb with r | r
        · omega
        · exact (List.pairwise_cons.1 o).1 b r q
      | @op x y l z e1 hz =>
        have n1 : ∀ {v}, v ∈ z :: l → 48 ≤ v → v ∈ σ.a := fun h h' => by
          rw [e1]; rcases List.mem_cons.1 h with h | h
          · rcases hz with hz | hz
            · simp [h, hz]
            · omega
          · simp [h]
        refine ⟨nt, la, r0, fun h => p (n1 h (by omega)), ?_, fun h => ⟨fun v hv q => (un h).1 v (n1 hv (by omega)) q, (un h).2⟩, fun c hc h q => ux c hc h (n1 q (by omega)), io,
          wt.imp id fun h => ⟨h.1, fun q => h.2.1 (n1 q (by omega)), h.2.2⟩, t.imp id fun h => ⟨fun q => h.1 (n1 q (by omega)), h.2⟩, ct⟩
        rw [e1] at o
        have o2 := (List.pairwise_cons.1 o).2
        rcases hz with hz | hz
        · simp only [hz]; exact o2
        · exact List.pairwise_cons.2 ⟨fun b _ q => by omega, (List.pairwise_cons.1 o2).2⟩
      | @mv x l e1 =>
        rw [e1] at p o un ux wt t
        have o1 := List.pairwise_cons.1 o
        refine ⟨⟨fun h => p (by simp [h]), nt⟩, fun h => ?_, fun h => ?_, fun h => ?_, o1.2, fun h => ⟨fun v hv => (un h).1 v (by simp [hv]), fun v hv => ?_, ?_⟩, fun c hc h q => ux c hc h (by simp [q]), io,
          wt.imp id fun h => ⟨h.1, fun q => h.2.1 (by simp [q]), fun q => ?_, ?_⟩, t.imp id fun h => ⟨fun q => h.1 (by simp [q]), h.2⟩, ct⟩
        · have h : (if R then x else σ.la) = 50 := h
          split at h
          · exact PF.cons (p (by simp [h])) (by omega)
          · have := r0 ‹_›; omega
        · show (if R then _ else _) = _; rw [if_neg h]; exact r0 h
        · by_cases hx : isX x
          · exact absurd ⟨.inl hx, rfl⟩ (o1.1 50 h)
          · exact PF.cons (p (by simp [h])) hx
        · rcases List.mem_cons.1 hv with q | q
          · rw [q]; exact (un h).1 x (by simp)
          · exact (un h).2.1 v q
        · show ¬ isZ (if R then _ else _)
          split
          · exact (un h).1 x (by simp)
          · exact (un h).2.2
        · rcases List.mem_cons.1 q with q | q
          · exact h.2.1 (by simp [q])
          · exact h.2.2.1 q
        · show (if R then _ else _) ≠ _
          split
          · exact fun q => h.2.1 (by simp [q])
          · exact h.2.2.2
    · cases hm with
      | @pr _ l e1 =>
        rw [e1] at p o un ux wt t
        have o1 := List.pairwise_cons.1 o
        have wt : ∀ c ∈ σ.i, ¬ (49 ≤ c ∧ c ≤ 54) := by
          rcases wt with wt | ⟨⟨t, w0⟩, w1, w2⟩
          · exact wt
          · cases w0; exact absurd (hc 48 (by decide) (by omega) (by omega)) fun q => w1 (by simp [q])
        by_cases h50 : c.toNat = 50
        · have ha := hc 50 h50 (by omega) (by omega)
          rcases t with t | t
          · exact (bfr_tl t (by omega)).2 (by omega)
          · exact t.1 (by simp [ha])
        · refine ih { σ with a := l } _ ⟨nt, la, r0, fun h => p (by simp [h]), o1.2, fun h => absurd (wt 50 h) (by omega), fun c hc h => absurd (wt c hc) (by omega), io, .inl wt, ?_, (ct.tl h50).1⟩ e
          by_cases h49 : c.toNat = 49
          · have ha := hc 49 h49 (by omega) (by omega)
            exact .inr ⟨fun q => o1.1 50 q ⟨.inr ha, rfl⟩, fun q => wt 50 q (by omega)⟩
          · rcases t with t | t
            · exact .inl (bfr_tl t (by omega)).1
            · exact .inr ⟨fun q => t.1 (by simp [q]), t.2⟩
    · exact p1_no H n { σ with a := [] } T ⟨nt, la, r0, fun h => (un h).2, io, wt.imp id fun h => ⟨h.1, h.2.2⟩, ct⟩ e


/-! ### 실제 실행 -/

/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ, i 를 고르는 ㅅ, i 로 옮기는 ㅆ, 그리고 산술 A -/
def Otp (A : Op) (i : Nat) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel i ∨ o = .mov i ∨ o = A

def nab (l : List Int) : List Nat := l.map Int.natAbs
/-- 고르기 전의 상태 -/
def Mem.t0 (i : Nat) (m : Mem) : Tb := ⟨nab (m.sto 0), nab (m.sto i), if i = 27 then m.last.natAbs else 0, m.inp.map Char.toNat⟩
def Mem.t1 (i : Nat) (m : Mem) : Tb := ⟨[], nab (m.sto i), if i = 27 then m.last.natAbs else 0, m.inp.map Char.toNat⟩

variable {w : Int → Int} {g : List (List Char)} {i : Nat} {A : Op}

theorem runs2_of {f : Int → Int → Option Int} (hf : binFun w A = some f) (hi : i ≠ 0 ∧ i ≠ 21) (hok : ∀ k, Otp A i (fetch g k)) (I : Mem → Prop)
    (st : ∀ k m b o m', I m → (m.sel = 0 ∨ m.sel = i) → exec w (fetch g k) m = .ok b o m' → I m')
    (op : ∀ m a b l v, I m → m.sto m.sel = a :: b :: l → f b a = some v → v.natAbs = b.natAbs ∨ v.natAbs < 48) :
    Runs2 (i = 27) (fun n σ T => ∃ k m, I m ∧ m.sel = 0 ∧ m.t0 i = σ ∧ eval w g n k m = some T) (fun n σ T => ∃ k m, I m ∧ m.sel = i ∧ m.t1 i = σ ∧ eval w g n k m = some T) := by
  obtain ⟨hi0, hi21⟩ := hi
  refine ⟨fun σ T h => ?_, fun σ T h => ?_, fun n σ T h => ?_, fun n σ T h => ?_⟩
  · obtain ⟨k, m, _, _, _, h⟩ := h; cases h
  · obtain ⟨k, m, _, _, _, h⟩ := h; cases h
  · obtain ⟨k, m, hI, hs, rfl, h⟩ := h
    have go : ∀ {b m'}, exec w (fetch g k) m = .ok b [] m' → m'.sel = 0 → T0 (i = 27) (m.t0 i) none (m'.t0 i) →
        T = [] ∨ (∃ σ', T0 (i = 27) (m.t0 i) none σ' ∧ ∃ k m, I m ∧ m.sel = 0 ∧ m.t0 i = σ' ∧ eval w g n k m = some T) ∨
        (∃ x σ' c T', Hd x T c T' ∧ T0 (i = 27) (m.t0 i) (some x) σ' ∧ ∃ k m, I m ∧ m.sel = 0 ∧ m.t0 i = σ' ∧ eval w g n k m = some T') ∨
        ∃ k m', I m' ∧ m'.sel = i ∧ m'.t1 i = { m.t0 i with a := [] } ∧ eval w g n k m' = some T := fun {b m'} e h0 hm => by
      have hI' := st k m b [] m' hI (.inl hs) e
      simp only [eval, e] at h
      obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
      exact .inr (.inl ⟨_, hm, _, m', hI', h0, rfl, by rw [e2, ← e3]; rfl⟩)
    have ats : ∀ {l}, m.sto m.sel = l → (m.t0 i).a = nab l := fun e => by show nab (m.sto 0) = _; rw [← hs, e]
    have ps : ∀ {l}, (m.set m.sel l).t0 i = { m.t0 i with a := nab l } := fun {l} => by
      unfold Mem.t0; simp only [Mem.set, hs, if_true, if_neg hi0]
    have pu : ∀ {v : Int} {l}, ins m.sel v l = v :: l := fun {v l} => by unfold ins; rw [hs]; rfl
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact go (b := true) (by rw [e]; rfl) hs .id
    · simp only [eval, e, exec] at h; cases h; exact .inl rfl
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · have ex : exec w (fetch g k) m = .ok true [chr a] (m.set m.sel l) := by rw [e]; simp only [exec, hl]
        have hI' := st k m _ _ _ hI (.inl hs) ex
        simp only [eval, ex] at h
        obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
        refine .inr (.inr (.inl ⟨a.natAbs, _, chr a, x, ⟨e3.symm, fun p hp h2 h3 => ?_⟩, ?_, _, _, hI', hs, rfl, e2⟩))
        · have := chr_code (v := a) (c := chr a) (by omega) rfl; omega
        · rw [ps]; exact .pr (ats hl)
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · exact go (b := true) (m' := m.set m.sel l) (by rw [e]; simp only [exec, hl]) hs (by rw [ps]; exact .pop (ats hl))
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · exact go (b := decide (a ≠ 0)) (m' := m.set m.sel l) (by rw [e]; simp only [exec, hl]) hs (by rw [ps]; exact .pop (ats hl))
    · rcases hn : m.inp with _ | ⟨c, r⟩
      · refine go (b := true) (m' := m.push m.sel (-1)) (by rw [e]; simp only [exec, hn]) hs ?_
        have : (m.push m.sel (-1)).t0 i = { m.t0 i with a := 1 :: (m.t0 i).a } := by
          unfold Mem.t0 Mem.push; simp only [Mem.set, hs, if_true, if_neg hi0, if_neg (show ¬ (0 = 27) by decide), ins, if_neg (show ¬ (0 = 21) by decide)]; rfl
        rw [this]; exact .eof (by show m.inp.map _ = _; rw [hn]; rfl)
      · refine go (b := true) (m' := { m with inp := r }.push m.sel (c.toNat : Int)) (by rw [e]; simp only [exec, hn]) hs ?_
        have : ({ m with inp := r }.push m.sel (c.toNat : Int)).t0 i = { m.t0 i with a := c.toNat :: (m.t0 i).a, i := r.map Char.toNat } := by
          unfold Mem.t0 Mem.push; simp only [Mem.set, hs, if_true, if_neg hi0, if_neg (show ¬ (0 = 27) by decide), ins, if_neg (show ¬ (0 = 21) by decide)]; rfl
        rw [this]; exact .rd (by show m.inp.map _ = _; rw [hn]; rfl)
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · refine go (b := true) (m' := m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l)) (by rw [e]; simp only [exec, hl]) hs ?_
        rw [ps, if_neg (by omega)]; exact .dup (ats hl)
    · have ex : exec w (fetch g k) m = .ok true [] { m with sel := i } := by rw [e]; rfl
      have hI' := st k m _ _ _ hI (.inl hs) ex
      simp only [eval, ex] at h
      obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
      exact .inr (.inr (.inr ⟨_, _, hI', rfl, rfl, by rw [e2, ← e3]; rfl⟩))
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · refine go (b := true) (m' := (m.set m.sel l).push i a) (by rw [e]; simp only [exec, hl]) hs ?_
        have : ((m.set m.sel l).push i a).t0 i = { m.t0 i with a := nab l, b := a.natAbs :: (m.t0 i).b, la := if i = 27 then a.natAbs else (m.t0 i).la } := by
          unfold Mem.t0 Mem.push
          simp only [Mem.set, hs, if_true, if_neg hi0, if_neg (Ne.symm hi0), ins, if_neg hi21]
          by_cases h27 : i = 27
          · simp only [if_pos h27]; rfl
          · simp only [if_neg h27]; rfl
        rw [this]; exact .mv (ats hl)
    · have eb : exec w A m = bin f m := exec_bin hf m
      rcases hl : m.sto m.sel with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact go (b := false) (by rw [e, eb]; simp only [bin, hl]) hs .id
      · exact go (b := false) (by rw [e, eb]; simp only [bin, hl]) hs .id
      · cases hv : f b a with
        | none => simp only [eval, e, eb, bin, hl, hv] at h; cases h
        | some v =>
          refine go (b := true) (m' := m.set m.sel (v :: l)) (by rw [e, eb]; simp only [bin, hl, hv, pu]) hs ?_
          rw [ps]; exact .op (ats hl) (op m a b l v hI hl hv)
  · obtain ⟨k, m, hI, hs, rfl, h⟩ := h
    have go : ∀ {b m'}, exec w (fetch g k) m = .ok b [] m' → m'.sel = i → T1 (i = 27) (m.t1 i) none (m'.t1 i) →
        T = [] ∨ (∃ σ', T1 (i = 27) (m.t1 i) none σ' ∧ ∃ k m, I m ∧ m.sel = i ∧ m.t1 i = σ' ∧ eval w g n k m = some T) ∨
        (∃ x σ' c T', Hd x T c T' ∧ T1 (i = 27) (m.t1 i) (some x) σ' ∧ ∃ k m, I m ∧ m.sel = i ∧ m.t1 i = σ' ∧ eval w g n k m = some T') := fun {b m'} e h0 hm => by
      have hI' := st k m b [] m' hI (.inr hs) e
      simp only [eval, e] at h
      obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
      exact .inr (.inl ⟨_, hm, _, m', hI', h0, rfl, by rw [e2, ← e3]; rfl⟩)
    have ats : ∀ {l}, m.sto m.sel = l → (m.t1 i).b = nab l := fun e => by show nab (m.sto i) = _; rw [← hs, e]
    have ps : ∀ {l}, (m.set m.sel l).t1 i = { m.t1 i with b := nab l } := fun {l} => by
      unfold Mem.t1; simp only [Mem.set, hs, if_true]
    have pu : ∀ {v : Int} {l}, ins m.sel v l = v :: l := fun {v l} => by unfold ins; rw [hs, if_neg hi21]
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact go (b := true) (by rw [e]; rfl) hs .id
    · simp only [eval, e, exec] at h; cases h; exact .inl rfl
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · have ex : exec w (fetch g k) m = .ok true [chr a] (m.set m.sel l) := by rw [e]; simp only [exec, hl]
        have hI' := st k m _ _ _ hI (.inr hs) ex
        simp only [eval, ex] at h
        obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
        refine .inr (.inr ⟨a.natAbs, _, chr a, x, ⟨e3.symm, fun p hp h2 h3 => ?_⟩, ?_, _, _, hI', hs, rfl, e2⟩)
        · have := chr_code (v := a) (c := chr a) (by omega) rfl; omega
        · rw [ps]; exact .pr (ats hl)
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · exact go (b := true) (m' := m.set m.sel l) (by rw [e]; simp only [exec, hl]) hs (by rw [ps]; exact .pop (ats hl))
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · exact go (b := decide (a ≠ 0)) (m' := m.set m.sel l) (by rw [e]; simp only [exec, hl]) hs (by rw [ps]; exact .pop (ats hl))
    · have pp : ∀ (v : Int) (r : List Char), ({ m with inp := r }.push m.sel v).t1 i = { m.t1 i with b := v.natAbs :: (m.t1 i).b, la := if i = 27 then v.natAbs else (m.t1 i).la, i := r.map Char.toNat } := fun v r => by
        unfold Mem.t1 Mem.push; simp only [Mem.set, hs, if_true, ins, if_neg hi21]
        by_cases h27 : i = 27
        · simp only [if_pos h27]; rfl
        · simp only [if_neg h27]; rfl
      rcases hn : m.inp with _ | ⟨c, r⟩
      · refine go (b := true) (m' := m.push m.sel (-1)) (by rw [e]; simp only [exec, hn]) hs ?_
        have := pp (-1) m.inp
        rw [show m.push m.sel (-1) = { m with inp := m.inp }.push m.sel (-1) from rfl, this]; exact .eof (by show m.inp.map _ = _; rw [hn]; rfl)
      · refine go (b := true) (m' := { m with inp := r }.push m.sel (c.toNat : Int)) (by rw [e]; simp only [exec, hn]) hs ?_
        rw [pp]; exact .rd (by show m.inp.map _ = _; rw [hn]; rfl)
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · refine go (b := true) (m' := m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l)) (by rw [e]; simp only [exec, hl]) hs ?_
        have : nab ((if m.sel = 27 then m.last else a) :: a :: l) = (if i = 27 then (m.t1 i).la else a.natAbs) :: a.natAbs :: nab l := by
          unfold nab Mem.t1; rw [hs]
          by_cases h27 : i = 27
          · simp only [if_pos h27]; rfl
          · simp only [if_neg h27]; rfl
        rw [ps, this]; exact .dup (ats hl)
    · refine go (b := true) (m' := { m with sel := i }) (by rw [e]; rfl) rfl .id
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) hs .id
      · refine go (b := true) (m' := (m.set m.sel l).push i a) (by rw [e]; simp only [exec, hl]) hs ?_
        have : ((m.set m.sel l).push i a).t1 i = { m.t1 i with la := if i = 27 then a.natAbs else (m.t1 i).la } := by
          unfold Mem.t1 Mem.push
          simp only [Mem.set, hs, if_true, ins, if_neg hi21]
          rw [← hs, hl]
          by_cases h27 : i = 27
          · simp only [hs, if_pos h27]
          · simp only [hs, if_neg h27]
        rw [this]; exact .mv (ats hl)
    · have eb : exec w A m = bin f m := exec_bin hf m
      rcases hl : m.sto m.sel with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact go (b := false) (by rw [e, eb]; simp only [bin, hl]) hs .id
      · exact go (b := false) (by rw [e, eb]; simp only [bin, hl]) hs .id
      · cases hv : f b a with
        | none => simp only [eval, e, eb, bin, hl, hv] at h; cases h
        | some v =>
          refine go (b := true) (m' := m.set m.sel (v :: l)) (by rw [e, eb]; simp only [bin, hl, hv, pu]) hs ?_
          rw [ps]; exact .op (ats hl) (op m a b l v hI hl hv)


theorem tape_no {src : List Char} {f : Int → Int → Option Int} (hf : binFun w A = some f) (hi : i ≠ 0 ∧ i ≠ 21) (hok : ∀ k, Otp A i (fetch (rows src) k)) (I : Mem → Prop)
    (h0 : I (mem0 [1, 3, 4, 2, 5, 6, 0])) (st : ∀ k m b o m', I m → (m.sel = 0 ∨ m.sel = i) → exec w (fetch (rows src) k) m = .ok b o m' → I m')
    (op : ∀ m a b l v, I m → m.sto m.sel = a :: b :: l → f b a = some v → v.natAbs = b.natAbs ∨ v.natAbs < 48) : ¬ Solves w src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [1, 3, 4, 2, 5, 6, 0] (by unfold Valid; decide)
  have hT : (∃ T', T = '0' :: T') ∧ Bfr 49 50 T = true ∧ Ct T := by
    obtain ⟨v, hv⟩ := acc a
    have hs : text (sort [1, 3, 4, 2, 5, 6, 0]) = "0\n1\n2\n3\n4\n5\n6".toList ++ ['\n'] := by decide
    rw [hs] at hv
    cases v
    · have := List.append_cancel_right (show T ++ ['\n'] = _ from hv)
      subst this; exact ⟨⟨_, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · have : T = "0\n1\n2\n3\n4\n5\n6".toList ++ ['\n'] := (List.append_nil T).symm.trans hv
      subst this; exact ⟨⟨_, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hin : ((mem0 [1, 3, 4, 2, 5, 6, 0]).t0 i).i = [55, 10, 49, 10, 51, 10, 52, 10, 50, 10, 53, 10, 54, 10, 48, 10] := by show (mem0 _).inp.map _ = _; decide
  have hla : ((mem0 [1, 3, 4, 2, 5, 6, 0]).t0 i).la = 0 := by show (if i = 27 then _ else _) = _; split <;> rfl
  refine p0_no (runs2_of hf hi hok I st op) n ((mem0 [1, 3, 4, 2, 5, 6, 0]).t0 i) T
    ⟨trivial, fun h => by omega, fun _ => hla, (fun h => by cases h), .nil, fun _ => ⟨(fun v h => by cases h), (fun v h => by cases h), by rw [hla]; decide⟩, (fun c _ _ h => by cases h), ?_,
      .inr ⟨hT.1, (fun h => by cases h), (fun h => by cases h), by omega⟩, .inl hT.2.1, hT.2.2⟩ ⟨_, _, h0, rfl, rfl, e⟩
  rw [hin]; unfold Ri; decide

/-- 산술이 `자` 일 때 -/
theorem tape_cmp {src : List Char} (hi : i ≠ 0 ∧ i ≠ 21) (hok : ∀ k, Otp .cmp i (fetch (rows src) k)) : ¬ Solves w src :=
  tape_no (A := .cmp) rfl hi hok (fun _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun m a b l v _ _ h => by cases h; split <;> exact .inr (by decide)

/-- 산술이 `나` 일 때 -/
theorem tape_div {src : List Char} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hi : i ≠ 0 ∧ i ≠ 21) (hok : ∀ k, Otp .div i (fetch (rows src) k)) : ¬ Solves w src := by
  have opv : ∀ m a b l v, Ib m → m.sto m.sel = a :: b :: l → (if a = 0 then none else some (w (b.fdiv a))) = some v → v.natAbs ≤ 57 ∧ (v.natAbs = b.natAbs ∨ v.natAbs < 48) := ib_op hw
  have K := ib_keep hw
  refine tape_no (A := .div) rfl hi hok Ib ⟨by decide, (fun s v h => by cases h), by decide, by decide⟩ (fun k m b o m' h _ e => ?_) fun m a b l v h e hv => (opv m a b l v h e hv).2
  by_cases hm : fetch (rows src) k = .mov i
  · rw [hm] at e; simp only [exec] at e; split at e <;> cases e
    · exact h
    · rename_i a l hl
      have h' := K.pop _ _ _ h hl
      have ha := h.2.1 _ a (by rw [hl]; simp)
      refine ⟨h'.1, fun s v hv => ?_, ?_, h'.2.2.2⟩
      · rw [push_at] at hv; split at hv
        · rcases in_ins.1 hv with q | q
          · rw [q]; exact ha
          · exact h'.2.1 _ v q
        · exact h'.2.1 s v hv
      · show (if i = 27 then a else m.last).natAbs ≤ 57; split; exact ha; exact h.2.2.1
  · refine K.st1 (A := .div) rfl hi.2 hi.2 (p := fetch (rows src) k) ?_ h e
    rcases hok k with q | q | q | q | q | q | q | q | q | q <;> first | exact absurd q hm | (unfold Osr; simp [q])

end Aheui
#print axioms Aheui.tape_cmp
#print axioms Aheui.tape_div
