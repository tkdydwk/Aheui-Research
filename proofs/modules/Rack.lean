import Shelf
/-! # 큐 없이 스택만 고를 때: 아래에 깔린 글자는 위의 글자를 버려야 나온다
  산술이 `나`·`라`·`자` 가운데 하나이고 `ㅆ` 이 없고 큐를 고르지 않는다. 이때 새 값은 48 보다 작거나, 둘째로 꺼낸 값의 크기 그대로이다. 뒤의 것은 값이 제자리에 남은 것과 같다.
  입력 `9⏎1⏎2⏎3⏎4⏎5⏎6⏎7⏎8⏎0⏎` 에서는 `0` 을 읽기 전에 아무것도 찍을 수 없다. 그때 1~8 은 스택 셋에 흩어져 있고, 한 스택에 든 두 숫자는 큰 것이 위에 있다. 통로(ㅎ)는 마지막에 넣은 값 하나를 더 기억한다.
  값의 크기만 보면 되므로 저장 공간을 크기의 목록으로 바꾸어 적는다. -/
namespace Aheui
open Wall

/-- 고른 곳, 저장 공간마다 값의 크기, 통로의 마지막 값, 남은 입력 -/
structure Ab where
  s : Nat
  A : Nat → List Nat
  la : Nat
  i : List Nat
def up (A : Nat → List Nat) (s : Nat) (l : List Nat) : Nat → List Nat := fun t => if t = s then l else A t
theorem up_at {A s l t} : up A s l t = if t = s then l else A t := rfl

/-- 한 걸음. `some a` 는 크기가 a 인 값을 찍는 것이다. -/
inductive Ast (S : Nat → Prop) (σ : Ab) : Option Nat → Ab → Prop where
  | id : Ast S σ none σ
  | sel {s} : S s → Ast S σ none { σ with s := s }
  | pop {a l} : σ.A σ.s = a :: l → Ast S σ none { σ with A := up σ.A σ.s l }
  | pr {a l} : σ.A σ.s = a :: l → Ast S σ (some a) { σ with A := up σ.A σ.s l }
  | rd {c r} : σ.i = c :: r → Ast S σ none { σ with A := up σ.A σ.s (c :: σ.A σ.s), la := if σ.s = 27 then c else σ.la, i := r }
  | eof : σ.i = [] → Ast S σ none { σ with A := up σ.A σ.s (1 :: σ.A σ.s), la := if σ.s = 27 then 1 else σ.la }
  | dup {a l} : σ.A σ.s = a :: l → Ast S σ none { σ with A := up σ.A σ.s ((if σ.s = 27 then σ.la else a) :: a :: l) }
  | op {a b l z} : σ.A σ.s = a :: b :: l → (z = b ∨ z < 48) → Ast S σ none { σ with A := up σ.A σ.s (z :: l) }

/-- G n σ T: σ 에서 n 걸음 안에 멈추고 T 를 찍는 실행이 있다. -/
structure Runs1 (S : Nat → Prop) (G : Nat → Ab → List Char → Prop) : Prop where
  z : ∀ σ T, ¬ G 0 σ T
  s : ∀ n σ T, G (n+1) σ T → T = [] ∨ (∃ σ', Ast S σ none σ' ∧ G n σ' T) ∨
    ∃ a σ' c T', T = c :: T' ∧ (∀ p, c.toNat = p → 2 ≤ p → p ≤ 57 → a = p) ∧ Ast S σ (some a) σ' ∧ G n σ' T'

variable {S : Nat → Prop} {G : Nat → Ab → List Char → Prop}

/-- 한 걸음 뒤에 있는 큰 값은 전에도 있었거나 새로 읽었거나 통로의 마지막 값이다. -/
theorem Ast.mem {σ o σ'} (h : Ast S σ o σ') {t v} (hv : v ∈ σ'.A t) (h48 : 48 ≤ v) :
    v ∈ σ.A t ∨ t = σ.s ∧ ((∃ r, σ.i = v :: r ∧ σ'.i = r) ∨ σ.s = 27 ∧ v = σ.la) := by
  cases h with
  | id => exact .inl hv
  | sel => exact .inl hv
  | pop e | pr e =>
    simp only [up_at] at hv; split at hv
    · rename_i h; subst h; exact .inl (by rw [e]; simp [hv])
    · exact .inl hv
  | rd e =>
    simp only [up_at] at hv; split at hv
    · rename_i h; subst h
      rcases List.mem_cons.1 hv with q | q
      · subst q; exact .inr ⟨rfl, .inl ⟨_, e, rfl⟩⟩
      · exact .inl q
    · exact .inl hv
  | eof e =>
    simp only [up_at] at hv; split at hv
    · rename_i h; subst h
      rcases List.mem_cons.1 hv with q | q
      · omega
      · exact .inl q
    · exact .inl hv
  | dup e =>
    simp only [up_at] at hv; split at hv
    · rename_i h; subst h
      rcases List.mem_cons.1 hv with q | q
      · split at q
        · exact .inr ⟨rfl, .inr ⟨‹_›, q⟩⟩
        · exact .inl (by rw [e]; simp [q])
      · exact .inl (by rw [e]; exact q)
    · exact .inl hv
  | op e hz =>
    simp only [up_at] at hv; split at hv
    · rename_i h; subst h
      rcases List.mem_cons.1 hv with q | q
      · rcases hz with hz | hz
        · exact .inl (by rw [e]; simp [q, hz])
        · omega
      · exact .inl (by rw [e]; simp [q])
    · exact .inl hv
theorem Ast.last {σ o σ'} (h : Ast S σ o σ') : σ'.la = σ.la ∨ σ'.la = 1 ∨ σ.s = 27 ∧ ∃ r, σ.i = σ'.la :: r ∧ σ'.i = r := by
  cases h with
  | rd e =>
    show (if σ.s = 27 then _ else _) = _ ∨ (if σ.s = 27 then _ else _) = _ ∨ _
    split
    · exact .inr (.inr ⟨‹_›, _, by simp only; exact e, rfl⟩)
    · exact .inl rfl
  | eof e =>
    show (if σ.s = 27 then _ else _) = _ ∨ (if σ.s = 27 then _ else _) = _ ∨ _
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  | _ => exact .inl rfl
theorem Ast.inp {σ o σ'} (h : Ast S σ o σ') : σ'.i = σ.i ∨ ∃ c, σ.i = c :: σ'.i := by
  cases h with
  | rd e => exact .inr ⟨_, e⟩
  | _ => exact .inl rfl

/-- 없어진 글자는 다시 나오지 않는다. -/
theorem gone_a (R : Runs1 S G) {p : Nat} (hp : 49 ≤ p ∧ p ≤ 57) :
    ∀ n σ T, (∀ t, p ∉ σ.A t) → σ.la ≠ p → p ∉ σ.i → G n σ T → ∀ c ∈ T, c.toNat ≠ p := by
  intro n; induction n with
  | zero => intro σ T _ _ _ h; exact absurd h (R.z _ _)
  | succ n ih =>
    intro σ T h1 h2 h3 h
    have go : ∀ {o σ'}, Ast S σ o σ' → (∀ t, p ∉ σ'.A t) ∧ σ'.la ≠ p ∧ p ∉ σ'.i := fun hm => by
      refine ⟨fun t ht => ?_, ?_, ?_⟩
      · rcases hm.mem ht (by omega) with q | ⟨_, ⟨r, q, _⟩ | ⟨_, q⟩⟩
        · exact h1 t q
        · exact h3 (by rw [q]; simp)
        · exact h2 q.symm
      · rcases hm.last with q | q | ⟨_, r, q, _⟩
        · rw [q]; exact h2
        · omega
        · exact fun e => h3 (by rw [q, e]; simp)
      · rcases hm.inp with q | ⟨c, q⟩
        · rw [q]; exact h3
        · exact fun e => h3 (by rw [q]; simp [e])
    rcases R.s n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', rfl, hc, hm, e⟩
    · simp
    · obtain ⟨a, b, c⟩ := go hm; exact ih _ _ a b c e
    · obtain ⟨a1, b1, c1⟩ := go hm
      intro d hd
      rcases List.mem_cons.1 hd with q | q
      · subst q
        intro e'
        have := hc p e' (by omega) (by omega)
        subst this
        cases hm with
        | pr e1 => exact h1 σ.s (by rw [e1]; simp)
      · exact ih _ _ a1 b1 c1 e d q

/-- y 가 x 를 막고 있다. -/
structure Bl (x y : Nat) (σ : Ab) (t : Nat) : Prop where
  lo : ∀ s v, v ∈ σ.A s → v = x ∨ v = y → s = t
  pw : (σ.A t).Pairwise fun a b => ¬ (a = x ∧ b = y)
  la : σ.la ≠ x ∧ σ.la ≠ y
  ip : ∀ c ∈ σ.i, c ≠ x ∧ c ≠ y

theorem bl_no (R : Runs1 S G) {x y : Nat} (hx : 49 ≤ x ∧ x ≤ 56) (hy : 49 ≤ y ∧ y ≤ 56) (hxy : x ≠ y) :
    ∀ n σ T t, Bl x y σ t → Bfr x y T = true → G n σ T → False := by
  intro n; induction n with
  | zero => intro σ T t _ _ h; exact absurd h (R.z _ _)
  | succ n ih =>
    intro σ T t B hT h
    have go : ∀ {o σ'}, Ast S σ o σ' → Bl x y σ' t := fun {o σ'} hm => by
      refine ⟨fun s v hv hq => ?_, ?_, ?_, fun c hc => ?_⟩
      · rcases hm.mem hv (by omega) with q | ⟨_, ⟨r, q, _⟩ | ⟨_, q⟩⟩
        · exact B.lo s v q hq
        · have := B.ip v (by rw [q]; simp); omega
        · have := B.la; omega
      · have p := B.pw
        have cons : ∀ {v l}, l.Pairwise (fun a b => ¬ (a = x ∧ b = y)) → v ≠ x → (v :: l).Pairwise (fun a b => ¬ (a = x ∧ b = y)) :=
          fun h1 h2 => List.pairwise_cons.2 ⟨fun a _ e => h2 e.1, h1⟩
        cases hm with
        | id => exact p
        | sel => exact p
        | pop e | pr e =>
          simp only [up_at]; split
          · rename_i h; subst h; rw [e] at p; exact (List.pairwise_cons.1 p).2
          · exact p
        | rd e =>
          simp only [up_at]; split
          · rename_i h; subst h; exact cons p (B.ip _ (by rw [e]; exact List.mem_cons_self ..)).1
          · exact p
        | eof e =>
          simp only [up_at]; split
          · rename_i h; subst h; exact cons p (by omega)
          · exact p
        | dup e =>
          simp only [up_at]; split
          · rename_i h; subst h; rw [e] at p
            refine List.pairwise_cons.2 ⟨fun b hb q => ?_, p⟩
            split at q
            · exact B.la.1 q.1
            · rcases List.mem_cons.1 hb with r | r
              · exact hxy (q.1.symm.trans (r.symm.trans q.2))
              · exact (List.pairwise_cons.1 p).1 b r q
          · exact p
        | op e hz =>
          simp only [up_at]; split
          · rename_i h; subst h; rw [e] at p
            have p2 := (List.pairwise_cons.1 p).2
            rcases hz with hz | hz
            · rw [hz]; exact p2
            · exact cons (List.pairwise_cons.1 p2).2 (by omega)
          · exact p
      · rcases hm.last with q | q | ⟨_, r, q, _⟩
        · rw [q]; exact B.la
        · omega
        · exact B.ip _ (by rw [q]; simp)
      · rcases hm.inp with q | ⟨d, q⟩
        · exact B.ip c (q ▸ hc)
        · exact B.ip c (by rw [q]; simp [hc])
    rcases R.s n σ T h with rfl | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', rfl, hc, hm, e⟩
    · cases hT
    · exact ih _ _ _ (go hm) hT e
    · have B' := go hm
      unfold Bfr at hT
      split at hT
      · cases hT
      · split at hT
        · rename_i h1 h2
          have ha : a = x := hc x (by omega) (by omega) (by omega)
          obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 hT
          have hd' : (d.toNat : Int) = y := of_decide_eq_true hd'
          refine gone_a R (p := y) (by omega) n _ T' (fun s hs => ?_) B'.la.2 (fun hi => (B'.ip y hi).2 rfl) e d hd (by omega)
          have hs' := B'.lo s y hs (.inr rfl)
          subst hs'
          cases hm with
          | @pr _ l e1 =>
            have ht : σ.s = s := B.lo σ.s a (by rw [e1]; simp) (.inl ha)
            simp only [up_at, if_pos ht.symm] at hs
            have p := B.pw; rw [← ht, e1] at p
            exact (List.pairwise_cons.1 p).1 _ hs ⟨ha, rfl⟩
        · exact ih _ _ _ B' hT e

/-! ### `0` 을 읽을 때까지 -/

abbrev sq (v : Nat) : Prop := 49 ≤ v ∧ v ≤ 56
def Rq (a b : Nat) : Prop := sq a → sq b → b ≤ a

/-- 스택마다 늦게 읽은 것이 위에 있다. -/
structure Or1 (S : Nat → Prop) (σ : Ab) : Prop where
  sl : S σ.s
  em : ∀ s v, v ∈ σ.A s → S s
  uq : ∀ s s' v, v ∈ σ.A s → v ∈ σ.A s' → sq v → s = s'
  pw : ∀ s, (σ.A s).Pairwise Rq
  la : sq σ.la → (∀ v ∈ σ.A 27, sq v → v ≤ σ.la) ∧ ∀ s, σ.la ∈ σ.A s → s = 27
  nw : ∀ c ∈ σ.i, sq c → (∀ s v, v ∈ σ.A s → sq v → v < c) ∧ (sq σ.la → σ.la < c)
  io : σ.i.Pairwise fun a b => sq a → sq b → a < b

theorem Or1.step {σ o σ'} (O : Or1 S σ) (h : Ast S σ o σ') : Or1 S σ' := by
  have mm : ∀ {t v}, v ∈ σ'.A t → sq v → v ∈ σ.A t ∨ t = σ.s ∧ ((∃ r, σ.i = v :: r ∧ σ'.i = r) ∨ σ.s = 27 ∧ v = σ.la) := fun h1 h2 => h.mem h1 (by omega)
  have nwc : ∀ {c}, c ∈ σ'.i → c ∈ σ.i := fun hc => by
    rcases h.inp with q | ⟨d, q⟩
    · exact q ▸ hc
    · rw [q]; simp [hc]
  have new : ∀ {v r}, σ.i = v :: r → sq v → (∀ s u, u ∈ σ.A s → sq u → u < v) ∧ (sq σ.la → σ.la < v) := fun e hv => O.nw _ (by rw [e]; simp) hv
  refine ⟨?_, fun t v hv => ?_, fun s s' v h1 h2 hv => ?_, fun t => ?_, fun hl => ⟨fun v hv hs => ?_, fun s hs => ?_⟩, fun c hc hs => ⟨fun s v hv hv' => ?_, fun hl => ?_⟩, ?_⟩
  · cases h with
    | sel h => exact h
    | _ => exact O.sl
  · have em : ∀ {l : List Nat}, v ∈ up σ.A σ.s l t → S t := fun hv => by
      simp only [up_at] at hv; split at hv
      · rename_i h; rw [h]; exact O.sl
      · exact O.em t v hv
    cases h with
    | id => exact O.em t v hv
    | sel => exact O.em t v hv
    | _ => exact em hv
  · rcases mm h1 hv with q | ⟨e, q⟩ <;> rcases mm h2 hv with q' | ⟨e', q'⟩
    · exact O.uq s s' v q q' hv
    · rcases q' with ⟨r, q', _⟩ | ⟨q', q2⟩
      · have := (new q' hv).1 s v q hv; omega
      · subst q2; rw [e', q']; exact (O.la hv).2 s q
    · rcases q with ⟨r, q, _⟩ | ⟨q, q2⟩
      · have := (new q hv).1 s' v q' hv; omega
      · subst q2; rw [e, q]; exact ((O.la hv).2 s' q').symm
    · rw [e, e']
  · have p := O.pw t
    have cons : ∀ {v l}, l.Pairwise Rq → (sq v → ∀ b ∈ l, sq b → b ≤ v) → (v :: l).Pairwise Rq :=
      fun h1 h2 => List.pairwise_cons.2 ⟨fun b hb h3 h4 => h2 h3 b hb h4, h1⟩
    cases h with
    | id => exact p
    | sel => exact p
    | pop e | pr e =>
      simp only [up_at]; split
      · rename_i h; subst h; rw [e] at p; exact (List.pairwise_cons.1 p).2
      · exact p
    | rd e =>
      simp only [up_at]; split
      · rename_i h; subst h; exact cons p fun h1 b hb h2 => Nat.le_of_lt ((new e h1).1 _ b hb h2)
      · exact p
    | eof e =>
      simp only [up_at]; split
      · rename_i h; subst h; exact cons p fun h1 => by omega
      · exact p
    | dup e =>
      simp only [up_at]; split
      · rename_i h; subst h
        refine e ▸ cons p fun h1 b hb h2 => ?_
        split at h1
        · rename_i h27; rw [if_pos h27]; exact (O.la h1).1 b (h27 ▸ hb) h2
        · rename_i h27; rw [if_neg h27]
          rw [e] at hb p
          rcases List.mem_cons.1 hb with r | r
          · omega
          · exact (List.pairwise_cons.1 p).1 b r h1 h2
      · exact p
    | op e hz =>
      simp only [up_at]; split
      · rename_i h; subst h; rw [e] at p
        have p2 := (List.pairwise_cons.1 p).2
        rcases hz with hz | hz
        · rw [hz]; exact p2
        · exact cons (List.pairwise_cons.1 p2).2 fun h1 => by omega
      · exact p
  · rcases h.last with e | e | ⟨h27, r, e, _⟩
    · rw [e] at hl ⊢
      rcases mm hv hs with q | ⟨h27, ⟨r, q, q'⟩ | ⟨_, q⟩⟩
      · exact (O.la hl).1 v q hs
      · cases h with
        | @rd c r' e1 =>
          have : (if σ.s = 27 then c else σ.la) = σ.la := e
          rw [if_pos h27.symm] at this
          have := (new e1 (by omega)).2 hl; omega
        | _ => simp_all
      · omega
    · omega
    · rcases mm hv hs with q | ⟨_, ⟨r', q, _⟩ | ⟨_, q⟩⟩
      · exact Nat.le_of_lt ((new e hl).1 _ v q hs)
      · rw [e] at q; cases q; exact Nat.le_refl _
      · subst q; exact Nat.le_of_lt ((new e hl).2 hs)
  · rcases h.last with e | e | ⟨h27, r, e, _⟩
    · rw [e] at hl hs
      rcases mm hs hl with q | ⟨_, ⟨r, q, _⟩ | ⟨q, _⟩⟩
      · exact (O.la hl).2 s q
      · have := (new q hl).2 hl; omega
      · omega
    · omega
    · rcases mm hs hl with q | ⟨q, _⟩
      · have := (new e hl).1 _ _ q hl; omega
      · omega
  · rcases mm hv hv' with q | ⟨_, ⟨r, q, q'⟩ | ⟨_, q⟩⟩
    · exact (O.nw c (nwc hc) hs).1 s v q hv'
    · have io := O.io; rw [q] at io; exact (List.pairwise_cons.1 io).1 c (q' ▸ hc) hv' hs
    · subst q; exact (O.nw c (nwc hc) hs).2 hv'
  · rcases h.last with e | e | ⟨_, r, e, e'⟩
    · rw [e] at hl ⊢; exact (O.nw c (nwc hc) hs).2 hl
    · omega
    · have io := O.io; rw [e] at io; exact (List.pairwise_cons.1 io).1 c (e' ▸ hc) hl hs
  · rcases h.inp with q | ⟨d, q⟩
    · rw [q]; exact O.io
    · have io := O.io; rw [q] at io; exact (List.pairwise_cons.1 io).2

/-- 다섯을 셋과 하나에 나누면 어느 둘은 같은 데에 있다. -/
theorem five_in {P Q R : Nat → Prop} {b z : Nat} (h : ∀ v, b ≤ v → v ≤ b + 4 → P v ∨ Q v ∨ R v ∨ v = z) :
    ∃ x y, b ≤ x ∧ x < y ∧ y ≤ b + 4 ∧ x ≠ z ∧ y ≠ z ∧ (P x ∧ P y ∨ Q x ∧ Q y ∨ R x ∧ R y) := by
  apply Classical.byContradiction; intro hn
  have one : ∀ P' : Nat → Prop, (∀ x y, b ≤ x → x < y → y ≤ b + 4 → x ≠ z → y ≠ z → P' x → P' y → False) → ∃ p, ∀ v, b ≤ v → v ≤ b + 4 → v ≠ z → P' v → v = p := fun P' H => by
    by_cases he : ∃ p, b ≤ p ∧ p ≤ b + 4 ∧ p ≠ z ∧ P' p
    · obtain ⟨p, h1, h2, h3, h4⟩ := he
      refine ⟨p, fun v v1 v2 v3 v4 => ?_⟩
      apply Classical.byContradiction; intro hne
      rcases Nat.lt_or_gt_of_ne hne with q | q
      · exact H v p v1 q h2 v3 h3 v4 h4
      · exact H p v h1 q v2 h3 v3 h4 v4
    · exact ⟨0, fun v v1 v2 v3 v4 => absurd ⟨v, v1, v2, v3, v4⟩ he⟩
  obtain ⟨p, hp⟩ := one P fun x y a1 a2 a3 a4 a5 a6 a7 => hn ⟨x, y, a1, a2, a3, a4, a5, .inl ⟨a6, a7⟩⟩
  obtain ⟨q, hq⟩ := one Q fun x y a1 a2 a3 a4 a5 a6 a7 => hn ⟨x, y, a1, a2, a3, a4, a5, .inr (.inl ⟨a6, a7⟩)⟩
  obtain ⟨r, hr⟩ := one R fun x y a1 a2 a3 a4 a5 a6 a7 => hn ⟨x, y, a1, a2, a3, a4, a5, .inr (.inr ⟨a6, a7⟩)⟩
  have key : ∀ v, b ≤ v → v ≤ b + 4 → v = p ∨ v = q ∨ v = r ∨ v = z := fun v h1 h2 => by
    by_cases hz : v = z
    · exact .inr (.inr (.inr hz))
    · rcases h v h1 h2 with e | e | e | e
      · exact .inl (hp v h1 h2 hz e)
      · exact .inr (.inl (hq v h1 h2 hz e))
      · exact .inr (.inr (.inl (hr v h1 h2 hz e)))
      · exact absurd e hz
  have := key b (by omega) (by omega); have := key (b+1) (by omega) (by omega); have := key (b+2) (by omega) (by omega)
  have := key (b+3) (by omega) (by omega); have := key (b+4) (by omega) (by omega)
  omega

/-- `0` 까지 읽은 뒤에는 이미 늦었다. -/
theorem fin_a (R : Runs1 S G) {i j : Nat} (hS : ∀ s, S s → s = 0 ∨ s = i ∨ s = j) {n σ T} (O : Or1 S σ) (hi : σ.i = [10])
    (hT : ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y T = true) (h : G n σ T) : False := by
  have pres : ∀ v : Nat, 49 ≤ v → v ≤ 53 → v ∈ σ.A 0 ∨ v ∈ σ.A i ∨ v ∈ σ.A j ∨ v = σ.la := fun v h1 h2 => by
    apply Classical.byContradiction; intro hn
    obtain ⟨d, hd, e⟩ := (bfr_mem (hT v 56 (by omega) (by omega) (by omega))).1
    refine gone_a R (p := v) (by omega) n σ T (fun s hs => hn ?_) (fun q => hn (.inr (.inr (.inr q.symm)))) (by rw [hi]; simp; omega) h d hd (by omega)
    rcases hS s (O.em s v hs) with rfl | rfl | rfl
    · exact .inl hs
    · exact .inr (.inl hs)
    · exact .inr (.inr (.inl hs))
  obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := five_in (P := fun v => v ∈ σ.A 0) (Q := fun v => v ∈ σ.A i) (R := fun v => v ∈ σ.A j) (b := 49) (z := σ.la) pres
  have fin : ∀ s, x ∈ σ.A s → y ∈ σ.A s → False := fun s hx hy =>
    bl_no R (x := x) (y := y) (by omega) (by omega) (by omega) n σ T s
      ⟨fun s' v hv hq => by
        rcases hq with rfl | rfl
        · exact O.uq _ _ _ hv hx (by omega)
        · exact O.uq _ _ _ hv hy (by omega),
       (O.pw s).imp fun {a b} p q => by have := p (by omega) (by omega); omega,
       ⟨h4.symm, h5.symm⟩, fun c hc => by rw [hi, List.mem_singleton] at hc; omega⟩ (hT x y (by omega) (by omega) (by omega)) h
  rcases h6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact fin _ a b
  · exact fin _ a b
  · exact fin _ a b

/-- `0` 을 읽기 전에는 아무것도 찍을 수 없다. -/
theorem wait_a (R : Runs1 S G) {i j : Nat} (hS : ∀ s, S s → s = 0 ∨ s = i ∨ s = j) {T0} (hT : ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y ('0' :: T0) = true) :
    ∀ n σ r, Or1 S σ → σ.i = r ++ [48, 10] → 48 ∉ r → (∀ s, 48 ∉ σ.A s) → σ.la ≠ 48 → G n σ ('0' :: T0) → False := by
  intro n; induction n with
  | zero => intro σ r _ _ _ _ _ h; exact R.z _ _ h
  | succ n ih =>
    intro σ r O hi h0 h48 hl h
    rcases R.s n σ _ h with h | ⟨σ', hm, e⟩ | ⟨a, σ', c, T', he, hc, hm, e⟩
    · cases h
    · have O' := O.step hm
      rcases r with _ | ⟨c, r⟩
      · by_cases hi' : σ'.i = [10]
        · exact fin_a R hS O' hi' hT e
        · have hi2 : σ'.i = [] ++ [48, 10] := by
            rcases hm.inp with q | ⟨d, q⟩
            · rw [q]; exact hi
            · rw [hi] at q; simp only [List.nil_append, List.cons.injEq] at q; exact absurd q.2.symm hi'
          have nr : ∀ {v r}, σ.i = v :: r → σ'.i = r → False := fun q q' => hi' (by rw [hi] at q; cases q; exact q')
          refine ih σ' [] O' hi2 h0 (fun s hs => ?_) ?_ e
          · rcases hm.mem hs (by omega) with q | ⟨_, ⟨r, q, q'⟩ | ⟨_, q⟩⟩
            · exact h48 s q
            · exact nr q q'
            · exact hl q.symm
          · rcases hm.last with q | q | ⟨_, r, q, q'⟩
            · rw [q]; exact hl
            · omega
            · exact (nr q q').elim
      · have h0' : c ≠ 48 ∧ 48 ∉ r := by simp at h0; exact ⟨fun h => h0.1 h.symm, h0.2⟩
        have nr : ∀ {v r'}, σ.i = v :: r' → v ≠ 48 := fun q => by rw [hi] at q; cases q; exact h0'.1
        have hs : (∀ s, 48 ∉ σ'.A s) ∧ σ'.la ≠ 48 := by
          refine ⟨fun s hs => ?_, ?_⟩
          · rcases hm.mem hs (by omega) with q | ⟨_, ⟨r, q, q'⟩ | ⟨_, q⟩⟩
            · exact h48 s q
            · exact nr q rfl
            · exact hl q.symm
          · rcases hm.last with q | q | ⟨_, r, q, q'⟩
            · rw [q]; exact hl
            · omega
            · exact nr q
        rcases hm.inp with q | ⟨d, q⟩
        · exact ih σ' (c :: r) O' (q.trans hi) h0 hs.1 hs.2 e
        · rw [hi] at q; simp only [List.cons_append, List.cons.injEq] at q
          exact ih σ' r O' q.2.symm h0'.2 hs.1 hs.2 e
    · cases he
      have := hc 48 (by decide) (by omega) (by omega)
      subst this
      cases hm with
      | pr e1 => exact h48 σ.s (by rw [e1]; simp)


/-! ### 실제 실행 -/

def Mem.ab (m : Mem) : Ab := ⟨m.sel, fun s => (m.sto s).map Int.natAbs, m.last.natAbs, m.inp.map Char.toNat⟩

theorem ab_set {m : Mem} {s l} : (fun t => ((m.set s l).sto t).map Int.natAbs) = up m.ab.A s (l.map Int.natAbs) := by
  funext t; simp only [set_at, up_at, Mem.ab]; split <;> rfl

/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ, ㅅ 두 가지, 그리고 산술 a -/
def Osr (a : Op) (i j : Nat) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel i ∨ o = .sel j ∨ o = a

variable {w : Int → Int} {g : List (List Char)} {i j : Nat} {A : Op}

/-- 실행 내내 지켜지는 조건 I 가 있고, 그 아래에서 산술의 결과가 작거나 둘째 값의 크기 그대로이면 위의 논증을 쓸 수 있다. -/
theorem runs_of {f : Int → Int → Option Int} (hf : binFun w A = some f) (hok : ∀ k, Osr A i j (fetch g k)) (I : Mem → Prop)
    (hq : ∀ m, I m → m.sel ≠ 21) (st : ∀ k m b o m', I m → exec w (fetch g k) m = .ok b o m' → I m')
    (op : ∀ m a b l v, I m → m.sto m.sel = a :: b :: l → f b a = some v → v.natAbs = b.natAbs ∨ v.natAbs < 48) :
    Runs1 (fun s => s = 0 ∨ s = i ∨ s = j) fun n σ T => ∃ k m, I m ∧ m.ab = σ ∧ eval w g n k m = some T := by
  refine ⟨fun σ T h => ?_, fun n σ T h => ?_⟩
  · obtain ⟨k, m, _, _, h⟩ := h; cases h
  · obtain ⟨k, m, hI, rfl, h⟩ := h
    have hs := hq m hI
    have go : ∀ {b m'}, exec w (fetch g k) m = .ok b [] m' → Ast (fun s => s = 0 ∨ s = i ∨ s = j) m.ab none m'.ab →
        T = [] ∨ (∃ σ', Ast (fun s => s = 0 ∨ s = i ∨ s = j) m.ab none σ' ∧ ∃ k m, I m ∧ m.ab = σ' ∧ eval w g n k m = some T) ∨
        ∃ a σ' c T', T = c :: T' ∧ (∀ p, c.toNat = p → 2 ≤ p → p ≤ 57 → a = p) ∧ Ast (fun s => s = 0 ∨ s = i ∨ s = j) m.ab (some a) σ' ∧ ∃ k m, I m ∧ m.ab = σ' ∧ eval w g n k m = some T' := fun {b m'} e hm => by
      have hI' := st k m b [] m' hI e
      simp only [eval, e] at h
      obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
      exact .inr (.inl ⟨_, hm, _, m', hI', rfl, by rw [e2, ← e3]; rfl⟩)
    have ats : ∀ {l}, m.sto m.sel = l → m.ab.A m.ab.s = l.map Int.natAbs := fun e => by show (m.sto m.sel).map _ = _; rw [e]
    have ps : ∀ {l}, (m.set m.sel l).ab = { m.ab with A := up m.ab.A m.ab.s (l.map Int.natAbs) } := fun {l} => by
      show (⟨_, fun t => ((m.set m.sel l).sto t).map Int.natAbs, _, _⟩ : Ab) = _
      rw [ab_set]; rfl
    have pu : ∀ {v : Int}, ins m.sel v (m.sto m.sel) = v :: m.sto m.sel := fun {v} => by unfold ins; rw [if_neg hs]
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact go (b := true) (by rw [e]; rfl) .id
    · simp only [eval, e, exec] at h; cases h; exact .inl rfl
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) .id
      · have ex : exec w (fetch g k) m = .ok true [chr a] (m.set m.sel l) := by rw [e]; simp only [exec, hl]
        have hI' := st k m _ _ _ hI ex
        simp only [eval, ex] at h
        obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
        refine .inr (.inr ⟨a.natAbs, _, chr a, x, e3.symm, fun p hp h2 h3 => ?_, ?_, _, _, hI', rfl, e2⟩)
        · have := chr_code (v := a) (c := chr a) (by omega) rfl; omega
        · rw [ps]; exact .pr (ats hl)
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) .id
      · exact go (b := true) (m' := m.set m.sel l) (by rw [e]; simp only [exec, hl]) (by rw [ps]; exact .pop (ats hl))
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) .id
      · exact go (b := decide (a ≠ 0)) (m' := m.set m.sel l) (by rw [e]; simp only [exec, hl]) (by rw [ps]; exact .pop (ats hl))
    · rcases hi : m.inp with _ | ⟨c, r⟩
      · refine go (b := true) (m' := m.push m.sel (-1)) (by rw [e]; simp only [exec, hi]) ?_
        have : (m.push m.sel (-1)).ab = { m.ab with A := up m.ab.A m.ab.s (1 :: m.ab.A m.ab.s), la := if m.ab.s = 27 then 1 else m.ab.la } := by
          show (⟨_, fun t => ((m.set m.sel (ins m.sel (-1) (m.sto m.sel))).sto t).map Int.natAbs, Int.natAbs (if m.sel = 27 then -1 else m.last), _⟩ : Ab) = _
          rw [ab_set, pu, apply_ite Int.natAbs]; rfl
        rw [this]; exact .eof (by show m.inp.map _ = _; rw [hi]; rfl)
      · refine go (b := true) (m' := { m with inp := r }.push m.sel (c.toNat : Int)) (by rw [e]; simp only [exec, hi]) ?_
        have : ({ m with inp := r }.push m.sel (c.toNat : Int)).ab = { m.ab with A := up m.ab.A m.ab.s (c.toNat :: m.ab.A m.ab.s), la := if m.ab.s = 27 then c.toNat else m.ab.la, i := r.map Char.toNat } := by
          show (⟨_, fun t => ((m.set m.sel (ins m.sel (c.toNat : Int) (m.sto m.sel))).sto t).map Int.natAbs, Int.natAbs (if m.sel = 27 then (c.toNat : Int) else m.last), _⟩ : Ab) = _
          rw [ab_set, pu, apply_ite Int.natAbs]; rfl
        rw [this]; exact .rd (by show m.inp.map _ = _; rw [hi]; rfl)
    · rcases hl : m.sto m.sel with _ | ⟨a, l⟩
      · exact go (b := false) (by rw [e]; simp only [exec, hl]) .id
      · refine go (b := true) (m' := m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l)) (by rw [e]; simp only [exec, hl]) ?_
        rw [ps, List.map_cons, apply_ite Int.natAbs]; exact .dup (ats hl)
    · exact go (b := true) (m' := { m with sel := i }) (by rw [e]; rfl) (.sel (.inr (.inl rfl)))
    · exact go (b := true) (m' := { m with sel := j }) (by rw [e]; rfl) (.sel (.inr (.inr rfl)))
    · have eb : exec w A m = bin f m := exec_bin hf m
      rcases hl : m.sto m.sel with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact go (b := false) (by rw [e, eb]; simp only [bin, hl]) .id
      · exact go (b := false) (by rw [e, eb]; simp only [bin, hl]) .id
      · cases hv : f b a with
        | none => simp only [eval, e, eb, bin, hl, hv] at h; cases h
        | some v =>
          refine go (b := true) (m' := m.set m.sel (v :: l)) (by rw [e, eb]; simp only [bin, hl, hv, ins, if_neg hs]) ?_
          rw [ps]; exact .op (ats hl) (op m a b l v hI hl hv)

theorem rack_no {src : List Char} {f : Int → Int → Option Int} (hf : binFun w A = some f) (hok : ∀ k, Osr A i j (fetch (rows src) k)) (I : Mem → Prop)
    (h0 : I (mem0 [1, 2, 3, 4, 5, 6, 7, 8, 0])) (hq : ∀ m, I m → m.sel ≠ 21) (st : ∀ k m b o m', I m → exec w (fetch (rows src) k) m = .ok b o m' → I m')
    (op : ∀ m a b l v, I m → m.sto m.sel = a :: b :: l → f b a = some v → v.natAbs = b.natAbs ∨ v.natAbs < 48) : ¬ Solves w src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [1, 2, 3, 4, 5, 6, 7, 8, 0] (by unfold Valid; decide)
  have hT : ∃ T0, T = '0' :: T0 ∧ ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y ('0' :: T0) = true := by
    have fin : ∀ T : List Char, (∀ x ∈ [49, 50, 51, 52, 53, 54, 55, (56 : Int)], ∀ y ∈ [49, 50, 51, 52, 53, 54, 55, (56 : Int)], x < y → Bfr x y T = true) → ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y T = true :=
      fun T h x y h1 h2 h3 => h x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) y (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) h2
    obtain ⟨v, hv⟩ := acc a
    have hs : text (sort [1, 2, 3, 4, 5, 6, 7, 8, 0]) = "0\n1\n2\n3\n4\n5\n6\n7\n8".toList ++ ['\n'] := by decide
    rw [hs] at hv
    cases v
    · have := List.append_cancel_right (show T ++ ['\n'] = _ from hv)
      exact ⟨_, this, fin _ (by decide)⟩
    · have : T = "0\n1\n2\n3\n4\n5\n6\n7\n8".toList ++ ['\n'] := (List.append_nil T).symm.trans hv
      exact ⟨_, this, fin _ (by decide)⟩
  obtain ⟨T0, rfl, hT⟩ := hT
  have hi : (mem0 [1, 2, 3, 4, 5, 6, 7, 8, 0]).ab.i = [57, 10, 49, 10, 50, 10, 51, 10, 52, 10, 53, 10, 54, 10, 55, 10, 56, 10] ++ [48, 10] := by decide
  refine wait_a (runs_of hf hok I hq st op) (fun _ h => h) hT n (mem0 [1, 2, 3, 4, 5, 6, 7, 8, 0]).ab _
    ⟨.inl rfl, (fun s v h => by cases h), (fun s s' v h => by cases h), (fun s => .nil), (fun h => absurd h (by decide)), fun c hc hs => ⟨(fun s v h => by cases h), fun h => absurd h (by decide)⟩, ?_⟩ hi (by decide) (fun s h => by cases h) (by decide) ⟨_, _, h0, rfl, e⟩
  rw [hi]; decide

/-- 산술이 `자` 일 때 -/
theorem rack_cmp {src : List Char} (hi : i ≠ 21) (hj : j ≠ 21) (hok : ∀ k, Osr .cmp i j (fetch (rows src) k)) : ¬ Solves w src := by
  refine rack_no (A := .cmp) rfl hok (fun m => m.sel ≠ 21) (by decide) (fun _ h => h) (fun k m b o m' h e => ?_) (fun m a b l v _ _ h => ?_)
  · rcases hok k with q | q | q | q | q | q | q | q | q | q <;> rw [q] at e <;> simp only [exec, bin] at e <;> (try split at e) <;> (try cases e) <;> first | exact h | exact hi | exact hj
  · cases h; split <;> exact .inr (by decide)


/-- 한 걸음이 저장 공간에 하는 일을 조건 I 의 꼴로 나눈다. -/
structure Keep (w : Int → Int) (f : Int → Int → Option Int) (I : Mem → Prop) : Prop where
  sel : ∀ m s, I m → s ≠ 21 → I { m with sel := s }
  pop : ∀ m a l, I m → m.sto m.sel = a :: l → I (m.set m.sel l)
  rd : ∀ m c r, I m → m.inp = c :: r → I ({ m with inp := r }.push m.sel (c.toNat : Int))
  eof : ∀ m, I m → m.inp = [] → I (m.push m.sel (-1))
  dup : ∀ m a l, I m → m.sto m.sel = a :: l → I (m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l))
  op : ∀ m a b l v, I m → m.sto m.sel = a :: b :: l → f b a = some v → I (m.set m.sel (ins m.sel v l))
theorem Keep.st1 {f : Int → Int → Option Int} {I : Mem → Prop} (K : Keep w f I) (hf : binFun w A = some f) (hi : i ≠ 21) (hj : j ≠ 21) {p : Op} (hp : Osr A i j p)
    {m b o m'} (h : I m) (e : exec w p m = .ok b o m') : I m' := by
  rcases hp with q | q | q | q | q | q | q | q | q | q <;> rw [q] at e
  · cases e; exact h
  · cases e
  · simp only [exec] at e; split at e <;> cases e
    · exact h
    · exact K.pop _ _ _ h ‹_›
  · simp only [exec] at e; split at e <;> cases e
    · exact h
    · exact K.pop _ _ _ h ‹_›
  · simp only [exec] at e; split at e <;> cases e
    · exact h
    · exact K.pop _ _ _ h ‹_›
  · simp only [exec] at e; split at e <;> cases e
    · exact K.eof _ h ‹_›
    · exact K.rd _ _ _ h ‹_›
  · simp only [exec] at e; split at e <;> cases e
    · exact h
    · exact K.dup _ _ _ h ‹_›
  · cases e; exact K.sel _ _ h hi
  · cases e; exact K.sel _ _ h hj
  · rw [exec_bin hf] at e; simp only [bin] at e; split at e
    · split at e <;> cases e; exact K.op _ _ _ _ _ h ‹_› ‹_›
    · cases e; exact h
theorem Keep.st {f : Int → Int → Option Int} {I : Mem → Prop} (K : Keep w f I) (hf : binFun w A = some f) (hi : i ≠ 21) (hj : j ≠ 21) (hok : ∀ k, Osr A i j (fetch g k)) :
    ∀ k m b o m', I m → exec w (fetch g k) m = .ok b o m' → I m' := fun k _ _ _ _ h e => K.st1 hf hi hj (hok k) h e

theorem div_tab : ∀ a < 115, ∀ b < 115, a ≠ 57 → ((((b : Nat) : Int) - 57).fdiv (((a : Nat) : Int) - 57)).natAbs ≤ 57 ∧
    (((((b : Nat) : Int) - 57).fdiv (((a : Nat) : Int) - 57)).natAbs = (((b : Nat) : Int) - 57).natAbs ∨ ((((b : Nat) : Int) - 57).fdiv (((a : Nat) : Int) - 57)).natAbs < 48) := by decide +kernel
theorem div_small {a b : Int} (ha : a.natAbs ≤ 57) (hb : b.natAbs ≤ 57) (h0 : a ≠ 0) : (b.fdiv a).natAbs ≤ 57 ∧ ((b.fdiv a).natAbs = b.natAbs ∨ (b.fdiv a).natAbs < 48) := by
  have := div_tab (a + 57).toNat (by omega) (b + 57).toNat (by omega) (by omega)
  rw [show (((a + 57).toNat : Nat) : Int) - 57 = a by omega, show (((b + 57).toNat : Nat) : Int) - 57 = b by omega] at this
  exact this
theorem mod_tab : ∀ a < 58, ∀ b < 58, a ≠ 0 → 0 ≤ ((b : Nat) : Int).fmod (a : Nat) ∧ ((b : Nat) : Int).fmod (a : Nat) ≤ 57 ∧ ((((b : Nat) : Int).fmod (a : Nat)).natAbs = b ∨ (((b : Nat) : Int).fmod (a : Nat)).natAbs < 48) := by decide +kernel

/-- 산술이 `나` 일 때: 크기가 57 을 넘지 않는다. -/
def Ib (m : Mem) : Prop := m.sel ≠ 21 ∧ (∀ s, ∀ v ∈ m.sto s, v.natAbs ≤ 57) ∧ m.last.natAbs ≤ 57 ∧ ∀ c ∈ m.inp, c.toNat ≤ 57
theorem Ib.put {m : Mem} {l} (h : Ib m) (hl : ∀ v ∈ l, v.natAbs ≤ 57) : Ib (m.set m.sel l) := by
  refine ⟨h.1, fun s v hv => ?_, h.2.2⟩
  rw [set_at] at hv; split at hv
  · exact hl v hv
  · exact h.2.1 s v hv
theorem ib_op (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) : ∀ m a b l v, Ib m → m.sto m.sel = a :: b :: l → (if a = 0 then none else some (w (b.fdiv a))) = some v → v.natAbs ≤ 57 ∧ (v.natAbs = b.natAbs ∨ v.natAbs < 48) := fun m a b l v h hl hv => by
  split at hv
  · cases hv
  · rename_i h0
    have := div_small (h.2.1 _ a (by rw [hl]; simp)) (h.2.1 _ b (by rw [hl]; simp)) h0
    rw [hw _ (by omega) (by omega)] at hv; cases hv; exact this
theorem ib_keep (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) : Keep w (fun b a => if a = 0 then none else some (w (b.fdiv a))) Ib := by
  refine ⟨fun m s h hs => ⟨hs, h.2⟩, fun m a l h e => h.put fun v hv => h.2.1 _ v (by rw [e]; simp [hv]), fun m c r h e => ?_, fun m h e => ?_, fun m a l h e => h.put fun v hv => ?_, fun m a b l v h e hv => h.put fun u hu => ?_⟩
  · have hc := h.2.2.2 c (by rw [e]; simp)
    have h' : Ib { m with inp := r } := ⟨h.1, h.2.1, h.2.2.1, fun d hd => h.2.2.2 d (by rw [e]; simp [hd])⟩
    have q := h'.put (l := ins m.sel (c.toNat : Int) (m.sto m.sel)) fun v hv => by
      rcases in_ins.1 hv with q | q
      · rw [q]; omega
      · exact h.2.1 _ v q
    exact ⟨q.1, q.2.1, by show (if m.sel = 27 then (c.toNat : Int) else m.last).natAbs ≤ 57; split; omega; exact h.2.2.1, q.2.2.2⟩
  · have q := h.put (l := ins m.sel (-1) (m.sto m.sel)) fun v hv => by
      rcases in_ins.1 hv with q | q
      · rw [q]; decide
      · exact h.2.1 _ v q
    exact ⟨q.1, q.2.1, by show (if m.sel = 27 then (-1 : Int) else m.last).natAbs ≤ 57; split; decide; exact h.2.2.1, q.2.2.2⟩
  · rcases List.mem_cons.1 hv with q | q
    · split at q
      · rw [q]; exact h.2.2.1
      · rw [q]; exact h.2.1 _ a (by rw [e]; simp)
    · exact h.2.1 _ v (by rw [e]; exact q)
  · rcases in_ins.1 hu with q | q
    · rw [q]; exact (ib_op hw m a b l v h e hv).1
    · exact h.2.1 _ u (by rw [e]; simp [q])
theorem rack_div {src : List Char} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hi : i ≠ 21) (hj : j ≠ 21) (hok : ∀ k, Osr .div i j (fetch (rows src) k)) : ¬ Solves w src := by
  exact rack_no (A := .div) rfl hok Ib ⟨by decide, (fun s v h => by cases h), by decide, by decide⟩ (fun _ h => h.1) ((ib_keep hw).st rfl hi hj hok) fun m a b l v h e hv => (ib_op hw m a b l v h e hv).2

/-- 산술이 `라` 일 때: -1 은 입력이 끝난 뒤에만 나오고, 그 위에는 -1 과 0 만 쌓인다. -/
structure Im (m : Mem) : Prop where
  sl : m.sel ≠ 21
  rg : ∀ s, ∀ v ∈ m.sto s, -1 ≤ v ∧ v ≤ 57
  pw : ∀ s, (m.sto s).Pairwise fun a b => b = -1 → a ≤ 0
  la : -1 ≤ m.last ∧ m.last ≤ 57 ∧ (-1 ∈ m.sto 27 → m.last ≤ 0)
  ip : ∀ c ∈ m.inp, c.toNat ≤ 57
  no : m.inp ≠ [] → (∀ s, -1 ∉ m.sto s) ∧ m.last ≠ -1
theorem Im.put {m : Mem} {l i' z} (h : Im m) (hl : ∀ v ∈ l, -1 ≤ v ∧ v ≤ 57) (hp : l.Pairwise fun a b => b = -1 → a ≤ 0)
    (hz : -1 ≤ z ∧ z ≤ 57) (hz' : -1 ∈ (m.set m.sel l).sto 27 → z ≤ 0) (hi : ∀ c ∈ i', c ∈ m.inp) (hn : i' ≠ [] → -1 ∉ l ∧ z ≠ -1) : Im { m.set m.sel l with last := z, inp := i' } := by
  refine ⟨h.sl, fun s v hv => ?_, fun s => ?_, ⟨hz.1, hz.2, hz'⟩, fun c hc => h.ip c (hi c hc), fun h1 => ⟨fun s hs => ?_, (hn h1).2⟩⟩
  · have hv : v ∈ (m.set m.sel l).sto s := hv
    rw [set_at] at hv; split at hv
    · exact hl v hv
    · exact h.rg s v hv
  · show ((m.set m.sel l).sto s).Pairwise _
    rw [set_at]; split
    · exact hp
    · exact h.pw s
  · have hs : -1 ∈ (m.set m.sel l).sto s := hs
    rw [set_at] at hs; split at hs
    · exact (hn h1).1 hs
    · refine (h.no fun e => h1 ?_).1 s hs
      rcases i' with _ | ⟨c, r⟩
      · rfl
      · have := hi c (by simp); rw [e] at this; cases this
theorem rack_mod {src : List Char} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hi : i ≠ 21) (hj : j ≠ 21) (hok : ∀ k, Osr .mod i j (fetch (rows src) k)) : ¬ Solves w src := by
  have opv : ∀ m a b l v, Im m → m.sto m.sel = a :: b :: l → (if a = 0 then none else some (w (b.fmod a))) = some v → 0 ≤ v ∧ v ≤ 57 ∧ (v.natAbs = b.natAbs ∨ v.natAbs < 48) ∧ (a ≤ 0 → v = 0) := fun m a b l v h hl hv => by
    split at hv
    · cases hv
    · rename_i h0
      have ra := h.rg m.sel a (by rw [hl]; simp)
      have rb := h.rg m.sel b (by rw [hl]; simp)
      have p := h.pw m.sel; rw [hl] at p
      have ab := (List.pairwise_cons.1 p).1 b (by simp)
      by_cases ha : a = -1
      · subst ha
        have : b.fmod (-1) = 0 := by
          have : ∀ n < 59, (((n : Nat) : Int) - 1).fmod (-1) = 0 := by decide
          have := this (b+1).toNat (by omega)
          rwa [show (((b+1).toNat : Nat) : Int) - 1 = b by omega] at this
        rw [this, hw _ (by omega) (by omega)] at hv; cases hv
        exact ⟨by omega, by omega, .inr (by decide), fun _ => rfl⟩
      · have hb : b ≠ -1 := fun e => by have := ab e; omega
        have := mod_tab a.toNat (by omega) b.toNat (by omega) (by omega)
        rw [show ((a.toNat : Nat) : Int) = a by omega, show ((b.toNat : Nat) : Int) = b by omega] at this
        rw [hw _ (by omega) (by omega)] at hv; cases hv
        exact ⟨this.1, this.2.1, this.2.2.imp (fun h => by omega) id, fun h => by omega⟩
  have keepla : ∀ {m : Mem} {l}, Im m → (-1 ∈ l → -1 ∈ m.sto m.sel ∨ m.last ≤ 0) → -1 ∈ (m.set m.sel l).sto 27 → m.last ≤ 0 := fun {m l} h hl hs => by
    rw [set_at] at hs; split at hs
    · rename_i h27
      rcases hl hs with q | q
      · exact h.la.2.2 (h27 ▸ q)
      · exact q
    · exact h.la.2.2 hs
  have K : Keep w (fun b a => if a = 0 then none else some (w (b.fmod a))) Im := by
    refine ⟨fun m s h hs => ⟨hs, h.rg, h.pw, h.la, h.ip, h.no⟩, fun m a l h e => ?_, fun m c r h e => ?_, fun m h e => ?_, fun m a l h e => ?_, fun m a b l v h e hv => ?_⟩
    · have p := h.pw m.sel; rw [e] at p
      exact h.put (fun v hv => h.rg m.sel v (by rw [e]; simp [hv])) (List.pairwise_cons.1 p).2 ⟨h.la.1, h.la.2.1⟩
        (keepla h fun hs => .inl (by rw [e]; simp [hs])) (fun _ h => h) fun h1 => ⟨fun hs => (h.no h1).1 m.sel (by rw [e]; simp [hs]), (h.no h1).2⟩
    · have hn := (h.no (by rw [e]; simp)).1
      have hn2 := (h.no (by rw [e]; simp)).2
      have hc := h.ip c (by rw [e]; simp)
      have hi : ins m.sel (c.toNat : Int) (m.sto m.sel) = (c.toNat : Int) :: m.sto m.sel := by unfold ins; rw [if_neg h.sl]
      have hm : ∀ s, -1 ∉ (m.set m.sel (ins m.sel (c.toNat : Int) (m.sto m.sel))).sto s := fun s hs => by
        rw [set_at] at hs; split at hs
        · rw [hi] at hs; rcases List.mem_cons.1 hs with q | q
          · omega
          · exact hn _ q
        · exact hn s hs
      refine h.put (z := if m.sel = 27 then (c.toNat : Int) else m.last) (i' := r) (l := ins m.sel (c.toNat : Int) (m.sto m.sel)) ?_ ?_ ?_ (fun hs => absurd hs (hm 27)) (fun d hd => by rw [e]; simp [hd]) fun _ => ⟨fun hs => ?_, by split <;> omega⟩
      · intro v hv; rw [hi] at hv; rcases List.mem_cons.1 hv with q | q
        · omega
        · exact h.rg _ v q
      · rw [hi]; exact List.pairwise_cons.2 ⟨fun b hb q => absurd (q ▸ hb) (hn _), h.pw _⟩
      · have := h.la; split <;> omega
      · rw [hi] at hs; rcases List.mem_cons.1 hs with q | q
        · omega
        · exact hn _ q
    · have hi : ins m.sel (-1) (m.sto m.sel) = -1 :: m.sto m.sel := by unfold ins; rw [if_neg h.sl]
      have la := h.la
      refine h.put (z := if m.sel = 27 then (-1 : Int) else m.last) (i' := m.inp) (l := ins m.sel (-1) (m.sto m.sel)) ?_ ?_ ?_ (fun hs => ?_) (fun d hd => hd) fun q => absurd e q
      · intro v hv; rw [hi] at hv; rcases List.mem_cons.1 hv with q | q
        · omega
        · exact h.rg _ v q
      · rw [hi]; exact List.pairwise_cons.2 ⟨fun b hb q => by omega, h.pw _⟩
      · split <;> omega
      · split
        · omega
        · rename_i h27
          rw [set_at, if_neg (fun q => h27 q.symm)] at hs; exact la.2.2 hs
    · have p := h.pw m.sel; rw [e] at p
      have la := h.la
      have rg : ∀ v ∈ a :: l, -1 ≤ v ∧ v ≤ 57 := fun v hv => h.rg m.sel v (by rw [e]; exact hv)
      have hp : ∀ b ∈ a :: l, b = -1 → (if m.sel = 27 then m.last else a) ≤ 0 := fun b hb q => by
        split
        · rename_i h27; exact la.2.2 (by rw [← h27, e, ← q]; exact hb)
        · rcases List.mem_cons.1 hb with r | r
          · omega
          · exact (List.pairwise_cons.1 p).1 b r q
      refine h.put (fun v hv => ?_) (List.pairwise_cons.2 ⟨hp, p⟩) ⟨la.1, la.2.1⟩ (keepla h fun hs => ?_) (fun _ h => h) fun h1 => ⟨fun hs => ?_, (h.no h1).2⟩
      · rcases List.mem_cons.1 hv with q | q
        · split at q
          · omega
          · exact q ▸ rg a (by simp)
        · exact rg v q
      · rcases List.mem_cons.1 hs with q | q
        · split at q
          · exact .inr (by omega)
          · exact .inl (by rw [e, q]; simp)
        · exact .inl (by rw [e]; exact q)
      · rcases List.mem_cons.1 hs with q | q
        · split at q
          · exact (h.no h1).2 q.symm
          · exact (h.no h1).1 m.sel (by rw [e, q]; simp)
        · exact (h.no h1).1 m.sel (by rw [e]; exact q)
    · have p := h.pw m.sel; rw [e] at p
      have o := opv m a b l v h e hv
      have hi : ins m.sel v l = v :: l := by unfold ins; rw [if_neg h.sl]
      have pa := List.pairwise_cons.1 p
      rw [hi]
      refine h.put (fun u hu => ?_) (List.pairwise_cons.2 ⟨fun u hu q => ?_, (List.pairwise_cons.1 pa.2).2⟩) ⟨h.la.1, h.la.2.1⟩ (keepla h fun hs => ?_) (fun _ h => h) fun h1 => ⟨fun hs => ?_, (h.no h1).2⟩
      · rcases List.mem_cons.1 hu with q | q
        · omega
        · exact h.rg m.sel u (by rw [e]; simp [q])
      · have := o.2.2.2 (pa.1 u (by simp [hu]) q); omega
      · rcases List.mem_cons.1 hs with q | q
        · omega
        · exact .inl (by rw [e]; simp [q])
      · rcases List.mem_cons.1 hs with q | q
        · omega
        · exact (h.no h1).1 m.sel (by rw [e]; simp [q])
  exact rack_no (A := .mod) rfl hok Im ⟨by decide, (fun s v h => by cases h), (fun s => .nil), ⟨by decide, by decide, fun h => by cases h⟩, by decide, (fun _ => ⟨(fun s h => by cases h), by decide⟩)⟩ (fun _ h => h.sl) (K.st rfl hi hj hok) fun m a b l v h e hv => (opv m a b l v h e hv).2.2.1

end Aheui
#print axioms Aheui.rack_cmp
#print axioms Aheui.rack_div
#print axioms Aheui.rack_mod
