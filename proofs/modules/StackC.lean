import StackB
/-! # 정리 S (3): 가짓수 세기 -/
namespace Aheui

/-- P 를 만족하는 것이 N 가지 이하이다. -/
def Card {α : Type} (P : α → Prop) (N : Nat) : Prop :=
  ∃ f : α → Nat, (∀ a, P a → f a < N) ∧ ∀ a b, P a → P b → f a = f b → a = b

theorem nodup_lt : ∀ (N : Nat) (L : List Nat), L.Nodup → (∀ a ∈ L, a < N) → L.length ≤ N := by
  intro N
  induction N with
  | zero => intro L _ h; cases L with
    | nil => simp
    | cons a l => exact absurd (h a (by simp)) (by omega)
  | succ N ih =>
    intro L hn h
    have h1 := ih (L.erase N) (hn.erase _) (by
      intro a ha
      have h2 := h a (List.mem_of_mem_erase ha)
      have h3 : a ≠ N := by
        intro e; subst e
        exact (List.Nodup.not_mem_erase hn) ha
      omega)
    have := List.length_erase (a := N) (l := L)
    split at this <;> omega

theorem Card.len {α} {P : α → Prop} {N} (h : Card P N) (L : List α) (hn : L.Nodup) (hp : ∀ a ∈ L, P a) : L.length ≤ N := by
  obtain ⟨f, h1, h2⟩ := h
  have := nodup_lt N (L.map f) (by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.1 hn).imp_of_mem ?_
    intro a b ha hb hab e; exact hab (h2 a b (hp a ha) (hp b hb) e)) (by
    intro x hx; obtain ⟨a, ha, e⟩ := List.mem_map.1 hx; subst e; exact h1 a (hp a ha))
  simpa using this

theorem Card.comap {α β} {P : α → Prop} {Q : β → Prop} {N} (h : Card Q N) (g : α → β) (h1 : ∀ a, P a → Q (g a))
    (h2 : ∀ a b, P a → P b → g a = g b → a = b) : Card P N := by
  obtain ⟨f, f1, f2⟩ := h
  exact ⟨fun a => f (g a), fun a ha => f1 _ (h1 a ha), fun a b ha hb e => h2 a b ha hb (f2 _ _ (h1 a ha) (h1 b hb) e)⟩

theorem Card.mono {α} {P : α → Prop} {N M} (h : Card P N) (hm : N ≤ M) : Card P M := by
  obtain ⟨f, f1, f2⟩ := h; exact ⟨f, fun a ha => Nat.lt_of_lt_of_le (f1 a ha) hm, f2⟩

theorem Card.sub {α} {P Q : α → Prop} {N} (h : Card Q N) (hp : ∀ a, P a → Q a) : Card P N := h.comap id hp (fun _ _ _ _ e => e)

theorem Card.prod {α β} {P : α → Prop} {Q : β → Prop} {A B} (h : Card P A) (h' : Card Q B) :
    Card (fun x : α × β => P x.1 ∧ Q x.2) (A * B) := by
  obtain ⟨f, f1, f2⟩ := h; obtain ⟨g, g1, g2⟩ := h'
  refine ⟨fun x => f x.1 * B + g x.2, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    have h1 := f1 a ha; have h2 := g1 b hb
    have : (f a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ h1
    simp only [Nat.add_mul] at this ⊢; omega
  · rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩ ⟨ha', hb'⟩ e
    have h2 := g1 b hb; have h2' := g1 b' hb'
    simp only at e h2 h2'
    have e1 : (f a * B + g b) / B = f a := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2]; rfl
    have e2 : (f a' * B + g b') / B = f a' := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2']; rfl
    have e3 : f a = f a' := by rw [← e1, ← e2, e]
    rw [e3] at e
    have x1 : a = a' := f2 _ _ ha ha' e3
    have x2 : b = b' := g2 _ _ hb hb' (by omega)
    rw [x1, x2]

theorem Card.or {α β} {P : α → Prop} {Q : β → Prop} {A B} (h : Card P A) (h' : Card Q B) :
    Card (fun x : α ⊕ β => match x with | .inl a => P a | .inr b => Q b) (A + B) := by
  obtain ⟨f, f1, f2⟩ := h; obtain ⟨g, g1, g2⟩ := h'
  refine ⟨fun x => match x with | .inl a => f a | .inr b => A + g b, ?_, ?_⟩
  · rintro (a | b) hx
    · have := f1 a hx; simp only; omega
    · have := g1 b hx; simp only; omega
  · rintro (a | b) (a' | b') hx hy e <;> simp only at e hx hy
    · rw [f2 _ _ hx hy e]
    · have := f1 a hx; omega
    · have := f1 a' hy; omega
    · rw [g2 _ _ hx hy (by omega)]

theorem Card.nat (N : Nat) : Card (fun x : Nat => x < N) N := ⟨id, fun _ h => h, fun _ _ _ _ e => e⟩

theorem idx_inj {α} [DecidableEq α] : ∀ (L : List α) (a b : α), a ∈ L → b ∈ L → L.idxOf a = L.idxOf b → a = b := by
  intro L
  induction L with
  | nil => intro a b h; cases h
  | cons c l ih =>
    intro a b ha hb e
    have ea : ∀ x, (c :: l).idxOf x = if c = x then 0 else l.idxOf x + 1 := by
      intro x; rw [List.idxOf_cons]; by_cases h : c = x
      · simp [h]
      · have : (c == x) = false := by simpa using h
        simp [this, h]
    rw [ea, ea] at e
    by_cases h1 : c = a <;> by_cases h2 : c = b
    · rw [← h1, ← h2]
    · rw [if_pos h1, if_neg h2] at e; omega
    · rw [if_neg h1, if_pos h2] at e; omega
    · rw [if_neg h1, if_neg h2] at e
      exact ih a b ((List.mem_cons.1 ha).resolve_left (Ne.symm h1)) ((List.mem_cons.1 hb).resolve_left (Ne.symm h2)) (by omega)

theorem Card.list {α} (L : List α) : Card (fun x => x ∈ L) L.length := by
  classical
  refine ⟨fun x => L.idxOf x, fun a ha => List.idxOf_lt_length_of_mem ha, ?_⟩
  intro a b ha hb e
  exact idx_inj L a b ha hb e

/-- 부호 있는 64비트 정수 -/
def VB (v : Int) : Prop := -9223372036854775808 ≤ v ∧ v < 9223372036854775808

theorem card_vb : Card VB (2^64) := by
  refine (Card.nat (2^64)).comap (fun v => (v + 9223372036854775808).toNat) ?_ ?_
  · intro v h; obtain ⟨h1, h2⟩ := h; simp only; omega
  · intro a b ha hb e; obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb; simp only at e; omega

/-- 두 개 이하의 값 -/
theorem card_u : Card (fun u : List Int => u.length ≤ 2 ∧ ∀ x ∈ u, VB x) (3 * (2^64 * 2^64)) := by
  refine ((Card.nat 3).prod (card_vb.prod card_vb)).comap
    (fun u => (u.length, u.getD 0 0, u.getD 1 0)) ?_ ?_
  · rintro u ⟨h1, h2⟩
    have z : VB 0 := by unfold VB; omega
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
    · exact ⟨by simp, z, z⟩
    · exact ⟨by simp, h2 a (by simp), z⟩
    · exact ⟨by simp, h2 a (by simp), h2 b (by simp)⟩
    · simp at h1
  · rintro u v ⟨h1, _⟩ ⟨h2, _⟩ e
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩ <;> rcases v with _ | ⟨a', _ | ⟨b', _ | ⟨c', v⟩⟩⟩ <;> simp_all

/-! ### 글자의 자리 -/

theorem positions : ∀ src : List Char, ∃ P : List (Nat × Nat), P.length = hangulCount src ∧
    ∀ r c ch, cellAt (rows src) r c = some ch → isHangul ch = true → (r, c) ∈ P := by
  intro src
  induction src with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro r c ch h _
    unfold cellAt rows at h
    cases r with
    | zero => simp at h
    | succ r => simp at h
  | cons a cs ih =>
    obtain ⟨P, h1, h2⟩ := ih
    by_cases hn : a = '\n'
    · refine ⟨P.map fun x => (x.1+1, x.2), ?_, ?_⟩
      · subst hn; simp [h1, hangulCount, isHangul]
      · intro r c ch h hh
        unfold rows at h; rw [if_pos hn] at h
        cases r with
        | zero => simp [cellAt] at h
        | succ r =>
          exact List.mem_map.2 ⟨(r, c), h2 r c ch (by simpa [cellAt] using h) hh, rfl⟩
    · have hrow : ∃ l ls, rows (a :: cs) = (a :: l) :: ls ∧ ∀ r c, cellAt (rows cs) r c = cellAt (l :: ls) r c := by
        cases e : rows cs with
        | nil =>
          exfalso
          cases cs with
          | nil => simp [rows] at e
          | cons b t =>
            unfold rows at e; split at e
            · cases e
            · split at e <;> cases e
        | cons l ls => exact ⟨l, ls, by conv => lhs; unfold rows
                                        rw [if_neg hn, e], fun _ _ => rfl⟩
      obtain ⟨l, ls, e1, e2⟩ := hrow
      let f : Nat × Nat → Nat × Nat := fun x => if x.1 = 0 then (0, x.2+1) else x
      have mem : ∀ r c ch, cellAt (rows (a :: cs)) r c = some ch → isHangul ch = true →
          (r = 0 ∧ c = 0 ∧ ch = a) ∨ (r, c) ∈ P.map f := by
        intro r c ch h hh
        rw [e1] at h
        cases r with
        | zero =>
          cases c with
          | zero => simp [cellAt] at h; exact .inl ⟨rfl, rfl, h.symm⟩
          | succ c =>
            right
            refine List.mem_map.2 ⟨(0, c), h2 0 c ch ?_ hh, by simp [f]⟩
            rw [e2]; simpa [cellAt] using h
        | succ r =>
          right
          refine List.mem_map.2 ⟨(r+1, c), h2 (r+1) c ch ?_ hh, by simp [f]⟩
          rw [e2]; simpa [cellAt] using h
      by_cases hh : isHangul a = true
      · refine ⟨(0, 0) :: P.map f, by simp [h1, hangulCount, hh], ?_⟩
        intro r c ch h hc
        rcases mem r c ch h hc with ⟨x, y, _⟩ | x
        · subst x; subst y; simp
        · exact List.mem_cons_of_mem _ x
      · refine ⟨P.map f, by simp [h1, hangulCount, hh], ?_⟩
        intro r c ch h hc
        rcases mem r c ch h hc with ⟨_, _, y⟩ | x
        · subst y; exact absurd hc hh
        · exact x

/-- 명령이 있는 칸에 선 제어 상태 -/
def LK (g : List (List Char)) (k : Ctl) : Prop := fetch g k ≠ .nop ∧ k.s ≤ 2
/-- 명령을 막 마친 제어 상태 -/
def AK (g : List (List Char)) (k : Ctl) : Prop := ∃ k0 f, LK g k0 ∧ k = next g k0 f

theorem card_dir : Card (fun _ : Dir => True) 4 := by
  refine ⟨fun d => match d with | .right => 0 | .down => 1 | .left => 2 | .up => 3, ?_, ?_⟩
  · intro d _; cases d <;> decide
  · intro a b _ _ e; cases a <;> cases b <;> first | rfl | (simp at e)

theorem card_lk (src : List Char) : Card (LK (rows src)) (hangulCount src * (4 * 3)) := by
  obtain ⟨P, h1, h2⟩ := positions src
  rw [← h1]
  refine ((Card.list P).prod (card_dir.prod (Card.nat 3))).comap (fun k => ((k.r, k.c), k.d, k.s)) ?_ ?_
  · rintro k ⟨a, b⟩
    refine ⟨?_, trivial, by simp only; omega⟩
    unfold fetch at a
    cases e : cellAt (rows src) k.r k.c with
    | none => rw [e] at a; exact absurd rfl a
    | some ch => rw [e] at a; exact h2 _ _ ch e (isHangul_of_op a)
  · rintro ⟨r, c, d, s⟩ ⟨r', c', d', s'⟩ _ _ e; simp at e ⊢; exact ⟨e.1.1, e.1.2, e.2.1, e.2.2⟩

theorem card_bool : Card (fun _ : Bool => True) 2 := by
  refine ⟨fun b => if b then 1 else 0, ?_, ?_⟩
  · intro b _; cases b <;> decide
  · intro a b _ _ e; cases a <;> cases b <;> simp_all

theorem card_ak (src : List Char) : Card (AK (rows src)) (hangulCount src * (4 * 3) * 2) := by
  classical
  have h : Card (fun x : Ctl × Bool => LK (rows src) x.1 ∧ (fun _ : Bool => True) x.2) (hangulCount src * (4 * 3) * 2) :=
    (card_lk src).prod card_bool
  let F : Ctl → Ctl × Bool := fun k => if hk : AK (rows src) k then (hk.choose, hk.choose_spec.choose) else (k, true)
  have hF : ∀ k, AK (rows src) k → LK (rows src) (F k).1 ∧ k = next (rows src) (F k).1 (F k).2 := by
    intro k hk; simp only [F, dif_pos hk]; exact hk.choose_spec.choose_spec
  refine h.comap F (fun k hk => ⟨(hF k hk).1, trivial⟩) ?_
  intro a b ha hb e
  rw [(hF a ha).2, (hF b hb).2, e]

/-- 제어 상태 둘을 합친 것 -/
def KK (g : List (List Char)) (k : Ctl) : Prop := LK g k ∨ AK g k

theorem card_kk (src : List Char) : Card (KK (rows src)) (hangulCount src * 36) := by
  classical
  have h := (card_lk src).or (card_ak src)
  refine (h.mono (M := hangulCount src * 36) (by omega)).comap (fun k => if LK (rows src) k then .inl k else .inr k) ?_ ?_
  · intro k hk
    by_cases h : LK (rows src) k
    · simp only [if_pos h]; exact h
    · simp only [if_neg h]; exact hk.resolve_left h
  · intro a b _ _ e
    by_cases h1 : LK (rows src) a <;> by_cases h2 : LK (rows src) b <;> simp [h1, h2] at e <;> exact e

/-- 겉상태 -/
def MK (g : List (List Char)) (t : Nat) (q : Md) : Prop := KK g q.k ∧ (q.s = 0 ∨ q.s = t) ∧ VB q.p

theorem card_mk (src : List Char) (t : Nat) : Card (MK (rows src) t) (hangulCount src * 36 * (2 * 2^64)) := by
  refine ((card_kk src).prod ((Card.list [0, t]).prod card_vb)).comap (fun q => (q.k, q.s, q.p)) ?_ ?_
  · rintro q ⟨a, b, c⟩; exact ⟨a, by simpa using b, c⟩
  · rintro ⟨k, s, p⟩ ⟨k', s', p'⟩ _ _ e; simp at e ⊢; exact e

end Aheui
