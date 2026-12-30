import Line
/-! # 줄의 모양은 유한하다
  한 줄 위에서 처음 만나는 글자는 다음 네 가지만으로 정해진다.
  떠난 칸과 홀짝이 같은 글자들의 순서 `E`, 다른 글자들의 순서 `O`, 앞으로 넘을 때 홀짝이 그대로인가 `pf`, 뒤로 넘을 때 그대로인가 `pb`.
  한 칸 걸음에서는 모든 글자가 `E` 에 있고 `pf = pb = true` 이다. -/
namespace Aheui

structure Shape where
  E : List Nat
  O : List Nat
  pf : Bool
  pb : Bool

/-- 목록에서 x 바로 뒤의 것 -/
def aft (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: t => if y = x then t.head? else aft x t

/-- 다음에 만나는 글자. 넘은 뒤에는 `E` 나 `O` 의 처음부터 본다. -/
def Shape.nxt (S : Shape) (f : Bool) (x : Nat) : Option Nat :=
  let E := if f then S.E else S.E.reverse
  let O := if f then S.O else S.O.reverse
  let p := if f then S.pf else S.pb
  if x ∈ E then (aft x E).or (if p then E.head? else O.head?) else (aft x O).or (if p then E.head? else O.head?)

theorem aft_none {R : Nat → Nat → Prop} (x : Nat) : ∀ {l : List Nat}, l.Pairwise R → (∀ r ∈ l, ¬ R x r) → aft x l = none := by
  intro l; induction l with
  | nil => intro _ _; rfl
  | cons y t ih =>
    intro h n
    have h := List.pairwise_cons.1 h
    unfold aft
    split
    · rename_i e; subst e
      cases t with
      | nil => rfl
      | cons z t => exact absurd (h.1 z (List.mem_cons_self ..)) (n z (by simp))
    · exact ih h.2 fun r hr => n r (List.mem_cons_of_mem _ hr)

theorem aft_some {R : Nat → Nat → Prop} (as : ∀ a b, R a b → ¬ R b a) {x q : Nat} : ∀ {l : List Nat}, l.Pairwise R → x ∈ l → q ∈ l → R x q →
    (∀ r ∈ l, R x r → r = q ∨ R q r) → aft x l = some q := by
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons y t ih =>
    intro h hx hq hr m
    have h := List.pairwise_cons.1 h
    unfold aft
    split
    · rename_i e; subst e
      cases t with
      | nil =>
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hr (as _ _ hr)
        · cases hq
      | cons z t =>
        simp only [List.head?_cons, Option.some.injEq]
        rcases List.mem_cons.1 hq with rfl | hq
        · exact absurd hr (as _ _ hr)
        · rcases m z (by simp) (h.1 z (List.mem_cons_self ..)) with e | e
          · exact e
          · rcases List.mem_cons.1 hq with e' | hq
            · exact e'.symm
            · exact absurd e (as _ _ ((List.pairwise_cons.1 h.2).1 q hq))
    · rename_i e
      have ht : x ∈ t := by
        rcases List.mem_cons.1 hx with e' | hx
        · exact absurd e'.symm e
        · exact hx
      refine ih h.2 ht ?_ hr fun r hr => m r (List.mem_cons_of_mem _ hr)
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd hr (as _ _ (h.1 x ht))
      · exact hq

theorem head_min {R : Nat → Nat → Prop} (as : ∀ a b, R a b → ¬ R b a) {q : Nat} {l : List Nat} (h : l.Pairwise R) (hq : q ∈ l)
    (m : ∀ r ∈ l, r = q ∨ R q r) : l.head? = some q := by
  cases l with
  | nil => cases hq
  | cons z t =>
    rcases m z (List.mem_cons_self ..) with e | e
    · exact congrArg some e
    · rcases List.mem_cons.1 hq with e' | hq
      · exact congrArg some e'.symm
      · exact absurd e (as _ _ ((List.pairwise_cons.1 h).1 q hq))

/-- 줄 위의 자리에 적힌 글자 번호. 같은 번호는 한 자리에만 있다. -/
structure Names (L : Ln) (C : Nat → Prop) (I : Nat → Option Nat) : Prop where
  cell : ∀ p x, I p = some x → C p
  one : ∀ p q x, I p = some x → I q = some x → p = q
  lt : ∀ p x, I p = some x → x < 5

/-- 번호가 적힌 자리들 가운데 홀짝이 e 와 같은(또는 다른) 것을 앞에서부터 -/
def pick (L : Ln) (I : Nat → Option Nat) (s e : Nat) (b : Bool) : List Nat :=
  (List.range L.B).filterMap fun p => if (p % s == e % s) = b then I p else none

def shapeOf (L : Ln) (I : Nat → Option Nat) (s e : Nat) : Shape :=
  ⟨pick L I s e true, pick L I s e false, L.lo % s == e % s, L.hi % s == e % s⟩

/-- 앞쪽 -/
def Bef (I : Nat → Option Nat) (a b : Nat) : Prop := ∃ p q, I p = some a ∧ I q = some b ∧ p < q

theorem Bef.as {L C I} (N : Names L C I) (a b) (h : Bef I a b) : ¬ Bef I b a := by
  obtain ⟨p, q, h1, h2, h3⟩ := h
  rintro ⟨q', p', h1', h2', h3'⟩
  have := N.one _ _ _ h1 h2'; have := N.one _ _ _ h2 h1'; omega

theorem pick_pw (L I s e b) : (pick L I s e b).Pairwise (Bef I) := by
  unfold pick
  rw [List.pairwise_filterMap]
  refine List.pairwise_lt_range.imp fun {p q} h a ha b' hb => ?_
  split at ha
  · split at hb
    · exact ⟨p, q, ha, hb, h⟩
    · cases hb
  · cases ha

theorem mem_pick {L C I s e b x} (hL : L.In C) (N : Names L C I) : x ∈ pick L I s e b ↔ ∃ p, I p = some x ∧ (p % s == e % s) = b := by
  unfold pick
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, _, h⟩
    split at h
    · exact ⟨p, h, by assumption⟩
    · cases h
  · rintro ⟨p, h, hb⟩
    exact ⟨p, List.mem_range.2 (hL.top p (N.cell p x h)), by rw [if_pos hb]; exact h⟩

/-- **줄의 모양이 다음 글자를 정한다.** -/
theorem shape_nxt {L C I s e p q x y f} (hL : L.In C) (N : Names L C I) (hs : s = 1 ∨ s = 2) (hx : I p = some x) (hy : I q = some y)
    (h : Hit L C s f p q) : (shapeOf L I s e).nxt f x = some y := by
  -- 두 방향을 한꺼번에: R 은 나아가는 순서, w 는 넘은 뒤의 자리
  have main : ∀ (R : Nat → Nat → Prop) (l : Bool → List Nat) (w : Nat), (∀ a b, R a b → ¬ R b a) → (∀ b, (l b).Pairwise R) →
      (∀ b z, z ∈ l b ↔ ∃ p, I p = some z ∧ (p % s == e % s) = b) →
      ((R x y ∧ q % s = p % s ∧ ∀ r z, I r = some z → R x z → r % s = p % s → z = y ∨ R y z) ∨
       ((∀ r z, I r = some z → R x z → r % s ≠ p % s) ∧ q % s = w % s ∧ ∀ r z, I r = some z → r % s = w % s → z = y ∨ R y z)) →
      (if x ∈ l true then (aft x (l true)).or (if w % s == e % s then (l true).head? else (l false).head?)
        else (aft x (l false)).or (if w % s == e % s then (l true).head? else (l false).head?)) = some y := by
    intro R l w as pw mem h
    -- 홀짝이 같으면 같은 목록에 있다
    have cls : ∀ {a b : Nat} {c : Bool}, (a % s == e % s) = c → (b % s == e % s) = c → a % s = b % s := by
      intro a b c h1 h2
      cases c with
      | true => rw [beq_iff_eq] at h1 h2; omega
      | false => rw [beq_eq_false_iff_ne] at h1 h2; rcases hs with rfl | rfl <;> omega
    have hxl : x ∈ l (p % s == e % s) := (mem _ _).2 ⟨p, hx, rfl⟩
    have hif : ∀ T : Option Nat, (if x ∈ l true then (aft x (l true)).or T else (aft x (l false)).or T) = (aft x (l (p % s == e % s))).or T := by
      intro T
      split
      · rename_i hm
        obtain ⟨p', hp', hb⟩ := (mem _ _).1 hm
        rw [N.one _ _ _ hx hp', hb]
      · rename_i hm
        cases hb : p % s == e % s with
        | true => rw [hb] at hxl; exact absurd hxl hm
        | false => rfl
    rw [hif]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [aft_some as (pw _) hxl ((mem _ _).2 ⟨q, hy, by rw [h2]⟩) h1 (fun z hz hR => by
        obtain ⟨r, hr, hb⟩ := (mem _ _).1 hz
        exact h3 r z hr hR (cls hb rfl))]
      rfl
    · rw [aft_none x (pw _) (fun z hz hR => by
        obtain ⟨r, hr, hb⟩ := (mem _ _).1 hz
        exact h1 r z hr hR (cls hb rfl))]
      have hh : (l (w % s == e % s)).head? = some y := head_min as (pw _) ((mem _ _).2 ⟨q, hy, by rw [h2]⟩) (fun z hz => by
        obtain ⟨r, hr, hb⟩ := (mem _ _).1 hz
        exact h3 r z hr (cls hb rfl))
      cases hw : w % s == e % s <;> rw [hw] at hh <;> simpa using hh
  cases f with
  | true =>
    refine main (Bef I) (pick L I s e) L.lo (Bef.as N) (pick_pw L I s e) (fun b z => mem_pick hL N) ?_
    have to : ∀ {r z}, I r = some z → q ≤ r → z = y ∨ Bef I y z := fun {r z} hr hq => by
      rcases Nat.lt_or_eq_of_le hq with g | g
      · exact .inr ⟨q, r, hy, hr, g⟩
      · subst g; rw [hy] at hr; exact .inl (Option.some.inj hr).symm
    have fro : ∀ {r z}, I r = some z → Bef I x z → p < r := fun {r z} hr ⟨a, b, h1, h2, h3⟩ => by
      rw [N.one _ _ _ hx h1, N.one _ _ _ hr h2]; exact h3
    rcases hit_fst hL hs h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨⟨p, q, hx, hy, h1⟩, h2, fun r z hr hR hm => to hr (h3 r (N.cell _ _ hr) (fro hr hR) hm)⟩
    · exact .inr ⟨fun r z hr hR => h1 r (N.cell _ _ hr) (fro hr hR), h2, fun r z hr hm => to hr (h3 r (N.cell _ _ hr) hm)⟩
  | false =>
    have M := main (fun a b => Bef I b a) (fun b => (pick L I s e b).reverse) L.hi (fun a b h => Bef.as N b a h)
      (fun b => List.pairwise_reverse.2 (pick_pw L I s e b)) (fun b z => by rw [List.mem_reverse]; exact mem_pick hL N)
    refine M ?_
    have to : ∀ {r z}, I r = some z → r ≤ q → z = y ∨ Bef I z y := fun {r z} hr hq => by
      rcases Nat.lt_or_eq_of_le hq with g | g
      · exact .inr ⟨r, q, hr, hy, g⟩
      · subst g; rw [hy] at hr; exact .inl (Option.some.inj hr).symm
    have fro : ∀ {r z}, I r = some z → Bef I z x → r < p := fun {r z} hr ⟨a, b, h1, h2, h3⟩ => by
      rw [N.one _ _ _ hx h2, N.one _ _ _ hr h1]; exact h3
    rcases hit_lst hL hs h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨⟨q, p, hy, hx, h1⟩, h2, fun r z hr hR hm => to hr (h3 r (N.cell _ _ hr) (fro hr hR) hm)⟩
    · exact .inr ⟨fun r z hr hR => h1 r (N.cell _ _ hr) (fro hr hR), h2, fun r z hr hm => to hr (h3 r (N.cell _ _ hr) hm)⟩

/-! ### 모양의 성질 -/

/-- 번호 다섯 개가 겹치지 않게 놓인 모양 -/
structure Shape.Ok (S : Shape) : Prop where
  nd : (S.E ++ S.O).Nodup
  lt : ∀ x ∈ S.E ++ S.O, x < 5

/-- 거꾸로 본 모양 -/
def Shape.flip (S : Shape) : Shape := ⟨S.E.reverse, S.O.reverse, S.pb, S.pf⟩

theorem flip_nxt (S : Shape) (f x) : S.flip.nxt f x = S.nxt (!f) x := by
  cases f <;> simp [Shape.nxt, Shape.flip]

theorem Shape.Ok.flip {S : Shape} (h : S.Ok) : S.flip.Ok := by
  refine ⟨?_, fun x hx => h.lt x (by simpa [Shape.flip] using hx)⟩
  have := h.nd
  simp only [Shape.flip, List.nodup_append, List.mem_reverse] at this ⊢
  have rv : ∀ {l : List Nat}, l.Nodup → l.reverse.Nodup := fun h => List.pairwise_reverse.2 (h.imp fun h => h.symm)
  exact ⟨rv this.1, rv this.2.1, this.2.2⟩

theorem shape_ok {L C I s e} (hL : L.In C) (N : Names L C I) : (shapeOf L I s e).Ok := by
  have nd : ∀ b, (pick L I s e b).Nodup := fun b => (pick_pw L I s e b).imp fun {a b} h e => by
    subst e; exact Bef.as N _ _ h h
  refine ⟨List.nodup_append.2 ⟨nd true, nd false, fun a ha b hb e => ?_⟩, fun x hx => ?_⟩
  · subst e
    obtain ⟨p, h1, h2⟩ := (mem_pick hL N).1 ha
    obtain ⟨q, h3, h4⟩ := (mem_pick hL N).1 hb
    rw [N.one _ _ _ h1 h3, h4] at h2; cases h2
  · rcases List.mem_append.1 hx with h | h <;> obtain ⟨p, h1, _⟩ := (mem_pick hL N).1 h <;> exact N.lt p x h1

/-! ### 모양을 모두 훑기 -/

/-- `av` 의 번호를 겹치지 않게 늘어놓는 모든 방법에 P 를 확인한다 (n 은 늘어놓을 수 있는 최대 개수) -/
def allArr (P : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, l => P l
  | n+1, av, l => P l && av.all fun x => allArr P n (av.erase x) (x :: l)

theorem allArr_spec {P : List Nat → Bool} : ∀ (n : Nat) (av l m : List Nat), allArr P n av l = true → m.Nodup → (∀ x ∈ m, x ∈ av) → av.length ≤ n →
    P (m.reverse ++ l) = true := by
  intro n; induction n with
  | zero =>
    intro av l m h _ hm hl
    cases m with
    | nil => exact h
    | cons x m => have := List.length_pos_of_mem (hm x (List.mem_cons_self ..)); omega
  | succ n ih =>
    intro av l m h nd hm hl
    unfold allArr at h
    rw [Bool.and_eq_true] at h
    cases m with
    | nil => exact h.1
    | cons x m =>
      have nd := List.nodup_cons.1 nd
      have := ih (av.erase x) (x :: l) m (List.all_eq_true.1 h.2 x (hm x (List.mem_cons_self ..))) nd.2
        (fun y hy => (List.mem_erase_of_ne (fun e : y = x => nd.1 (by rw [← e]; exact hy))).2 (hm y (List.mem_cons_of_mem _ hy)))
        (by rw [List.length_erase_of_mem (hm x (List.mem_cons_self ..))]; omega)
      simpa using this

/-- 칸 c 가 `E` 에 있는 모든 모양에 P 를 확인한다 -/
def allShapes (c : Nat) (P : Shape → Bool) : Bool :=
  allArr (fun l => (List.range (l.length + 1)).all fun i => !(l.take i).contains c ||
    (P ⟨l.take i, l.drop i, true, true⟩ && P ⟨l.take i, l.drop i, true, false⟩ && P ⟨l.take i, l.drop i, false, true⟩ && P ⟨l.take i, l.drop i, false, false⟩)) 5 [0, 1, 2, 3, 4] []

/-- **빠지는 모양은 없다.** -/
theorem all_shapes {c P} (h : allShapes c P = true) {S : Shape} (hS : S.Ok) (hc : c ∈ S.E) : P S = true := by
  have sub : ∀ x ∈ (S.E ++ S.O).reverse, x ∈ [0, 1, 2, 3, 4] := fun x hx => by
    have := hS.lt x (List.mem_reverse.1 hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have nd : (S.E ++ S.O).reverse.Nodup := List.pairwise_reverse.2 (hS.nd.imp fun h => h.symm)
  have := allArr_spec 5 _ [] _ h nd sub (Nat.le_refl 5)
  simp only [List.reverse_reverse, List.append_nil] at this
  have := List.all_eq_true.1 this S.E.length (List.mem_range.2 (by simp; omega))
  simp only [List.take_left', List.drop_left'] at this
  have hc' : S.E.contains c = true := by simpa using hc
  rw [hc'] at this
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨E, O, a, b⟩ := S
  cases a <;> cases b <;> first | exact this.1.1.1 | exact this.1.1.2 | exact this.1.2 | exact this.2

end Aheui
#print axioms Aheui.shape_nxt
#print axioms Aheui.all_shapes
