import Lower
/-! # 한 줄 위의 움직임
  방향이 정해지지 않은 모음과 빈칸은 가로세로와 걸음 크기를 바꾸지 않는다. 그래서 움직임은 한 줄(가로줄이나 세로줄)을 벗어나지 않는다.
  줄은 세 수로 적는다: 앞으로 가다 넘는 자리 `B`, 앞으로 넘으면 돌아오는 자리 `lo`, 뒤로 넘으면 돌아오는 자리 `hi`. -/
namespace Aheui

structure Ln where
  B : Nat
  lo : Nat
  hi : Nat

/-- 줄 위의 한 걸음. `f = true` 이면 앞(오른쪽, 아래)으로 간다. -/
def Ln.go (L : Ln) (s : Nat) (f : Bool) (p : Nat) : Nat :=
  if f then (if L.B ≤ p + s then L.lo else p + s) else (if p < s then L.hi else p - s)

/-- 자리 p 에서 떠나 빈칸만 지나 처음 만나는 글자가 q 에 있다 -/
inductive Hit (L : Ln) (C : Nat → Prop) (s : Nat) (f : Bool) : Nat → Nat → Prop where
  | here {p} : C (L.go s f p) → Hit L C s f p (L.go s f p)
  | more {p q} : ¬ C (L.go s f p) → Hit L C s f (L.go s f p) q → Hit L C s f p q

/-- 글자가 있는 자리는 모두 줄 안에 있다 -/
structure Ln.In (L : Ln) (C : Nat → Prop) : Prop where
  lo : ∀ p, C p → L.lo ≤ p
  hi : ∀ p, C p → p ≤ L.hi
  top : ∀ p, C p → p < L.B

/-- 앞으로 갈 때 처음 만나는 글자: 같은 홀짝의 바로 다음 글자이고, 그런 글자가 없으면 `lo` 와 홀짝이 같은 첫 글자 -/
def Fst (L : Ln) (C : Nat → Prop) (s p q : Nat) : Prop :=
  (p < q ∧ q % s = p % s ∧ ∀ r, C r → p < r → r % s = p % s → q ≤ r) ∨
  ((∀ r, C r → p < r → r % s ≠ p % s) ∧ q % s = L.lo % s ∧ ∀ r, C r → r % s = L.lo % s → q ≤ r)

/-- 뒤로 갈 때 처음 만나는 글자 -/
def Lst (L : Ln) (C : Nat → Prop) (s p q : Nat) : Prop :=
  (q < p ∧ q % s = p % s ∧ ∀ r, C r → r < p → r % s = p % s → r ≤ q) ∨
  ((∀ r, C r → r < p → r % s ≠ p % s) ∧ q % s = L.hi % s ∧ ∀ r, C r → r % s = L.hi % s → r ≤ q)

theorem Hit.cell {L C s f p q} (h : Hit L C s f p q) : C q := by
  induction h with
  | here h => exact h
  | more _ _ ih => exact ih

theorem hit_fst {L C s p q} (hL : L.In C) (hs : s = 1 ∨ s = 2) (h : Hit L C s true p q) : Fst L C s p q := by
  induction h with
  | @here p h =>
    unfold Ln.go at h ⊢
    simp only [if_true] at h ⊢
    split
    · rename_i hb
      refine .inr ⟨fun r hr h1 h2 => ?_, rfl, fun r hr _ => hL.lo r hr⟩
      have := hL.top r hr
      rcases hs with rfl | rfl <;> omega
    · refine .inl ⟨by rcases hs with rfl | rfl <;> omega, by simp, fun r hr h1 h2 => ?_⟩
      rcases hs with rfl | rfl <;> omega
  | @more p q h1 h2 ih =>
    have hq := h2.cell
    unfold Ln.go at h1 ih
    simp only [if_true] at h1 ih
    split at ih
    · rename_i hb
      rw [if_pos hb] at h1
      have hn : ∀ r, C r → p < r → r % s ≠ p % s := by
        intro r hr a b
        have := hL.top r hr
        rcases hs with rfl | rfl <;> omega
      refine .inr ⟨hn, ?_⟩
      rcases ih with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · refine ⟨b, fun r hr e => ?_⟩
        have := hL.lo r hr
        rcases Nat.lt_or_eq_of_le this with g | g
        · exact c r hr g e
        · exact absurd (g ▸ hr) h1
      · exact ⟨b, c⟩
    · rename_i hb
      rw [if_neg hb] at h1
      have key : ∀ r, C r → p < r → r % s = p % s → p + s < r := by
        intro r hr a b
        have : r ≠ p + s := fun e => h1 (e ▸ hr)
        rcases hs with rfl | rfl <;> omega
      rcases ih with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · refine .inl ⟨by omega, by rw [b]; simp, fun r hr x y => c r hr (key r hr x y) (by rw [y]; simp)⟩
      · refine .inr ⟨fun r hr x y => a r hr (key r hr x y) (by rw [y]; simp), b, c⟩

theorem hit_lst {L C s p q} (hL : L.In C) (hs : s = 1 ∨ s = 2) (h : Hit L C s false p q) : Lst L C s p q := by
  induction h with
  | @here p h =>
    unfold Ln.go at h ⊢
    simp only [Bool.false_eq_true, if_false] at h ⊢
    split
    · rename_i hb
      refine .inr ⟨fun r hr h1 h2 => ?_, rfl, fun r hr _ => hL.hi r hr⟩
      rcases hs with rfl | rfl <;> omega
    · refine .inl ⟨by rcases hs with rfl | rfl <;> omega, by rcases hs with rfl | rfl <;> omega, fun r hr h1 h2 => ?_⟩
      rcases hs with rfl | rfl <;> omega
  | @more p q h1 h2 ih =>
    unfold Ln.go at h1 ih
    simp only [Bool.false_eq_true, if_false] at h1 ih
    split at ih
    · rename_i hb
      rw [if_pos hb] at h1
      refine .inr ⟨fun r hr a b => by rcases hs with rfl | rfl <;> omega, ?_⟩
      rcases ih with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · refine ⟨b, fun r hr e => ?_⟩
        have := hL.hi r hr
        rcases Nat.lt_or_eq_of_le this with g | g
        · exact c r hr g e
        · exact absurd (g ▸ hr) h1
      · exact ⟨b, c⟩
    · rename_i hb
      rw [if_neg hb] at h1
      have par : (p - s) % s = p % s := by rcases hs with rfl | rfl <;> omega
      have key : ∀ r, C r → r < p → r % s = p % s → r < p - s := by
        intro r hr a b
        have : r ≠ p - s := fun e => h1 (e ▸ hr)
        rcases hs with rfl | rfl <;> omega
      rcases ih with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact .inl ⟨by omega, by rw [b, par], fun r hr x y => c r hr (key r hr x y) (by rw [y, par])⟩
      · exact .inr ⟨fun r hr x y => a r hr (key r hr x y) (by rw [y, par]), b, c⟩

/-- 처음 만나는 글자는 하나뿐이다 -/
theorem Fst.uniq {L C s p q q'} (h : Fst L C s p q) (h' : Fst L C s p q') (c : C q) (c' : C q') : q = q' := by
  rcases h with ⟨a, b, m⟩ | ⟨a, b, m⟩ <;> rcases h' with ⟨a', b', m'⟩ | ⟨a', b', m'⟩
  · exact Nat.le_antisymm (m _ c' a' b') (m' _ c a b)
  · exact absurd b (a' _ c a)
  · exact absurd b' (a _ c' a')
  · exact Nat.le_antisymm (m _ c' b') (m' _ c b)

theorem Lst.uniq {L C s p q q'} (h : Lst L C s p q) (h' : Lst L C s p q') (c : C q) (c' : C q') : q = q' := by
  rcases h with ⟨a, b, m⟩ | ⟨a, b, m⟩ <;> rcases h' with ⟨a', b', m'⟩ | ⟨a', b', m'⟩
  · exact Nat.le_antisymm (m' _ c a b) (m _ c' a' b')
  · exact absurd b (a' _ c a)
  · exact absurd b' (a _ c' a')
  · exact Nat.le_antisymm (m' _ c b) (m _ c' b')

/-! ### 격자의 줄 -/

/-- 세로로 가는 방향인가 -/
def Dir.vert : Dir → Bool | .up => true | .down => true | _ => false
/-- 자리 번호가 커지는 방향인가 -/
def Dir.fw : Dir → Bool | .right => true | .down => true | _ => false

/-- (r, c) 에 한글이 있다 -/
def Hg (g : List (List Char)) (r c : Nat) : Prop := ∃ ch, cellAt g r c = some ch ∧ isHangul ch = true

/-- v 이면 o 번째 세로줄, 아니면 o 번째 가로줄 -/
def lineOf (g : List (List Char)) (v : Bool) (o : Nat) : Ln :=
  if v then ⟨g.length, g.findIdx (fun l => decide (o < l.length)), g.length - 1 - g.reverse.findIdx (fun l => decide (o < l.length))⟩
  else ⟨g.foldl (fun m l => max m l.length) 0 + 1, 0, (g.getD o []).length - 1⟩

/-- 그 줄에서 한글이 있는 자리 -/
def onLine (g : List (List Char)) (v : Bool) (o p : Nat) : Prop := if v then Hg g p o else Hg g o p

theorem hg_len {g r c} (h : Hg g r c) : ∃ l, g[r]? = some l ∧ c < l.length := by
  obtain ⟨ch, h, _⟩ := h
  unfold cellAt at h
  split at h
  · cases h
  · rename_i l e
    exact ⟨l, e, (List.getElem?_eq_some_iff.1 h).1⟩

theorem line_in (g v o) : (lineOf g v o).In (onLine g v o) := by
  cases v with
  | false =>
    have key : ∀ p, onLine g false o p → p < (g.getD o []).length ∧ (g.getD o []).length ≤ g.foldl (fun m l => max m l.length) 0 := by
      intro p h
      obtain ⟨l, e, hl⟩ := hg_len (show Hg g o p from h)
      have e2 : g.getD o [] = l := by simp [List.getD, e]
      rw [e2]
      refine ⟨hl, ?_⟩
      have mono : ∀ (L : List (List Char)) (a : Nat), a ≤ L.foldl (fun m l => max m l.length) a := by
        intro L; induction L with
        | nil => intro a; exact Nat.le_refl _
        | cons x L ih => intro a; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
      have all : ∀ (L : List (List Char)) (a : Nat), l ∈ L → l.length ≤ L.foldl (fun m l => max m l.length) a := by
        intro L; induction L with
        | nil => intro a h; cases h
        | cons x L ih =>
          intro a h
          rcases List.mem_cons.1 h with rfl | h
          · exact Nat.le_trans (Nat.le_max_right _ _) (mono L _)
          · exact ih _ h
      exact all g 0 (List.mem_of_getElem? e)
    refine ⟨fun p _ => Nat.zero_le _, fun p h => ?_, fun p h => ?_⟩ <;> have := key p h <;> simp only [lineOf, Bool.false_eq_true, if_false] <;> omega
  | true =>
    have key : ∀ p, onLine g true o p → ∃ l, g[p]? = some l ∧ o < l.length := fun p h => hg_len (show Hg g p o from h)
    refine ⟨fun p h => ?_, fun p h => ?_, fun p h => ?_⟩ <;> obtain ⟨l, e, hl⟩ := key p h <;> obtain ⟨hp, e'⟩ := List.getElem?_eq_some_iff.1 e <;>
      simp only [lineOf, if_true]
    · refine Nat.le_of_not_lt fun h => ?_
      have := List.not_of_lt_findIdx h
      simp [e', hl] at this
    · have hr : g.reverse.findIdx (fun l => decide (o < l.length)) ≤ g.length - 1 - p := by
        refine Nat.le_of_not_lt fun h => ?_
        have := List.not_of_lt_findIdx h
        rw [List.getElem_reverse] at this
        simp only [show g.length - 1 - (g.length - 1 - p) = p by omega, e', decide_eq_false_iff_not] at this
        simp [hl] at this
      omega
    · exact hp

/-- `advance` 는 줄 위의 한 걸음이다 -/
theorem adv_go (g r c d s) : advance g r c d s =
    if d.vert then ((lineOf g true c).go s d.fw r, c) else (r, (lineOf g false r).go s d.fw c) := by
  cases d <;> simp only [advance, Dir.vert, Dir.fw, lineOf, Ln.go, Bool.false_eq_true, if_false, if_true]
  · congr 1

/-- k 의 칸에 한글이 없다 -/
def Blank (g : List (List Char)) (k : Ctl) : Prop := ¬ Hg g k.r k.c

/-- k 에 온 뒤 빈칸을 지나 처음 만나는 한글이 k' 이다 -/
inductive Land (g : List (List Char)) : Ctl → Ctl → Prop where
  | here {k} : ¬ Blank g k → Land g k k
  | more {k k'} : Blank g k → Land g (next g k true) k' → Land g k k'

theorem blank_fetch {g k} (h : Blank g k) : fetch g k = .nop := by
  unfold fetch
  split
  · rfl
  · rename_i ch e
    unfold opOf
    split
    · rename_i hh; exact absurd ⟨ch, e, hh⟩ h
    · rfl

theorem blank_next {g k} (h : Blank g k) : next g k true = ⟨(advance g k.r k.c k.d k.s).1, (advance g k.r k.c k.d k.s).2, k.d, k.s⟩ := by
  unfold next
  split
  rename_i d s e
  have e2 : (k.d, k.s) = (d, s) := by
    rw [← e]
    split
    · rfl
    · rename_i ch e1
      unfold turn
      split
      · rename_i hh; exact absurd ⟨ch, e1, hh⟩ h
      · rfl
  cases e2
  rfl

/-- 움직이는 줄 위의 자리와, 어느 줄인지 -/
def Ctl.pos (k : Ctl) : Nat := if k.d.vert then k.r else k.c
def Ctl.oth (k : Ctl) : Nat := if k.d.vert then k.c else k.r

/-- 방향 d, 걸음 s 로 (r, c) 를 떠난 직후 -/
def leave (g : List (List Char)) (r c : Nat) (d : Dir) (s : Nat) : Ctl := ⟨(advance g r c d s).1, (advance g r c d s).2, d, s⟩

/-- **한 줄 위의 움직임.** (r, c) 를 떠나 처음 만나는 글자는 같은 줄에 있고, 방향과 걸음은 그대로다. -/
theorem land_hit {g r c d s k'} (h : Land g (leave g r c d s) k') :
    k'.d = d ∧ k'.s = s ∧ (Ctl.mk r c d s).oth = k'.oth ∧
    Hit (lineOf g d.vert k'.oth) (onLine g d.vert k'.oth) s d.fw (Ctl.mk r c d s).pos k'.pos := by
  generalize hk : leave g r c d s = k at h
  induction h generalizing r c with
  | @here k hb =>
    subst hk
    refine ⟨rfl, rfl, ?_⟩
    have hb := Classical.not_not.1 hb
    unfold leave at hb ⊢
    rw [adv_go] at hb ⊢
    unfold Ctl.oth Ctl.pos
    cases hv : d.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at hb ⊢ <;> exact ⟨trivial, .here hb⟩
  | @more k k' hb _ ih =>
    subst hk
    have e := blank_next hb
    obtain ⟨h1, h2, h3, h4⟩ := ih (r := (leave g r c d s).r) (c := (leave g r c d s).c) (by rw [e]; rfl)
    refine ⟨h1, h2, ?_⟩
    unfold Blank leave at hb
    unfold leave at h3 h4
    rw [adv_go] at hb h3 h4
    simp only [Ctl.oth, Ctl.pos, h1] at h3 h4 ⊢
    cases hv : d.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at hb h3 h4 ⊢ <;> subst h3 <;> exact ⟨rfl, .more hb h4⟩

/-! ### 모음은 두 가지뿐이다 -/

theorem dir_rev_rev (d : Dir) : d.rev.rev = d := by cases d <;> rfl
theorem rev_vert (d : Dir) : d.rev.vert = d.vert := by cases d <;> rfl
theorem rev_fw (d : Dir) : d.rev.fw = !d.fw := by cases d <;> rfl

/-- 들어온 방향과 상관없이 나가는 방향과 걸음이 정해진 모음 (ㅏㅑㅓㅕㅗㅛㅜㅠ) -/
def Firm (ch : Char) (d : Dir) (s : Nat) : Prop := (s = 1 ∨ s = 2) ∧ ∀ d' s', turn ch d' s' = (d, s)
/-- 가로세로와 걸음을 바꾸지 않는 모음. `b v` 는 (세로이면 v = true) 그 축에서 되돌리는가. ㅡㅢㅣ 와 ㅐ 처럼 그대로 지나가는 모음이 모두 여기에 든다. -/
def Slide (ch : Char) (b : Bool → Bool) : Prop := ∀ d s, turn ch d s = (if b d.vert then d.rev else d, s)

theorem vowelV (v : Nat) : (∃ d s, (s = 1 ∨ s = 2) ∧ ∀ d' s', turnV v d' s' = (d, s)) ∨
    ∃ b : Bool → Bool, ∀ d s, turnV v d s = (if b d.vert then d.rev else d, s) := by
  unfold turnV
  split
  · exact .inl ⟨_, _, .inl rfl, fun _ _ => rfl⟩
  · exact .inl ⟨_, _, .inr rfl, fun _ _ => rfl⟩
  · exact .inl ⟨_, _, .inl rfl, fun _ _ => rfl⟩
  · exact .inl ⟨_, _, .inr rfl, fun _ _ => rfl⟩
  · exact .inl ⟨_, _, .inl rfl, fun _ _ => rfl⟩
  · exact .inl ⟨_, _, .inr rfl, fun _ _ => rfl⟩
  · exact .inl ⟨_, _, .inl rfl, fun _ _ => rfl⟩
  · exact .inl ⟨_, _, .inr rfl, fun _ _ => rfl⟩
  · exact .inr ⟨fun v => v, fun d s => by cases d <;> rfl⟩
  · exact .inr ⟨fun _ => true, fun d s => by cases d <;> rfl⟩
  · exact .inr ⟨fun v => !v, fun d s => by cases d <;> rfl⟩
  · exact .inr ⟨fun _ => false, fun d s => rfl⟩

theorem turn_v {ch : Char} (h : isHangul ch = true) : ∃ v, ∀ d s, turn ch d s = turnV v d s :=
  ⟨_, fun _ _ => if_pos h⟩

theorem vowel (ch : Char) : (∃ d s, Firm ch d s) ∨ ∃ b, Slide ch b := by
  cases h : isHangul ch with
  | false => exact .inr ⟨fun _ => false, fun d s => if_neg (by rw [h]; exact Bool.false_ne_true)⟩
  | true =>
    obtain ⟨v, e⟩ := turn_v h
    rcases vowelV v with ⟨d, s, h1, h2⟩ | ⟨b, h⟩
    · exact .inl ⟨d, s, h1, fun d' s' => (e d' s').trans (h2 d' s')⟩
    · exact .inr ⟨b, fun d s => (e d s).trans (h d s)⟩

/-- 글자 위에서 한 걸음: 모음이 정한 방향(명령이 되돌리면 그 반대)으로 떠난다 -/
theorem next_leave {g k ch} (h : cellAt g k.r k.c = some ch) (f : Bool) :
    next g k f = leave g k.r k.c (if f then (turn ch k.d k.s).1 else (turn ch k.d k.s).1.rev) (turn ch k.d k.s).2 := by
  unfold next leave
  rw [h]

/-- **비행.** 가로세로를 바꾸지 않는 모음 위에서 떠나 처음 만나는 글자는 같은 줄에 있다. -/
theorem slide_hit {g k k' ch b f} (h : cellAt g k.r k.c = some ch) (hb : Slide ch b) (hl : Land g (next g k f) k') :
    k'.s = k.s ∧ k'.d.vert = k.d.vert ∧ k'.d.fw = (k.d.fw ^^ (b k.d.vert ^^ !f)) ∧ k'.oth = k.oth ∧
    Hit (lineOf g k.d.vert k.oth) (onLine g k.d.vert k.oth) k.s k'.d.fw k.pos k'.pos := by
  rw [next_leave h, hb] at hl
  obtain ⟨h1, h2, h3, h4⟩ := land_hit hl
  have hv : (if f then (if b k.d.vert then k.d.rev else k.d) else (if b k.d.vert then k.d.rev else k.d).rev).vert = k.d.vert := by
    cases f <;> cases b k.d.vert <;> simp [rev_vert]
  have ho : (Ctl.mk k.r k.c (if f then (if b k.d.vert then k.d.rev else k.d) else (if b k.d.vert then k.d.rev else k.d).rev) k.s).oth = k.oth := by
    unfold Ctl.oth; simp only [hv]
  have hp : (Ctl.mk k.r k.c (if f then (if b k.d.vert then k.d.rev else k.d) else (if b k.d.vert then k.d.rev else k.d).rev) k.s).pos = k.pos := by
    unfold Ctl.pos; simp only [hv]
  rw [ho] at h3
  rw [hv, hp, ← h3, ← h1] at h4
  refine ⟨h2, by rw [h1, hv], ?_, h3.symm, h4⟩
  rw [h1]
  cases f <;> cases b k.d.vert <;> simp [rev_fw]

end Aheui
#print axioms Aheui.hit_fst
#print axioms Aheui.hit_lst
#print axioms Aheui.land_hit
#print axioms Aheui.slide_hit
