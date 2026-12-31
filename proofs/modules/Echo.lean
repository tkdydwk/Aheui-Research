import Flight
import Rank
/-! # `ㅊ` 이 한 칸이면 갈림길의 깊이가 2 이하이다
  한 칸 걸음은 되돌릴 수 있다. 그래서 `ㅊ` 에 들어온 쪽으로 되나가면 온 길을 거슬러 가다가 마지막 방향 모음에 부딪히고, 거기서 같은 길로 돌아온다(`echo`).
  그러니 `ㅊ` 에 들어온 상태마다 한쪽은 제자리로 돌아오고, 나가는 길은 다른 한쪽뿐이다.
  나가는 길은 가로에 하나, 세로에 하나이므로 `맣` 까지 많아야 두 번 갈린다. 글자 수에 조건이 없다. -/
namespace Aheui.Echo
variable {g : List (List Char)}

/-- k 에서 `ㅊ` 을 만나지 않고 `맣` 에 닿는다. -/
inductive Str (g : List (List Char)) : Ctl → Prop where
  | pr {k} : fetch g k = .printChr → Str g k
  | more {k} : fetch g k ≠ .br → fetch g k ≠ .halt → Str g (next g k true) → Str g k
/-- k 에서 `맣` 을 만나지 않고 처음 만나는 `ㅊ` 이 b 이다. -/
inductive Fly (g : List (List Char)) : Ctl → Ctl → Prop where
  | here {k} : fetch g k = .br → Fly g k k
  | more {k b} : fetch g k ≠ .br → fetch g k ≠ .printChr → fetch g k ≠ .halt → Fly g (next g k true) b → Fly g k b

theorem Fly.br {k b} (h : Fly g k b) : fetch g b = .br := by
  induction h with
  | here h => exact h
  | more _ _ _ _ ih => exact ih
theorem Fly.det {k b b'} (h : Fly g k b) (h' : Fly g k b') : b = b' := by
  induction h with
  | here h => cases h' with
    | here _ => rfl
    | more h1 => exact absurd h h1
  | more h1 _ _ _ ih => cases h' with
    | here h => exact absurd h h1
    | more _ _ _ h => exact ih h
theorem Fly.str {k b} (h : Fly g k b) : ¬ Str g k := by
  induction h with
  | here h => intro h'; cases h' with
    | pr h' => rw [h] at h'; cases h'
    | more h1 => exact h1 h
  | more _ h2 _ _ ih => intro h'; cases h' with
    | pr h' => exact h2 h'
    | more _ _ h => exact ih h
theorem Fly.reach {k b} (h : Fly g k b) (hr : Reach g k) : Reach g b := by
  induction h with
  | here _ => exact hr
  | more _ _ h3 _ ih => exact ih (.go hr ⟨h3, fun h => nomatch h⟩)
theorem can_cases {k} (h : Can1 g k) : Str g k ∨ ∃ b, Fly g k b ∧ Can1 g b := by
  induction h with
  | pr h => exact .inl (.pr h)
  | @fw k h0 h ih =>
    by_cases hb : fetch g k = .br
    · exact .inr ⟨k, .here hb, .fw h0 h⟩
    by_cases hp : fetch g k = .printChr
    · exact .inl (.pr hp)
    rcases ih with h | ⟨b, h, h'⟩
    · exact .inl (.more hb h0 h)
    · exact .inr ⟨b, .more hb hp h0 h, h'⟩
  | @br k hb h _ => exact .inr ⟨k, .here hb, .br hb h⟩

/-- x 에서 곧장 가면 `맣` 에는 닿지 않고, `ㅊ` 을 만난다면 z 이다. -/
def Out (g : List (List Char)) (x z : Ctl) : Prop := ¬ Str g x ∧ ∀ b, Fly g x b → b = z
theorem Fly.out {x b} (h : Fly g x b) : Out g x b := ⟨h.str, fun _ h' => h'.det h⟩
theorem Out.step {x z} (h1 : fetch g x ≠ .br) (h2 : fetch g x ≠ .printChr) (h : Out g (next g x true) z) : Out g x z := by
  refine ⟨fun h' => ?_, fun b h' => ?_⟩
  · cases h' with
    | pr h' => exact h2 h'
    | more _ _ h' => exact h.1 h'
  · cases h' with
    | here h' => exact absurd h' h1
    | more _ _ _ h' => exact h.2 _ h'

/-- `ㅊ` 들의 모임 T 에서 어느 쪽으로 나가도 T 로 돌아오면 `맣` 에 닿을 수 없다. -/
theorem shut {T : Ctl → Prop} (h : ∀ x, T x → ∀ f, ¬ Str g (next g x f) ∧ ∀ b, Fly g (next g x f) b → T b) {x} (hx : T x) (hb : fetch g x = .br) : ¬ Can1 g x := by
  have key : ∀ y, Can1 g y → ¬ Str g y → (∀ b, Fly g y b → T b) → False := by
    intro y hy; induction hy with
    | pr h' => exact fun h1 _ => h1 (.pr h')
    | @fw y h0 _ ih =>
      intro h1 h2
      by_cases hb : fetch g y = .br
      · obtain ⟨a, b⟩ := h y (h2 y (.here hb)) true; exact ih a b
      · exact ih (fun h => h1 (.more hb h0 h)) fun b h => h2 b (.more hb (fun h => h1 (.pr h)) h0 h)
    | @br y hb _ ih =>
      intro _ h2
      obtain ⟨a, b⟩ := h y (h2 y (.here hb)) false; exact ih a b
  intro hc
  refine key x hc (fun h => ?_) fun b h' => ?_
  · exact (Fly.here hb).str h
  · rw [h'.det (.here hb)]; exact hx

/-! ### 한 칸 걸음은 되돌릴 수 있다 -/

theorem rev_vert (d : Dir) : d.rev.vert = d.vert := by cases d <;> rfl
theorem rev_fw (d : Dir) : d.rev.fw = !d.fw := by cases d <;> rfl
theorem rev_rev (d : Dir) : d.rev.rev = d := by cases d <;> rfl
theorem rev_or {d e : Dir} (h : d.vert = e.vert) : d = e ∨ d = e.rev := by cases d <;> cases e <;> simp [Dir.vert, Dir.rev] at h ⊢

theorem land_hg {x y} (h : Land g x y) : Hg g y.r y.c := by
  induction h with
  | here h => exact Classical.not_not.1 h
  | more _ _ ih => exact ih

theorem back {r c d y y'} (hX : Hg g r c) (h : Land g (leave g r c d 1) y) (h' : Land g (leave g y.r y.c d.rev 1) y') : y' = ⟨r, c, d.rev, 1⟩ := by
  obtain ⟨a1, a2, a3, a4⟩ := land_hit h
  obtain ⟨b1, b2, b3, b4⟩ := land_hit h'
  have hy := land_hg h; have hy' := land_hg h'
  obtain ⟨yr, yc, yd, ys⟩ := y; obtain ⟨zr, zc, zd, zs⟩ := y'
  simp only at a1 a2 b1 b2; subst a1; subst a2; subst b1; subst b2
  simp only [Ctl.oth, Ctl.pos, rev_vert, rev_fw] at a3 a4 b3 b4 hy hy' ⊢
  have main : ∀ {L : Ln} {C : Nat → Prop} {p q q'}, L.In C → C p → C q' → Hit L C 1 yd.fw p q → Hit L C 1 (!yd.fw) q q' → q' = p := by
    intro L C p q q' hL hp hq' h1 h2
    have hq := h1.cell
    cases hf : yd.fw <;> rw [hf] at h1 h2
    · have A := hit_lst hL (.inl rfl) h1; have B := hit_fst hL (.inl rfl) h2
      simp only [Fst, Lst, Nat.mod_one, ne_eq, not_true_eq_false, true_and, forall_const, imp_false, Nat.not_lt] at A B
      rcases A with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases B with ⟨a', b'⟩ | ⟨a', b'⟩
      · have := b' p hp a; have := b q' hq'; omega
      · have := a' p hp; omega
      · have := b q' hq'; omega
      · have := a q' hq'; have := b' p hp; omega
    · have A := hit_fst hL (.inl rfl) h1; have B := hit_lst hL (.inl rfl) h2
      simp only [Fst, Lst, Nat.mod_one, ne_eq, not_true_eq_false, true_and, forall_const, imp_false, Nat.not_lt] at A B
      rcases A with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases B with ⟨a', b'⟩ | ⟨a', b'⟩
      · have := b' p hp a; have := b q' hq'; omega
      · have := a' p hp; omega
      · have := b q' hq'; omega
      · have := a q' hq'; have := b' p hp; omega
  cases hv : yd.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at a3 a4 b3 b4 ⊢
  · subst a3; subst b3
    rw [main (line_in g false _) (show Hg g _ _ from hX) (show Hg g _ _ from hy') a4 b4]
  · subst a3; subst b3
    rw [main (line_in g true _) (show Hg g _ _ from hX) (show Hg g _ _ from hy') a4 b4]

theorem hg_of {k o} (h : fetch g k = o) (ho : o ≠ .nop) : ∃ ch, cellAt g k.r k.c = some ch ∧ isHangul ch = true := by
  apply Classical.byContradiction; intro hno
  exact ho (h.symm.trans (blank_fetch hno))

/-- 빈칸을 지나 만나는 글자만 보면 된다. -/
theorem out_land {x z} (h : ∀ y, Land g x y → Out g y z) : Out g x z := by
  constructor
  · intro hs
    induction hs with
    | @pr k h' =>
      have : ¬ Blank g k := fun hb => by have := blank_fetch hb; rw [h'] at this; cases this
      exact (h k (.here this)).1 (.pr h')
    | @more k h1 h2 h3 ih =>
      by_cases hb : Blank g k
      · exact ih fun y hy => h y (.more hb hy)
      · exact (h k (.here hb)).1 (.more h1 h2 h3)
  · intro b hf
    induction hf with
    | @here k h' =>
      have : ¬ Blank g k := fun hb => by have := blank_fetch hb; rw [h'] at this; cases this
      exact (h k (.here this)).2 _ (.here h')
    | @more k b h1 h2 h3 h4 ih =>
      by_cases hb : Blank g k
      · exact ih fun y hy => h y (.more hb hy)
      · exact (h k (.here hb)).2 _ (.more h1 h2 h3 h4)

/-- 길을 따라가며, 온 길로 되돌아가면 어디에 이르는지 적어 둔다. (R, C) 는 마지막으로 떠난 글자이다. -/
theorem echo_walk {z0 : Ctl} {v : Bool} {x b} (h : Fly g x b) : ∀ R C, Hg g R C → (∀ y, Land g x y → Land g (leave g R C x.d x.s) y) →
    (x.s = 1 → ∃ z, Out g ⟨R, C, x.d.rev, 1⟩ z ∧ (z = b ∨ z = z0 ∧ x.d.vert = v)) → b.s = 1 →
    ∃ z, Out g (leave g b.r b.c b.d.rev 1) z ∧ (z = b ∨ z = z0 ∧ b.d.vert = v) := by
  induction h with
  | @here x hb =>
    intro R C hR hL hO hs
    obtain ⟨z, h1, h2⟩ := hO hs
    refine ⟨z, out_land fun y hy => ?_, h2⟩
    have hx : Land g x x := .here fun h => h (hg_of hb (by decide))
    have := hL x hx; rw [hs] at this
    rw [back hR this hy]; exact h1
  | @more x b n1 n2 n3 hf ih =>
    intro R C hR hL hO hs
    by_cases hB : Blank g x
    · have e := blank_next hB
      refine ih R C hR (fun y hy => ?_) (fun h => ?_) hs
      · have := hL y (.more hB hy); rw [e]; exact this
      · rw [e] at h ⊢; exact hO h
    · obtain ⟨ch, e1, e2⟩ := Classical.not_not.1 hB
      have e := next_leave e1 true
      simp only [if_true] at e
      refine ih x.r x.c ⟨ch, e1, e2⟩ (fun y hy => by rw [e] at hy ⊢; exact hy) (fun h => ?_) hs
      have q : ∀ d' s', fetch g ⟨x.r, x.c, d', s'⟩ = fetch g x := fun _ _ => rfl
      have st : ∀ {z}, Out g (next g ⟨x.r, x.c, (next g x true).d.rev, 1⟩ true) z → Out g ⟨x.r, x.c, (next g x true).d.rev, 1⟩ z :=
        fun h => .step (by rw [q]; exact n1) (by rw [q]; exact n2) h
      have en := next_leave (g := g) (k := ⟨x.r, x.c, (next g x true).d.rev, 1⟩) e1 true
      simp only [if_true] at en
      rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨s, hS⟩
      · -- 방향 모음: 어디서 오든 같은 길로 나간다
        refine ⟨b, st ?_, .inl rfl⟩
        rw [en, hF, ← hF x.d x.s, ← e]; exact hf.out
      · -- 나머지: 온 길을 거슬러 간다
        have hd : (next g x true).d = if s x.d.vert then x.d.rev else x.d := by rw [e, hS]; rfl
        have hs1 : x.s = 1 := by rw [e, hS] at h; exact h
        obtain ⟨z, h1, h2⟩ := hO hs1
        refine ⟨z, st ?_, by rw [hd]; rcases h2 with h2 | h2
                             · exact .inl h2
                             · refine .inr ⟨h2.1, ?_⟩; rw [← h2.2]; split
                               · exact rev_vert _
                               · rfl⟩
        have ed : (turn ch (next g x true).d.rev 1) = (x.d.rev, 1) := by
          rw [hS, hd]; cases hh : s x.d.vert <;> simp [rev_vert, rev_rev, hh]
        rw [en, ed]
        refine out_land fun y hy => ?_
        have := hL x (.here hB); rw [hs1] at this
        rw [back hR this hy]; exact h1

/-! ### `ㅊ` 이 한 칸이고 방향이 없을 때 -/

/-- `ㅊ` 은 한 칸에만 있다. -/
def One (g : List (List Char)) : Prop := ∀ k k', fetch g k = .br → fetch g k' = .br → k.r = k'.r ∧ k.c = k'.c
/-- `ㅊ` 에는 늘 한 칸 걸음으로 들어간다. -/
def Slow (g : List (List Char)) : Prop := ∀ k, Reach g k → fetch g k = .br → k.s = 1

theorem reach_br {k f} (h : Reach g k) (hb : fetch g k = .br) : Reach g (next g k f) :=
  .go h (by rw [hb]; exact ⟨by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩)

/-- **메아리.** `ㅊ` 에서 나와 `ㅊ` 으로 돌아온 상태 b 에서는 한쪽이 b 로 되돌아온다. 아니면 어느 쪽으로 나가도 같은 축으로 돌아온다. -/
theorem echo (h1 : One g) (hw : Slow g) {k f b} (hr : Reach g k) (hb : fetch g k = .br) (hf : Fly g (next g k f) b)
    {ch t} (hc : cellAt g k.r k.c = some ch) (hS : Slide ch t) : (∃ β, Out g (next g b β) b) ∨ ∀ β, ¬ Str g (next g b β) ∧ ∀ b', Fly g (next g b β) b' → b'.d.vert = b.d.vert := by
  have hrb := hf.reach (reach_br hr hb)
  have sk := hw k hr hb; have sb := hw b hrb hf.br
  obtain ⟨er, ec⟩ := h1 b k hf.br hb
  have ek := next_leave hc f
  rw [hS, sk] at ek; simp only at ek
  have hg : Hg g k.r k.c := by obtain ⟨ch, a, b⟩ := hg_of hb (by decide); exact ⟨ch, a, b⟩
  have ed : (next g k f).d.vert = k.d.vert := by
    rw [ek]; show (if f = true then _ else Dir.rev _ : Dir).vert = _
    split <;> split <;> simp [rev_vert]
  have es : (next g k f).s = 1 := by rw [ek]; rfl
  have e0 : next g k f = leave g k.r k.c (next g k f).d 1 := by rw [ek]; rfl
  obtain ⟨z, hz, hz'⟩ := echo_walk (z0 := ⟨k.r, k.c, (next g k f).d.rev, 1⟩) (v := (next g k f).d.vert) hf k.r k.c hg (fun y hy => by rw [es, ← e0]; exact hy)
    (fun _ => ⟨_, (Fly.here (show fetch g ⟨k.r, k.c, _, 1⟩ = .br from hb)).out, .inr ⟨rfl, rfl⟩⟩) sb
  have hcb : cellAt g b.r b.c = some ch := by rw [er, ec]; exact hc
  have eb : ∀ β, next g b β = leave g b.r b.c b.d.rev 1 ∨ next g b β = leave g b.r b.c b.d 1 := fun β => by
    rw [next_leave hcb β, hS, sb]; simp only
    cases β <;> cases t b.d.vert <;> simp [rev_rev]
  have eb' : ∃ β, next g b β = leave g b.r b.c b.d.rev 1 := by
    refine ⟨t b.d.vert, ?_⟩
    rw [next_leave hcb, hS, sb]; simp only
    cases t b.d.vert <;> simp
  rcases hz' with rfl | ⟨rfl, hv⟩
  · obtain ⟨β, e⟩ := eb'; exact .inl ⟨β, by rw [e]; exact hz⟩
  · rcases rev_or hv with e | e
    · right; intro β
      rcases eb β with e' | e' <;> rw [e']
      · exact ⟨hz.1, fun b' h => by rw [hz.2 b' h, e]; exact rev_vert _⟩
      · rw [er, ec, e, ← e0]; exact ⟨hf.str, fun b' h => by rw [h.det hf, e]⟩
    · obtain ⟨β, e'⟩ := eb'
      refine .inl ⟨β, ?_⟩
      rw [e']
      have : (⟨k.r, k.c, (next g k f).d.rev, 1⟩ : Ctl) = b := by
        obtain ⟨br, bc, bd, bs⟩ := b; simp only at er ec sb e; subst er; subst ec; subst sb; subst e; rfl
      rw [this] at hz; exact hz

/-- 같은 축의 두 `ㅊ` 상태에서 나가는 길은 같다. -/
theorem rays (h1 : One g) (hw : Slow g) {b b'} (hr : Reach g b) (hb : fetch g b = .br) (hr' : Reach g b') (hb' : fetch g b' = .br) (hv : b.d.vert = b'.d.vert) (f) :
    ∃ f', next g b f = next g b' f' := by
  obtain ⟨er, ec⟩ := h1 b b' hb hb'
  obtain ⟨ch, hc, _⟩ := hg_of hb (by decide)
  have hc' : cellAt g b'.r b'.c = some ch := by rw [← er, ← ec]; exact hc
  rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨t, hS⟩
  · exact ⟨f, by rw [next_leave hc, next_leave hc', hF, hF, er, ec]⟩
  · rcases rev_or hv with e | e
    · exact ⟨f, by rw [next_leave hc, next_leave hc', hS, hS, er, ec, e, hw b hr hb, hw b' hr' hb']⟩
    · refine ⟨!f, ?_⟩
      rw [next_leave hc, next_leave hc', hS, hS, er, ec, e, rev_vert, hw b hr hb, hw b' hr' hb']
      cases f <;> cases t b'.d.vert <;> simp [rev_rev]

/-- `ㅊ` 에서 나와 돌아온 상태 -/
def Img (g : List (List Char)) (b : Ctl) : Prop := ∃ k f, Reach g k ∧ fetch g k = .br ∧ Fly g (next g k f) b
/-- 한쪽이 곧장 `맣` 에 닿는 돌아온 상태 -/
def Near1 (g : List (List Char)) (b : Ctl) : Prop := Img g b ∧ ∃ f, Str g (next g b f)
open Classical in
noncomputable def ph (g : List (List Char)) (k : Ctl) : Nat := if Str g k then 0 else if ∃ b, Fly g k b ∧ Near1 g b then 1 else 2
theorem ph_le (k) : ph g k ≤ 2 := by unfold ph; split <;> (try split) <;> omega
theorem ph0 {k} (h : Str g k) : ph g k = 0 := if_pos h
theorem ph1 {k b} (h : Fly g k b) (h' : Near1 g b) : ph g k ≤ 1 := by unfold ph; split; omega; rw [if_pos ⟨b, h, h'⟩]; omega

theorem rank_slide (h1 : One g) (hw : Slow g) (hS : ∀ k ch, fetch g k = .br → cellAt g k.r k.c = some ch → ∃ t, Slide ch t) : Rank1 g (ph g) where
  le := ph_le
  fw k hr hb hp h0 hc := by
    have e1 : Str g (next g k true) ↔ Str g k := ⟨.more hb h0, fun h => by cases h with
      | pr h => exact absurd h hp
      | more _ _ h => exact h⟩
    by_cases hs : Str g k
    · rw [ph0 (e1.2 hs)]; omega
    by_cases hn : ∃ b, Fly g k b ∧ Near1 g b
    · obtain ⟨b, h, h'⟩ := hn
      have e : ph g k = 1 := by unfold ph; rw [if_neg hs, if_pos ⟨b, h, h'⟩]
      rw [e]
      cases h with
      | here h => exact absurd h hb
      | more _ _ _ h => exact ph1 h h'
    · have e : ph g k = 2 := by unfold ph; rw [if_neg hs, if_neg hn]
      rw [e]; exact ph_le _
  br k hr hb hc := by
    have ex : ∀ {x f b}, Reach g x → fetch g x = .br → Fly g (next g x f) b → (∃ β, Out g (next g b β) b) ∨ ∀ β, ¬ Str g (next g b β) ∧ ∀ b', Fly g (next g b β) b' → b'.d.vert = b.d.vert := fun {x f b} hr hb hf => by
      obtain ⟨ch, hc, _⟩ := hg_of hb (by decide)
      obtain ⟨t, ht⟩ := hS _ _ hb hc
      exact echo h1 hw hr hb hf hc ht
    have rb : ∀ {x f b}, Reach g x → fetch g x = .br → Fly g (next g x f) b → Reach g b := fun hr hb hf => hf.reach (reach_br hr hb)
    by_cases hn : Near1 g k
    · -- 한쪽은 곧장 `맣`, 다른 쪽은 제자리
      have e : ph g k = 1 := by
        unfold ph; rw [if_neg (Fly.here hb).str, if_pos ⟨k, .here hb, hn⟩]
      obtain ⟨⟨x, fx, x1, x2, x3⟩, f, hf⟩ := hn
      rw [e]
      rcases ex x1 x2 x3 with ⟨β, hβ⟩ | h
      · refine ⟨fun f' hc' => ?_, f, fun _ => by rw [ph0 hf]; omega⟩
        by_cases ef : f' = f
        · rw [ef, ph0 hf]; omega
        · have : f' = β := by
            have : f ≠ β := fun e => hβ.1 (e ▸ hf)
            cases f <;> cases f' <;> cases β <;> simp at *
          subst this
          rcases can_cases hc' with h | ⟨b, h, _⟩
          · exact absurd h hβ.1
          · have := hβ.2 b h; subst this; exact ph1 h ⟨⟨x, fx, x1, x2, x3⟩, f, hf⟩
      · exact absurd hf (h f).1
    · by_cases hs : ∃ f, Str g (next g k f)
      · obtain ⟨f, hf⟩ := hs
        have e : ph g k = 2 := by
          unfold ph; rw [if_neg (Fly.here hb).str, if_neg]
          rintro ⟨b, h, h'⟩; rw [h.det (.here hb)] at h'; exact hn h'
        exact ⟨fun f _ => by rw [e]; exact ph_le _, f, fun _ => by rw [e, ph0 hf]; omega⟩
      have e : ph g k = 2 := by
        unfold ph; rw [if_neg (Fly.here hb).str, if_neg]
        rintro ⟨b, h, h'⟩; rw [h.det (.here hb)] at h'; exact hn h'
      have hs : ∀ f, ¬ Str g (next g k f) := fun f h => hs ⟨f, h⟩
      refine ⟨fun f _ => by rw [e]; exact ph_le _, ?_⟩
      apply Classical.byContradiction; intro hno
      -- 두 쪽 모두 아직 두 번 남은 `ㅊ` 으로 간다
      have hR : ∀ f, ∃ b, Fly g (next g k f) b ∧ Can1 g b ∧ ∀ f', ¬ Str g (next g b f') := fun f => by
        have h2 : Can1 g (next g k f) := Classical.byContradiction fun h => hno ⟨f, fun h' => absurd h' h⟩
        rcases can_cases h2 with h | ⟨b, h, h'⟩
        · exact absurd h (hs f)
        · refine ⟨b, h, h', fun f' h3 => hno ⟨f, fun _ => ?_⟩⟩
          have := ph1 h ⟨⟨k, f, hr, hb, h⟩, f', h3⟩; omega
      -- k 와 같은 축에서 나가는 길은 모두 k 에서 나가는 길이다
      have same : ∀ {x f b}, Reach g x → fetch g x = .br → x.d.vert = k.d.vert → Fly g (next g x f) b → ∃ f', Fly g (next g k f') b := fun {x f b} a1 a2 a3 a4 => by
        obtain ⟨f', e'⟩ := rays h1 hw a1 a2 hr hb a3 f; exact ⟨f', by rw [← e']; exact a4⟩
      have str : ∀ {x f}, Reach g x → fetch g x = .br → x.d.vert = k.d.vert → ¬ Str g (next g x f) := fun {x f} a1 a2 a3 => by
        obtain ⟨f', e'⟩ := rays h1 hw a1 a2 hr hb a3 f; rw [e']; exact hs f'
      by_cases hA : ∀ f b, Fly g (next g k f) b → b.d.vert = k.d.vert
      · refine shut (T := fun x => Reach g x ∧ fetch g x = .br ∧ x.d.vert = k.d.vert) ?_ ⟨hr, hb, rfl⟩ hb hc
        rintro x ⟨a1, a2, a3⟩ f
        refine ⟨str a1 a2 a3, fun b h => ⟨rb a1 a2 h, h.br, ?_⟩⟩
        obtain ⟨f', h'⟩ := same a1 a2 a3 h; exact hA f' b h'
      · obtain ⟨f, a, hfa, hva⟩ : ∃ f a, Fly g (next g k f) a ∧ a.d.vert ≠ k.d.vert := by
          apply Classical.byContradiction; intro h
          exact hA fun f b h' => Classical.byContradiction fun h'' => h ⟨f, b, h', h''⟩
        obtain ⟨_, ha1, hca, hsa⟩ := hR f
        obtain rfl := ha1.det hfa
        rename_i a
        have hra := rb hr hb hfa
        -- a 의 한쪽은 a 로 돌아온다. 다른 쪽이 다른 축으로 가지 않으면 갇힌다
        have shutA : (∀ f b, Fly g (next g a f) b → b.d.vert = a.d.vert) → False := fun h => by
          refine shut (T := fun x => Reach g x ∧ fetch g x = .br ∧ x.d.vert = a.d.vert) ?_ ⟨hra, hfa.br, rfl⟩ hfa.br hca
          rintro x ⟨a1, a2, a3⟩ f
          obtain ⟨f', e'⟩ := rays h1 hw a1 a2 hra hfa.br a3 f
          exact ⟨by rw [e']; exact hsa f', fun b h' => ⟨rb a1 a2 h', h'.br, h f' b (by rw [← e']; exact h')⟩⟩
        obtain ⟨β, hβ⟩ : ∃ β, Out g (next g a β) a := by
          rcases ex hr hb hfa with h | h
          · exact h
          · exact (shutA fun f b h' => (h f).2 b h').elim
        obtain ⟨γ, c, hfc, hvc⟩ : ∃ γ c, Fly g (next g a γ) c ∧ c.d.vert ≠ a.d.vert := by
          apply Classical.byContradiction; intro h
          exact shutA fun f b h' => Classical.byContradiction fun h'' => h ⟨f, b, h', h''⟩
        have hγ : γ ≠ β := fun e => hvc (by rw [hβ.2 c (e ▸ hfc)])
        have hck : c.d.vert = k.d.vert := by
          generalize c.d.vert = p at *; generalize a.d.vert = q at *; generalize k.d.vert = r at *
          cases p <;> cases q <;> cases r <;> simp at *
        have hrc := rb hra hfa.br hfc
        have fromA : ∀ f b, Fly g (next g a f) b → b = a ∨ b = c := fun f b h => by
          by_cases e : f = β
          · exact .inl (hβ.2 b (e ▸ h))
          · have : f = γ := by cases f <;> cases β <;> cases γ <;> simp at *
            exact .inr (h.det (this ▸ hfc))
        have fromK : ∀ f' b, Fly g (next g k f') b → b = a ∨ b.d.vert = k.d.vert := fun f' b h => by
          rcases ex hra hfa.br hfc with ⟨δ, hδ⟩ | h'
          · obtain ⟨f1, e1⟩ := rays h1 hw hrc hfc.br hr hb hck δ
            obtain ⟨b1, h2, _, _⟩ := hR f1
            have e2 : b1 = c := hδ.2 b1 (by rw [e1]; exact h2)
            by_cases e3 : f' = f
            · exact .inl (h.det (e3 ▸ hfa))
            · have : f1 ≠ f := fun e => hva (by rw [← hck, ← e2, hfa.det (e ▸ h2)])
              have : f' = f1 := by cases f <;> cases f' <;> cases f1 <;> simp at *
              exact .inr (by rw [h.det (this ▸ h2), e2]; exact hck)
          · obtain ⟨f1, e1⟩ := rays h1 hw hr hb hrc hfc.br hck.symm f'
            exact .inr (((h' f1).2 b (by rw [← e1]; exact h)).trans hck)
        refine shut (T := fun x => Reach g x ∧ fetch g x = .br ∧ (x = a ∨ x.d.vert = k.d.vert)) ?_ ⟨hr, hb, .inr rfl⟩ hb hc
        rintro x ⟨a1, a2, rfl | a3⟩ f2
        · refine ⟨hsa f2, fun b h => ⟨rb a1 a2 h, h.br, ?_⟩⟩
          rcases fromA f2 b h with e | e
          · exact .inl e
          · exact .inr (e ▸ hck)
        · refine ⟨str a1 a2 a3, fun b h => ⟨rb a1 a2 h, h.br, ?_⟩⟩
          obtain ⟨f', h'⟩ := same a1 a2 a3 h; exact fromK f' b h'

end Aheui.Echo
#print axioms Aheui.Echo.echo
#print axioms Aheui.Echo.rank_slide
