import Axes
import ThreeWay
import OneLine
/-! # `ㅃ` 이 한 칸이면 `타` 만으로는 8자로 안 된다
  값을 차례로 다루는 길을 찍는 곳과 `ㅃ` 의 축이 바뀌는 곳에서 자른다. 살아 있는 길은 한 번만 찍는다. 찍지 않는 동안 축은 한 번만 바뀐다(`six`).
  한 축으로만 나가는 동안에는 2 이하로 늘고(`line2`), 값 하나를 다루는 동안에는 32 이하로 는다(`slot32`). 그래서 모두 104 이하이다. -/
namespace Aheui.Wall
open Aheui.Echo
variable {g : List (List Char)} {q : Nat × Nat} {c : Bool} {k z : Ctl} {j : Nat} {m : Int}

/-! ### 값 하나를 다루는 동안 -/

/-- `ㅃ` 을 지나 나갈 수 있는 자리 여덟 -/
def ex8 (g : List (List Char)) (q : Nat × Nat) : List Ctl := [Dir.up, .down, .left, .right].flatMap fun d => [leave g q.1 q.2 d 1, leave g q.1 q.2 d 2]
theorem ex8_mem (L : Lone g q) {t} (hr : Reach g (next g t true)) (h : fetch g t = .dup) : next g t true ∈ ex8 g q := by
  obtain ⟨ch, w, a, b⟩ := L.s
  have e := L.u t h; subst e
  have := next_leave (k := t) a true
  simp only [if_true] at this
  have hs := Judge.reach_s hr
  rw [this] at hs ⊢
  generalize (turn ch t.d t.s).1 = d at *
  generalize (turn ch t.d t.s).2 = s at *
  replace hs : s = 1 ∨ s = 2 := hs
  simp only [ex8, List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hs with rfl | rfl <;> cases d <;> simp [Ctl.p]

/-- 여벌 하나하나를 만든 출구. 맨 위의 것부터 적는다. -/
def Stk (ex : List Ctl) (L : List (Ctl × Nat)) : List Ctl → Prop
  | [] => True
  | f :: F => (∃ i, i ≤ F.length + 1 ∧ (f, i) ∈ L) ∧ f ∈ ex ∧ f ∉ F ∧ Stk ex L F
theorem Stk.mono {ex L L'} (h : ∀ x ∈ L, x ∈ L') : ∀ {F}, Stk ex L F → Stk ex L' F
  | [], _ => trivial
  | _ :: _, ⟨⟨i, a, b⟩, c, d, e⟩ => ⟨⟨i, a, h _ b⟩, c, d, e.mono h⟩
theorem Stk.nd {ex L} : ∀ {F}, Stk ex L F → F.Nodup ∧ ∀ x ∈ F, x ∈ ex ∧ ∃ i, i ≤ F.length ∧ (x, i) ∈ L
  | [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | f :: F, ⟨⟨i, a, b⟩, c, d, e⟩ => by
    obtain ⟨h1, h2⟩ := e.nd
    refine ⟨List.nodup_cons.2 ⟨d, h1⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨c, i, a, b⟩
    · obtain ⟨u, i, v, w⟩ := h2 x hx; exact ⟨u, i, by simp only [List.length_cons]; omega, w⟩

theorem slot_cap (Ln : Lone g q) : ∀ N L F k j m, 2 * (64 - L.length) + j < N → S g c k j m z → V g c L k j → L.Nodup → (∀ e i, (e, i) ∈ L → e ∈ ex8 g q ∧ 1 ≤ i ∧ i ≤ 8) → F.length = j → Stk (ex8 g q) L F →
    2 * m ≤ j + (64 - (L.length : Int)) := by
  intro N; induction N with
  | zero => intro L F k j m h; omega
  | succ N ih =>
    intro L F k j m hN h v nd hL hF hS
    have hlen : ∀ L : List (Ctl × Nat), L.Nodup → (∀ e i, (e, i) ∈ L → e ∈ ex8 g q ∧ 1 ≤ i ∧ i ≤ 8) → L.length ≤ 64 := fun L nd hL => by
      have := (Card.list ((ex8 g q).flatMap fun e => (List.range 9).tail.map fun i => (e, i))).len L nd (by
        rintro ⟨e, i⟩ he
        obtain ⟨a, b, c⟩ := hL e i he
        refine List.mem_flatMap.2 ⟨e, a, List.mem_map.2 ⟨i, ?_, rfl⟩⟩
        have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      exact this
    have l1 := hlen L nd hL
    obtain ⟨t, h1, h2 | h2 | h2⟩ := h.ev
    · have d : Dr g k (next g t true) := ⟨t, h1, h2, rfl⟩
      obtain ⟨s, v', no⟩ := h.dd v d
      have he := ex8_mem Ln s.r h2
      obtain ⟨n1, n2⟩ := hS.nd
      have hn : next g t true ∉ F := fun hf => by obtain ⟨_, i, a, b⟩ := n2 _ hf; have := no i b; omega
      have h8 := (Card.list (ex8 g q)).len (next g t true :: F) (List.nodup_cons.2 ⟨hn, n1⟩) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact he
        · exact (n2 x hx).1)
      have h8 : F.length + 1 ≤ 8 := h8
      have nd' : ((next g t true, j+1) :: L).Nodup := List.nodup_cons.2 ⟨fun hf => by have := no _ hf; omega, nd⟩
      have hL' : ∀ e i, (e, i) ∈ (next g t true, j+1) :: L → e ∈ ex8 g q ∧ 1 ≤ i ∧ i ≤ 8 := fun e i hx => by
        rcases List.mem_cons.1 hx with hx | hx
        · cases hx; exact ⟨he, by omega, by omega⟩
        · exact hL e i hx
      have l2 := hlen _ nd' hL'
      simp only [List.length_cons] at l2
      have := ih _ (next g t true :: F) _ _ _ (by simp only [List.length_cons]; omega) s v' nd' hL' (by simp [hF])
        ⟨⟨j+1, by omega, List.mem_cons_self ..⟩, he, hn, hS.mono fun x hx => List.mem_cons_of_mem _ hx⟩
      simp only [List.length_cons] at this; omega
    · have o : Or' g k t := ⟨h1, h2⟩
      rcases j with _ | _ | j
      · have := h.o0 o; omega
      · have := h.o1 o; omega
      · obtain ⟨m', rfl, s, v'⟩ := h.o2 v o
        match F, hF, hS with
        | a :: b :: F, hF, ⟨_, _, _, _, _, _, hS⟩ =>
          have := ih L F _ _ _ (by omega) s v' nd hL (by simpa using hF) hS; omega
    · have o : Pr g k t := ⟨h1, h2⟩
      cases j with
      | zero => have := h.p0 o; omega
      | succ j =>
        obtain ⟨s, v'⟩ := h.p1 v o
        match F, hF, hS with
        | a :: F, hF, ⟨_, _, _, hS⟩ =>
          have := ih L F _ _ _ (by omega) s v' nd hL (by simpa using hF) hS; omega
/-- **`ㅃ` 이 한 칸이면, 값 하나를 다루는 동안 32 이하로 는다.** -/
theorem slot32 (Ln : Lone g q) (h : S g c k 0 m z) : m ≤ 32 := by
  have := slot_cap Ln _ [] [] k 0 m (Nat.lt_succ_self _) h (fun _ _ h => nomatch h) List.nodup_nil (fun _ _ h => nomatch h) rfl trivial
  simp at this; omega

/-! ### 찍은 수를 기억하는 길 -/

/-- 값 하나를 다루고 다음 값을 y 에서 시작한다. -/
inductive SlotE (g : List (List Char)) : Pt → Int → Pt → Prop where
  | e {x y u} : Sl g x y u → ke g x.c x.k x.j = none → SlotE g x u y
  | s {x y u m z} : Sl g x y u → ke g x.c x.k x.j = some (y.k, y.j) → y.c = x.c → SlotE g y m z → SlotE g x (u + m) z
theorem SlotE.slot {x m y} (h : SlotE g x m y) : Slot g x m y.k := by
  induction h with
  | e s a => exact .e s a
  | s s a b _ ih => exact .s s a b ih
theorem Slot.toE {x m z} (h : Slot g x m z) : ∃ y, y.k = z ∧ SlotE g x m y := by
  induction h with
  | e s a => exact ⟨_, rfl, .e s a⟩
  | s s a b _ ih => obtain ⟨y, h1, h2⟩ := ih; exact ⟨y, h1, .s s a b h2⟩
theorem SlotE.j0 {x m y} (h : SlotE g x m y) : y.j = 0 := by
  induction h with
  | e s a => rcases s.ke with ⟨b, _⟩ | ⟨_, b, _⟩; rw [a] at b; cases b; exact b
  | s _ _ _ _ ih => exact ih
/-- 끝나는 자리에서 찍은 수는 정해져 있다. -/
theorem Sl.det0 {x y y' u u'} (h : Sl g x y u) (h' : Sl g x y' u') (e : Wall.ke g x.c x.k x.j = none) : u = u' ∧ y.b = y'.b ∧ y.k = y'.k := by
  cases h with
  | st h => rcases h with h | h | h <;> simp [Wall.ke, h] at e
  | _ h => cases h' with
    | st h' => rcases h' with h' | h' | h' <;> (rw [h] at h'; cases h')
    | _ h' => first | (rw [h] at h'; cases h'; done) | exact ⟨rfl, rfl, rfl⟩ | (exfalso; simp [Wall.ke, h] at e; done)
/-- 다음 값의 종류는 아무것이나 된다. -/
theorem Sl.any {x y u} (h : Sl g x y u) (e : Wall.ke g x.c x.k x.j = none) (c' : Bool) : Sl g x ⟨y.b, y.k, 0, c'⟩ u := by
  cases h with
  | st h => rcases h with h | h | h <;> simp [Wall.ke, h] at e
  | p0 h => exact .p0 h
  | b0 h => exact .b0 h
  | r0 h => exact .r0 h
  | a1 h => exact .a1 h
  | a0 h => exact .a0 h
  | _ h => exfalso; simp [Wall.ke, h] at e
theorem SlotE.any {x m y} (h : SlotE g x m y) (c' : Bool) : SlotE g x m ⟨y.b, y.k, 0, c'⟩ := by
  induction h with
  | e s a => exact .e (s.any a c') a
  | s s a b _ ih => exact .s s a b ih
theorem SlotE.det {x m m' y y'} (h : SlotE g x m y) (h' : SlotE g x m' y') : m = m' ∧ y.b = y'.b ∧ y.k = y'.k := by
  induction h generalizing m' y' with
  | e s a => cases h' with
    | e s' _ => exact s.det0 s' a
    | s s' a' _ _ => rw [a] at a'; cases a'
  | s s a b _ ih => cases h' with
    | e s' a' => rw [a] at a'; cases a'
    | s s' a' b' h' =>
      obtain ⟨rfl, rfl⟩ := s.det s' (by rw [a]; exact fun h => nomatch h)
      obtain ⟨rfl, h⟩ := ih h'; exact ⟨rfl, h⟩

/-- 값 n 개를 차례로 다루는 동안 느는 양의 합 -/
inductive W (g : List (List Char)) : Nat → Pt → Int → Prop where
  | z {x} : W g 0 x 0
  | s {n x m y t} : x.j = 0 → Reach g x.k → Alive g x → SlotE g x m y → W g n y t → W g (n+1) x (m + t)

open Classical in
noncomputable def futW (g : List (List Char)) (b : Nat) (k : Ctl) : Nat → Int
  | 0 => 0
  | G+1 => if ∃ n c t, W g n ⟨b, k, 0, c⟩ t ∧ (G : Int) + 1 ≤ t then G + 1 else futW g b k G
open Classical in
noncomputable def potW (g : List (List Char)) (G : Nat) (x : Pt) : Int := if h : ∃ p : Int × Pt, SlotE g x p.1 p.2 then h.choose.1 + futW g h.choose.2.b h.choose.2.k G + 1 else 0
theorem futW_rng {b k} : ∀ G : Nat, 0 ≤ futW g b k G ∧ futW g b k G ≤ G
  | 0 => ⟨Int.le_refl _, Int.le_refl _⟩
  | G+1 => by have := futW_rng (b := b) (k := k) G; unfold futW; split <;> omega
theorem futW_ex {b k} : ∀ G : Nat, ∃ n c t, W g n ⟨b, k, 0, c⟩ t ∧ futW g b k G ≤ t
  | 0 => ⟨0, true, 0, .z, Int.le_refl _⟩
  | G+1 => by
    unfold futW; split
    · assumption
    · exact futW_ex G
theorem futW_le {b k n c t} (h : W g n ⟨b, k, 0, c⟩ t) : ∀ G : Nat, t ≤ G → t ≤ futW g b k G
  | 0, h' => h'
  | G+1, h' => by
    unfold futW; split
    · exact h'
    · rename_i hn
      exact futW_le h G (by have : ¬ (G : Int) + 1 ≤ t := fun q => hn ⟨n, c, t, h, q⟩; omega)
theorem potW_eq {G x m y} (h : SlotE g x m y) : potW g G x = m + futW g y.b y.k G + 1 := by
  unfold potW
  have hx : ∃ p : Int × Pt, SlotE g x p.1 p.2 := ⟨(m, y), h⟩
  rw [dif_pos hx]
  obtain ⟨a, b, c⟩ := hx.choose_spec.det h
  rw [a, b, c]
theorem Alive.slotE {x} (h : Alive g x) : ∃ m y, SlotE g x m y := by
  obtain ⟨m, z, h⟩ := h.slot; obtain ⟨y, _, h⟩ := h.toE; exact ⟨m, y, h⟩
theorem room_of_W {G : Nat} (h : ∀ n x t, W g n x t → t ≤ G) : Room g (G + 1) (potW g G) := by
  have key : ∀ {b k c}, Reach g k → Alive g ⟨b, k, 0, c⟩ → potW g G ⟨b, k, 0, c⟩ ≤ futW g b k G + 1 := by
    intro b k c hr ha
    obtain ⟨m, y, hs⟩ := ha.slotE
    rw [potW_eq hs]
    obtain ⟨n, c', t, h1, h2⟩ := futW_ex (g := g) (b := y.b) (k := y.k) G
    have w := W.s rfl hr ha (hs.any c') h1
    have := futW_le w G (h _ _ _ w); omega
  constructor
  · intro x hv ha
    obtain ⟨m, y, hs⟩ := ha.slotE
    have := hs.slot.rem.lo; have f1 := futW_rng (g := g) (b := y.b) (k := y.k) G
    refine ⟨by rw [potW_eq hs]; omega, fun hj => ?_⟩
    obtain ⟨b, k, j, c⟩ := x
    simp only at hj; subst hj
    have h1 : potW g G ⟨b, k, 0, c⟩ ≤ futW g b k G + 1 := key hv.reach ha
    have := futW_rng (g := g) (b := b) (k := k) G; show potW g G ⟨b, k, 0, c⟩ ≤ G + 1; omega
  · intro x y u hv s ha
    obtain ⟨m, z, hm⟩ := ha.slotE
    rcases s.ke with ⟨a, b⟩ | ⟨a, b, _⟩
    · rw [potW_eq hm, potW_eq (.s s a b hm)]; omega
    · rw [potW_eq (.e s a)]
      have hr := s.reach hv.reach
      obtain ⟨b', k, j, c⟩ := y
      simp only at b hr; subst b
      have := key hr ha; simp only; omega

/-! ### 찍지 않는 동안 -/

theorem kp_cons {c n k j k2 j2} (h : Kp g c (n+1) k j k2 j2) : ∃ k1 j1, ke g c k j = some (k1, j1) ∧ Kp g c n k1 j1 k2 j2 := by
  induction n generalizing k2 j2 with
  | zero => cases h with | s a e => cases a; exact ⟨_, _, e, .z⟩
  | succ n ih => cases h with | s a e => obtain ⟨k1, j1, b, d⟩ := ih a; exact ⟨k1, j1, b, .s d e⟩
theorem Kp.det {c n k j k1 j1 k2 j2} (h : Kp g c n k j k1 j1) (h' : Kp g c n k j k2 j2) : k1 = k2 ∧ j1 = j2 := by
  induction n generalizing k1 j1 k2 j2 with
  | zero => cases h; cases h'; exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases h with | s a e => cases h' with | s b e' =>
      obtain ⟨rfl, rfl⟩ := ih a b
      rw [e] at e'; cases e'; exact ⟨rfl, rfl⟩
/-- 길은 하나이므로, 먼저 지난 자리에서 나중 자리로 간다. -/
theorem Kp.sub {c n n' k j k1 j1 k2 j2} (h : Kp g c n k j k1 j1) (h' : Kp g c n' k j k2 j2) (hn : n ≤ n') : Kp g c (n' - n) k1 j1 k2 j2 := by
  induction n' generalizing k2 j2 with
  | zero =>
    obtain rfl : n = 0 := by omega
    obtain ⟨rfl, rfl⟩ := h.det h'; exact .z
  | succ n' ih =>
    by_cases e : n = n' + 1
    · subst e; obtain ⟨rfl, rfl⟩ := h.det h'; rw [Nat.sub_self]; exact .z
    · cases h' with | s a e' =>
        rw [show n' + 1 - n = (n' - n) + 1 by omega]; exact .s (ih a (by omega)) e'
theorem Sl.op {x y u} (h : Sl g x y u) : ∃ f, y.k = next g x.k f ∧ fetch g x.k ≠ .halt ∧ (y.b = x.b → fetch g x.k ≠ .printChr) := by
  cases h with
  | st h => exact ⟨true, rfl, by rcases h with h | h | h <;> rw [h] <;> decide, fun _ => by rcases h with h | h | h <;> rw [h] <;> decide⟩
  | pr h | r0 h => exact ⟨true, rfl, by rw [h]; decide, fun e => by simp at e⟩
  | br h | b0 h => exact ⟨_, rfl, by rw [h]; decide, fun _ => by rw [h]; decide⟩
  | _ h => exact ⟨true, rfl, by rw [h]; decide, fun _ => by rw [h]; decide⟩
theorem SlotE.b_le {x m y} (h : SlotE g x m y) : x.b ≤ y.b := by
  induction h with
  | e s _ => exact s.b_le
  | s s _ _ _ ih => exact Nat.le_trans s.b_le ih
/-- 살아 있는 채로 값 하나를 다 다루었으면 많아야 한 번 찍었다. -/
theorem SlotE.b1 {x m y} (h : SlotE g x m y) (ha : Alive g x) : y.b ≤ 1 := by
  induction h with
  | @e x y u s a =>
    cases ha with
    | here h' hb => cases s <;> first | exact hb | (rename_i h''; rw [h'] at h''; cases h'')
    | go s' ha' => rw [(s.det0 s' a).2.1]; exact ha'.b_le
  | s s a _ _ ih => exact ih (ha.keep s (by rw [a]; exact fun h => nomatch h))
/-- 찍지 않고 값 하나를 다루는 길: 그동안 지나는 자리는 `맣` 이 아니고, 어디서나 끝까지 간다. -/
structure Free (g : List (List Char)) (c : Bool) (k z : Ctl) (j : Nat) : Prop where
  no : ∀ n k' j', Kp g c n k j k' j' → fetch g k' ≠ .printChr
  to : ∀ n k' j', Kp g c n k j k' j' → Cp g k' z
theorem SlotE.free {x m y} (h : SlotE g x m y) (hb : y.b = x.b) : Free g x.c x.k y.k x.j := by
  induction h with
  | @e x y u s a =>
    obtain ⟨f, h1, h2, h3⟩ := s.op
    have key : ∀ n k' j', Kp g x.c n x.k x.j k' j' → k' = x.k := by
      intro n k' j' h
      cases n with
      | zero => cases h; rfl
      | succ n => obtain ⟨_, _, e, _⟩ := kp_cons h; rw [a] at e; cases e
    exact ⟨fun n k' j' h => by rw [key n k' j' h]; exact h3 hb, fun n k' j' h => by rw [key n k' j' h, h1]; exact .s f .z (h3 hb) h2⟩
  | @s x y u m z s a b h' ih =>
    have l1 := s.b_le; have l2 := h'.b_le
    have F := ih (by omega)
    obtain ⟨f, h1, h2, h3⟩ := s.op
    have hp := h3 (by omega)
    rw [b] at F
    refine ⟨fun n k' j' h => ?_, fun n k' j' h => ?_⟩
    · cases n with
      | zero => cases h; exact hp
      | succ n => obtain ⟨_, _, e, h⟩ := kp_cons h; rw [a] at e; cases e; exact F.no _ _ _ h
    · cases n with
      | zero => cases h; exact (Cp.s f .z hp h2).trans (by rw [← h1]; exact F.to 0 _ _ .z)
      | succ n => obtain ⟨_, _, e, h⟩ := kp_cons h; rw [a] at e; cases e; exact F.to _ _ _ h
theorem ke_op {c k j k' j'} (h : ke g c k j = some (k', j')) : ∃ f, k' = next g k f ∧ fetch g k ≠ .halt := by
  unfold ke at h
  cases e : fetch g k <;> simp only [e] at h <;> first
    | (cases h; exact ⟨_, rfl, by simp⟩)
    | (split at h; cases h; cases h; exact ⟨_, rfl, by simp⟩)
    | cases h
theorem Free.cp (F : Free g c k z j) {n k1 j1 n' k2 j2} (h : Kp g c n k j k1 j1) (h' : Kp g c n' k1 j1 k2 j2) : Cp g k1 k2 := by
  induction h' with
  | z => exact .z
  | s a e ih =>
    obtain ⟨f, rfl, h2⟩ := ke_op e
    exact .s f (ih h) (F.no _ _ _ (kp_trans h a)) h2

/-- 찍지 않고 값 n 개를 차례로 다루는 동안 느는 양의 합 -/
inductive WP (g : List (List Char)) : Nat → Ctl → Int → Prop where
  | z {k} : WP g 0 k 0
  | s {n c k m z t} : S g c k 0 m z → Free g c k z 0 → WP g n z t → WP g (n+1) k (m + t)

/-- 찍지 않는 동안 k 부터는 축 v 로만 나간다. -/
def Cl (g : List (List Char)) (v : Bool) (k : Ctl) : Prop := ∀ k', Cp g k k' → fetch g k' = .dup → (next g k' true).d.vert = v
theorem Cl.on {v} (h : Cl g v k) (hp : Cp g k z) : Cl g v z := fun k' a b => h k' (hp.trans a) b

variable (Ln : Lone g q) (H6 : ∀ v, T3 g v q → T3 g (!v) q → False)
include Ln
theorem lin2 {v n k t} (h : WkA g (fun k => k.d.vert = v) n k t) : t ≤ 2 := by
  obtain ⟨ch, w, a, b⟩ := Ln.s
  exact Judge.line2 (r := q.1) (c := q.2) (fun k hk => by have := Ln.u k hk; subst this; exact ⟨rfl, rfl⟩) Ln.d a b v h
theorem Cl.le2 {v n k t} (hc : Cl g v k) (h : WP g n k t) : t ≤ 2 := by
  refine lin2 Ln (v := v) (n := n) (k := k) ?_
  induction h with
  | z => exact .z
  | s s f _ ih => exact .s s (fun n k' j' hk hd => hc _ (f.cp .z hk) hd) (ih (hc.on (f.to 0 _ _ .z)))
include H6
/-- 축 v 로 나온 뒤 다른 축으로 나왔으면, 그 뒤로는 그 축뿐이다. -/
theorem closed {v p p'} (h1 : fetch g p = .dup) (h2 : (next g p true).d.vert = v) (h3 : Cp g (next g p true) p') (h4 : fetch g p' = .dup) (h5 : (next g p' true).d.vert = !v) : Cl g (!v) (next g p' true) := by
  intro k h6 h7
  have a := turn3 Ln h1 h3 h4 (by rw [h2, ← Ln.vert h4 true, h5])
  by_cases h8 : (next g k true).d.vert = !v
  · exact h8
  · have h8 : (next g k true).d.vert = !!v := by revert h8; cases (next g k true).d.vert <;> cases v <;> decide
    have b := turn3 Ln h4 h6 h7 (by rw [h5, ← Ln.vert h7 true, h8])
    rw [h2] at a; rw [h5] at b
    exact (H6 v a b).elim

/-- 앞에서 축 v 로 나온 적이 있으면 -/
theorem after {v p n k t} (h1 : fetch g p = .dup) (h2 : (next g p true).d.vert = v) (h3 : Cp g (next g p true) k) (h : WP g n k t) :
    WkA g (fun k => k.d.vert = v) n k t ∨ ∃ n1 t1 t2, WkA g (fun k => k.d.vert = v) n1 k t1 ∧ t ≤ t1 + 32 + t2 ∧ t2 ≤ 2 := by
  induction h with
  | z => exact .inl .z
  | @s n c k m z t s f w ih =>
    by_cases ho : Only g (fun k => k.d.vert = v) c k 0
    · rcases ih (h3.trans (f.to 0 _ _ .z)) with ih | ⟨n1, t1, t2, a, b, d⟩
      · exact .inl (.s s ho ih)
      · exact .inr ⟨_, _, t2, .s s ho a, by omega, d⟩
    · unfold Only at ho
      simp only [Classical.not_forall] at ho
      obtain ⟨n', p', j', hk, hd, hv⟩ := ho
      have hv : (next g p' true).d.vert = !v := by revert hv; cases (next g p' true).d.vert <;> cases v <;> decide
      have cl := closed Ln H6 h1 h2 (h3.trans (f.cp .z hk)) hd hv
      have := (cl.on (f.to _ _ _ (.s hk (by simp [ke, hd]) : Kp g c (n'+1) k 0 _ (j'+1)))).le2 Ln w
      exact .inr ⟨0, 0, t, .z, by have := slot32 Ln s; omega, this⟩

/-- **찍지 않는 동안 느는 양의 합은 36 이하이다.** -/
theorem wp36 {n k t} (h : WP g n k t) : t ≤ 36 := by
  induction h with
  | z => omega
  | @s n c k m z t s f w ih =>
    by_cases hd : ∃ n' k' j', Kp g c n' k 0 k' j' ∧ fetch g k' = .dup
    · obtain ⟨n1, p, j1, hk, hp⟩ := hd
      obtain ⟨v, hv⟩ : ∃ v, (next g p true).d.vert = v := ⟨_, rfl⟩
      have hk1 : Kp g c (n1+1) k 0 (next g p true) (j1+1) := .s hk (by simp [ke, hp])
      have h32 := slot32 Ln s
      by_cases ho : Only g (fun k => k.d.vert = v) c k 0
      · rcases after Ln H6 hp hv (f.to _ _ _ hk1) w with h | ⟨n1, t1, t2, a, b, d⟩
        · have := lin2 Ln (.s s ho h); omega
        · have := lin2 Ln (.s s ho a); omega
      · unfold Only at ho
        simp only [Classical.not_forall] at ho
        obtain ⟨n2, p', j2, hk', hd, hv'⟩ := ho
        have hv' : (next g p' true).d.vert = !v := by revert hv'; cases (next g p' true).d.vert <;> cases v <;> decide
        have hk2 : Kp g c (n2+1) k 0 (next g p' true) (j2+1) := .s hk' (by simp [ke, hd])
        have : t ≤ 2 := by
          rcases Nat.lt_trichotomy n1 n2 with h | h | h
          · have cl := closed Ln H6 hp hv (f.cp hk1 (hk1.sub hk' (by omega))) hd hv'
            exact (cl.on (f.to _ _ _ hk2)).le2 Ln w
          · subst h
            obtain ⟨rfl, rfl⟩ := hk.det hk'
            exact absurd (hv.symm.trans hv') (by cases v <;> decide)
          · have cl := closed Ln H6 hd hv' (f.cp hk2 (hk2.sub hk (by omega))) hp (by rw [hv, Bool.not_not])
            exact (cl.on (f.to _ _ _ hk1)).le2 Ln w
        omega
    · have : m ≤ 0 := by
        obtain ⟨p, h1, h2 | h2 | h2⟩ := s.ev
        · obtain ⟨n, h⟩ := h1.kp (c := c) (j := 0); exact absurd ⟨n, p, 0, h, h2⟩ hd
        · have := s.o0 ⟨h1, h2⟩; omega
        · have := s.p0 ⟨h1, h2⟩; omega
      omega

/-- **값을 차례로 다루는 동안 느는 양의 합은 104 이하이다.** -/
theorem w104 {n x t} (h : W g n x t) : t ≤ 104 := by
  have key : ∀ {n x t}, W g n x t → WP g n x.k t ∨ ∃ n1 n2 t1 y t2, WP g n1 x.k t1 ∧ y.b = 1 ∧ W g n2 y t2 ∧ t ≤ t1 + 32 + t2 := by
    intro n x t h
    induction h with
    | z => exact .inl .z
    | @s n x m y t h0 hr ha he w ih =>
      have hs : S g x.c x.k 0 m y.k := ⟨hr, x.b, by rw [← h0]; exact ha, by rw [← h0]; exact he.slot⟩
      by_cases hb : y.b = x.b
      · have F := he.free hb
        rw [h0] at F
        rcases ih with ih | ⟨n1, n2, t1, y', t2, a, b, c, d⟩
        · exact .inl (.s hs F ih)
        · exact .inr ⟨_, n2, _, y', t2, .s hs F a, b, c, by omega⟩
      · have := he.b1 ha; have := he.b_le
        exact .inr ⟨0, n, 0, y, t, .z, by omega, w, by have := slot32 Ln hs; omega⟩
  have one : ∀ {n x t}, W g n x t → x.b = 1 → WP g n x.k t := by
    intro n x t h
    induction h with
    | z => exact fun _ => .z
    | @s n x m y t h0 hr ha he w ih =>
      intro hb
      have := he.b1 ha; have := he.b_le
      have F := he.free (by omega)
      rw [h0] at F
      exact .s ⟨hr, x.b, by rw [← h0]; exact ha, by rw [← h0]; exact he.slot⟩ F (ih (by omega))
  rcases key h with h | ⟨n1, n2, t1, y, t2, a, b, c, d⟩
  · have := wp36 Ln H6 h; omega
  · have := wp36 Ln H6 a; have := wp36 Ln H6 (one c b); omega
omit Ln H6

variable {src : List Char}

/-- **한글이 8자 이하이고 산술이 `타` 뿐이고 `ㅃ` 이 한 칸이면 풀이가 없다.** `ㅊ` 의 수와 모음, 나머지 글자, 배치에 조건이 없다. -/
theorem no_sub_one (h : SolM src) (h8 : hangulCount src ≤ 8) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) (h1 : ∀ k k', fetch (rows src) k = .dup → fetch (rows src) k' = .dup → k.p = k'.p) : False := by
  have hc : hangulCount src ≤ 2^20 := by omega
  -- 싸 를 `마` 로 바꾸어도 다른 명령은 그대로 있다
  have us : ∀ {o}, o ≠ .mov 0 → (∀ s0, Solves wrap64 s0 → Uses s0 o) → Uses src o := fun {o} hn hu => by
    obtain ⟨s0, h0, rfl⟩ := h
    obtain ⟨c, h1, h2⟩ := hu s0 h0
    exact ⟨_, List.mem_map_of_mem h1, by rw [Trash.tr_op, if_neg (by rw [h2]; exact hn)]; exact h2⟩
  obtain ⟨q, hq⟩ := hasop_of_uses (by decide) (us (by decide) fun _ h => need_dup h)
  have hd : fetch (rows src) ⟨q.1, q.2, .up, 1⟩ = .dup := by obtain ⟨ch, a, b⟩ := hq; unfold fetch; simp only [a]; exact b
  have hu : ∀ k, fetch (rows src) k = .dup → k.p = q := fun k hk => h1 k _ hk hd
  obtain ⟨ch, hch, _⟩ := id hq
  rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨w, hS⟩
  · exact no_dup_dir h hc hok (fun k hk => by have := hu k hk; subst this; exact ⟨rfl, rfl⟩) hch hF
  · have Ln : Lone (rows src) q := ⟨hu, hd, ch, w, hch, hS⟩
    exact no_room h hc hok (room_of_W (G := 104) fun n x t w => w104 Ln (fun v a b => by have := six Ln a b (us (by decide) fun _ h => need_halt h) (us (by decide) fun _ h => need_printChr h); omega) w) (by decide)

end Aheui.Wall
#print axioms Aheui.Wall.no_sub_one
