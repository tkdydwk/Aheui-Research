import Ends
import Early
import AddE
import WalkOk
/-! # 실제 `타` 7자 코드
  7자 풀이에는 다섯 칸이 하나씩 있고 나머지는 ㅎ 과 맣 이다. 거기서 `Grid` 를 만들고, 빈 큐로 `상` 을 지난 뒤의 실행이 풀이일 수 없음을 보인다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

def sevenL : List Op := [.halt, .printChr, .readChr, .br, .dup, .sel 21, .sub]

/-- `타` 를 쓰는 7자 코드의 꼴 -/
structure Board (src : List Char) : Prop where
  use : ∀ x ∈ sevenL, Uses src x
  only : ∀ x, Uses src x → x = .nop ∨ x ∈ sevenL
  len : hangulCount src ≤ 7

theorem Board.ne {x : Op} (h : x ∈ sevenL) : x ≠ .nop := by intro e; subst e; simp [sevenL] at h
theorem Board.okay (B : Board src) (k) : Okay [.sub] (fetch (rows src) k) := by
  unfold Okay
  rcases fetch_uses src k with e | e
  · exact .inl e
  · rcases B.only _ e with e | e
    · exact .inl e
    · simp only [sevenL, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e | e | e | e <;> rw [e] <;> simp [arith]

theorem board_of (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (hs : Uses src .sub) : Board src := by
  obtain ⟨o, ho, h1, h2⟩ := seven_only h h7
  have ho : o = .sub := by
    rcases ho with e | e
    · subst e; have := h2 _ hs; simp at this
    · exact e
  subst ho
  exact ⟨h1, h2, h7⟩

/-- 번호 x 의 칸이 있다 -/
theorem Board.place (B : Board src) {x} (hx : x < 5) : ∃ r c, nameAt (rows src) r c = some x := by
  have key : ∀ {o}, o ∈ sevenL → nameOf o = some x → ∃ r c, nameAt (rows src) r c = some x := fun {o} ho hn => by
    obtain ⟨p, ch, h1, h2⟩ := hasop_of_uses (Board.ne ho) (B.use o ho)
    exact ⟨p.1, p.2, by unfold nameAt; rw [h1]; simp only; rw [h2]; exact hn⟩
  match x, hx with
  | 0, _ => exact key (o := .br) (by simp [sevenL]) rfl
  | 1, _ => exact key (o := .readChr) (by simp [sevenL]) rfl
  | 2, _ => exact key (o := .sub) (by simp [sevenL]) rfl
  | 3, _ => exact key (o := .dup) (by simp [sevenL]) rfl
  | 4, _ => exact key (o := .sel 21) (by simp [sevenL]) rfl

theorem name_cell {r c x} (h : nameAt g r c = some x) : ∃ ch, cellAt g r c = some ch ∧ nameOf (opOf ch) = some x := by
  unfold nameAt at h
  cases e : cellAt g r c with
  | none => rw [e] at h; cases h
  | some ch => rw [e] at h; exact ⟨ch, rfl, h⟩

theorem name_inj {o o' : Op} {x} (h : nameOf o = some x) (h' : nameOf o' = some x) : o = o' := by
  rcases nameOf_op h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    rcases nameOf_op h' with ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩ | ⟨a, e'⟩ <;> first | (exact e.trans e'.symm) | (cases a)

theorem name_mem {o : Op} {x} (h : nameOf o = some x) : o ∈ sevenL := by
  rcases nameOf_op h with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp [sevenL]

theorem Board.lone (B : Board src) : Lone (rows src) := by
  intro r c r' c' x h h'
  obtain ⟨ch, h1, h2⟩ := name_cell h
  obtain ⟨ch', h1', h2'⟩ := name_cell h'
  have := cell_uniq (src := src) (L := sevenL) (by decide) (fun x hx => ⟨Board.ne hx, B.use x hx⟩) B.len (o := opOf ch) (p := (r, c)) (p' := (r', c')) (name_mem h2)
    ⟨ch, h1, rfl⟩ ⟨ch', h1', name_inj h2' h2⟩
  simpa using this

/-- 한글이 일곱 자뿐이면 빈 명령의 글자는 없다 -/
theorem Board.no_nop (B : Board src) {r c ch} (h : cellAt (rows src) r c = some ch) (hh : isHangul ch = true) : opOf ch ≠ .nop := by
  classical
  intro e
  obtain ⟨P, hP, hin⟩ := positions src
  let f : Op → Nat × Nat := fun x => if h : ∃ p, HasOp (rows src) x p then h.choose else (0, 0)
  have hf : ∀ x ∈ sevenL, HasOp (rows src) x (f x) := by
    intro x hx
    have h := hasop_of_uses (Board.ne hx) (B.use x hx)
    simp only [f, dif_pos h]; exact h.choose_spec
  have un : ∀ {x y q}, HasOp (rows src) x q → HasOp (rows src) y q → x = y := by
    rintro x y q ⟨c, a, b⟩ ⟨c', a', b'⟩; rw [a] at a'; cases a'; rw [← b, ← b']
  have hq : HasOp (rows src) .nop (r, c) := ⟨ch, h, e⟩
  have nd : ((r, c) :: sevenL.map f).Nodup := by
    refine List.nodup_cons.2 ⟨fun hm => ?_, ?_⟩
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact Board.ne hx (un (hf x hx) (e ▸ hq))
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.1 (by decide : sevenL.Nodup)).imp_of_mem ?_
      intro a b ha hb hab e
      exact hab (un (hf a ha) (e ▸ hf b hb))
  have := (Card.list P).len _ nd (by
    intro x hx
    rcases List.mem_cons.1 hx with e | e
    · subst e; exact hin r c ch h hh
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
      subst e
      obtain ⟨ch', a, b⟩ := hf y hy
      refine hin _ _ ch' a (isHangul_of_op ?_)
      rw [b]; exact Board.ne hy)
  have := B.len
  simp at this
  have h8 : ((r, c) :: sevenL.map f).length = 8 := rfl
  omega

theorem mask_of (b : Nat → Bool) : ∃ m < 32, ∀ x < 5, m.testBit x = b x := by
  have key : ∀ b0 b1 b2 b3 b4 : Bool, ∃ m, m < 32 ∧ Nat.testBit m 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧ m.testBit 3 = b3 ∧ m.testBit 4 = b4 := by decide
  obtain ⟨m, h, h0, h1, h2, h3, h4⟩ := key (b 0) (b 1) (b 2) (b 3) (b 4)
  refine ⟨m, h, fun x hx => ?_⟩
  match x, hx with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

/-- 코드에서 온 배치. 밯 에 처음 온 비행 T0 만 비워 둔다. -/
theorem Board.grid (B : Board src) : ∃ m < 32, ∀ T0 : Trip, (T0.s = 1 ∨ T0.s = 2) → lineName (rows src) T0.v T0.o T0.e = some 1 →
    ∃ G : Grid (rows src) m, G.T0 = T0 := by
  classical
  have h1 : ∀ x, ∃ p : Nat × Nat × Char, x < 5 → nameAt (rows src) p.1 p.2.1 = some x ∧ cellAt (rows src) p.1 p.2.1 = some p.2.2 := fun x => by
    by_cases hx : x < 5
    · obtain ⟨r, c, h⟩ := B.place hx
      obtain ⟨ch, h', _⟩ := name_cell h
      exact ⟨(r, c, ch), fun _ => ⟨h, h'⟩⟩
    · exact ⟨(0, 0, 'a'), fun h => absurd h hx⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice h1
  have h2 : ∀ x, ∃ v : Bool × Dir × Nat × (Bool → Bool), (v.1 = true → Firm (p x).2.2 v.2.1 v.2.2.1) ∧ (v.1 = false → Slide (p x).2.2 v.2.2.2) := fun x => by
    rcases vowel (p x).2.2 with ⟨d, s, h⟩ | ⟨b, h⟩
    · exact ⟨(true, d, s, fun _ => false), fun _ => h, (fun h => by cases h)⟩
    · exact ⟨(false, .up, 0, b), (fun h => by cases h), fun _ => h⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice h2
  obtain ⟨m, hm, hb⟩ := mask_of fun x => (v x).1
  refine ⟨m, hm, fun T0 h3 h4 => ⟨⟨B.lone, fun x => (p x).1, fun x => (p x).2.1, fun x => (p x).2.2, fun x => (v x).2.1, fun x => (v x).2.2.1, fun x => (v x).2.2.2, T0,
    fun x hx => (hp x hx).2, fun x hx => (hp x hx).1, fun x hx h => (hv x).1 ((hb x hx).symm.trans h), fun x hx h => (hv x).2 ((hb x hx).symm.trans h), h3, h4,
    fun r c ch h hh hn => ?_⟩, rfl⟩⟩
  obtain ⟨l, h5, h6⟩ : ∃ l ∈ rows src, ch ∈ l := by
    unfold cellAt at h
    split at h
    · cases h
    · rename_i l e; exact ⟨l, List.mem_of_getElem? e, List.mem_of_getElem? h⟩
  rcases B.only (opOf ch) ⟨ch, mem_rows h5 h6, rfl⟩ with e | e
  · exact absurd e (B.no_nop h hh)
  · have hn : nameOf (opOf ch) = none := by unfold nameAt at hn; rw [h] at hn; exact hn
    simp only [sevenL, List.mem_cons, List.not_mem_nil, or_false] at e
    rcases e with e | e | e | e | e | e | e
    · exact .inl e
    · exact .inr e
    all_goals rw [e] at hn; cases hn

/-! ### 빈 큐 -/

/-- 빈 큐로 k 에서 끝까지 가는 실행은 모두 k' 를 지난다 -/
def ToE (g : List (List Char)) (k k' : Ctl) : Prop := ∀ n i T, veval wrap64 g n k 21 [] i = some T → ∃ n', n' ≤ n ∧ veval wrap64 g n' k' 21 [] i = some T

/-- 큐가 비었으면 아무것도 찍지 않고 끝나거나 밯 에 이른다 -/
theorem empty_run (hok : ∀ k, Okay [.sub] (fetch g k)) : ∀ n k i T, (k.s = 1 ∨ k.s = 2) → veval wrap64 g n k 21 [] i = some T →
    T = [] ∨ ∃ k', nameAt g k'.r k'.c = some 1 ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := by
  intro n; induction n with
  | zero => intro k i T _ h; cases h
  | succ n ih =>
    intro k i T hs h
    have go : ∀ f, (∀ i, vexec wrap64 (fetch g k) 21 [] i = .ok f [] 21 [] i) → T = [] ∨ ∃ k', nameAt g k'.r k'.c = some 1 ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := fun f e => by
      have st : ToE g k (next g k f) := fun n i T h => by
        obtain ⟨m, h1, h2⟩ := vstep' h (e i); exact ⟨m, by omega, h2⟩
      have hs' : (next g k f).s = 1 ∨ (next g k f).s = 2 := by have := next_s12 (g := g) (k := k) (f := f) (by omega) (by omega); omega
      have h' : veval wrap64 g n (next g k f) 21 [] i = some T := by
        simp only [veval, e] at h
        cases e1 : veval wrap64 g n (next g k f) 21 [] i with
        | none => rw [e1] at h; cases h
        | some T' => rw [e1] at h; exact h
      rcases ih _ _ _ hs' h' with h | ⟨k', a, b, c⟩
      · exact .inl h
      · refine .inr ⟨k', a, b, fun n i T h => ?_⟩
        obtain ⟨n1, l1, h1⟩ := st n i T h
        obtain ⟨n2, l2, h2⟩ := c n1 i T h1
        exact ⟨n2, by omega, h2⟩
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, _⟩
    · exact go true fun i => by rw [e]; rfl
    · left; simp only [veval, e, vexec] at h; cases h; rfl
    · exact go false fun i => by rw [e]; rfl
    · exact go false fun i => by rw [e]; rfl
    · exact go false fun i => by rw [e]; rfl
    · right
      refine ⟨k, ?_, hs, fun n i T h => ⟨n, Nat.le_refl _, h⟩⟩
      obtain ⟨ch, h1, h2⟩ := hasop_fetch (by decide) e
      have h1 : cellAt g k.r k.c = some ch := h1
      unfold nameAt; rw [h1]; simp only; rw [h2]; rfl
    · exact go false fun i => by rw [e]; rfl
    · exact go true fun i => by rw [e]; rfl
    · simp at eA; exact go false fun i => by rw [eA]; rfl

/-- 앞의 몇 글자를 더 읽은 뒤의 입력들 -/
def Fam.up {r0 : Nat} (F : Fam r0) (r : Nat) (h : r0 ≤ r) (h4 : r ≤ 4) : Fam r where
  small := h4
  lo := F.lo
  hlo := F.hlo
  e := F.e
  odd := F.odd
  I := F.I
  Good := F.Good
  read := fun x hx i hi => F.read x hx i (Nat.le_trans h hi)
  tail := fun x x' hx hx' i hi => F.tail x x' hx hx' i (Nat.le_trans h hi)
  first := F.first
  det := fun x x' T hx hx' hg hg' i hf hi => F.det x x' T hx hx' hg hg' i hf (Nat.le_trans h hi)

/-- 탐색이 말하는 것 (`walks_fin`) -/
def Walked : Prop := ∀ m, m < 32 → ∀ rd, rd < 5 → ∀ W : World, W.Ok m → W.Fin m inp0 ⟨pos0 m, [], rd⟩

/-- **빈 큐로 시작한 실행은 풀이가 아니다.** -/
theorem empty_false (hW : Walked) (B : Board src) : ∀ d r0 (F : Fam r0) N k, r0 + d = 4 → (k.s = 1 ∨ k.s = 2) → Run (rows src) F N k [] r0 → False := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r0 F N k hd hs h
    obtain ⟨n, T, _, h1, h2⟩ := h F.lo on_lo
    obtain ⟨c, r, h3, _⟩ := F.first _ _ on_lo h2
    rcases empty_run B.okay n k _ T hs h1 with h | ⟨k', a, b, c⟩
    · rw [h] at h3; cases h3
    · obtain ⟨m, hm, hG⟩ := B.grid
      obtain ⟨G, hT⟩ := hG (tripOf k' k'.d k'.s) b ((lineName_pos (rows src) k').trans a)
      have R : Run (rows src) F N k' ([] : List Dat) r0 := fun x hx => by
        obtain ⟨n, T, g1, g2, g3⟩ := h x hx
        obtain ⟨n', g4, g5⟩ := c _ _ _ g2
        exact ⟨n', T, by omega, g5, g3⟩
      obtain ⟨p1, p2, p3⟩ := G.named a
      have hA : G.At (pos0 m) k' := by
        unfold pos0
        cases hb : m.testBit 1 with
        | true => exact ⟨p1, hb, p2, p3⟩
        | false =>
          refine ⟨.inr ⟨rfl, hb⟩, p1, hb, p2, p3, ?_⟩
          have : G.trip 5 = tripOf k' k'.d k'.s := (if_pos rfl).trans hT
          rw [this]; exact ⟨rfl, rfl, rfl, by show (k'.d.fw == k'.d.fw) = true; simp⟩
      have S : Tally r0 ⟨pos0 m, [], r0⟩ [] := by
        refine ⟨rfl, by simp, fun h => absurd rfl h, fun i => ⟨(fun h => by cases h), fun h => ?_⟩, fun _ => ?_, fun h => absurd rfl h, Nat.le_refl _⟩
        · have : i < r0 := h.2.2
          have := h.2.1; omega
        · show (pos0 m).cell = 1
          unfold pos0; cases m.testBit 1 <;> rfl
      obtain ⟨k2, rd, q1, q2, q3, q4⟩ := fin_false B.okay G S hA R (hW m hm r0 (by omega) _ G.ok)
      exact ih (4 - rd) (by omega) rd (F.up rd (by omega) (by omega)) N k2 (by omega) q1 q4

end Aheui
#print axioms Aheui.empty_false
