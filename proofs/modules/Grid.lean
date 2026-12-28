import Machine
import Dad
/-! # 실제 격자에서 온 배치
  다섯 칸(ㅊ 밯 타 ㅃ 상)이 놓인 자리와 모음에서 `World` 를 만들고, 그것이 탐색이 요구하는 관계 `World.Ok` 를 지킨다는 것을 보인다. -/
namespace Aheui

/-- 격자 g 에서 다섯 칸의 자리, 글자, 모음. m 은 방향이 정해진 칸의 집합이고, T0 은 정해지지 않은 밯 에 처음 온 비행이다. -/
structure Grid (g : List (List Char)) (m : Nat) where
  lone : Lone g
  r : Nat → Nat
  c : Nat → Nat
  ch : Nat → Char
  d : Nat → Dir
  s : Nat → Nat
  b : Nat → Bool → Bool
  T0 : Trip
  cell : ∀ x < 5, cellAt g (r x) (c x) = some (ch x)
  name : ∀ x < 5, nameAt g (r x) (c x) = some x
  firm : ∀ x < 5, m.testBit x = true → Firm (ch x) (d x) (s x)
  slide : ∀ x < 5, m.testBit x = false → Slide (ch x) (b x)
  s0 : T0.s = 1 ∨ T0.s = 2
  e0 : lineName g T0.v T0.o T0.e = some 1
  rest : ∀ r c ch, cellAt g r c = some ch → isHangul ch = true → nameAt g r c = none → opOf ch = .halt ∨ opOf ch = .printChr

variable {g : List (List Char)} {m : Nat}

def Grid.trip (G : Grid g m) (e : Nat) : Trip := if e = 5 then G.T0 else tripOf ⟨G.r e, G.c e, G.d e, G.s e⟩ (G.d e) (G.s e)
def Grid.world (G : Grid g m) : World := ⟨fun e => (G.trip e).shape g, fun e x => G.b x (G.trip e).v⟩

theorem Grid.trip_lt (G : Grid g m) {e} (h : e < 5) : G.trip e = tripOf ⟨G.r e, G.c e, G.d e, G.s e⟩ (G.d e) (G.s e) := if_neg (by omega)

/-- 떠난 칸은 그 줄 위에 있다 -/
theorem Grid.base (G : Grid g m) {e} (h : Used m e) : lineName g (G.trip e).v (G.trip e).o (G.trip e).e = some (cellOf e) := by
  rcases h with ⟨h, _⟩ | ⟨rfl, _⟩
  · rw [G.trip_lt h]
    have := lineName_pos g ⟨G.r e, G.c e, G.d e, G.s e⟩
    rw [G.name e h] at this
    rw [show cellOf e = e from if_neg (by omega)]
    exact this
  · exact G.e0
theorem Grid.step (G : Grid g m) {e} (h : Used m e) : (G.trip e).s = 1 ∨ (G.trip e).s = 2 := by
  rcases h with ⟨h, hm⟩ | ⟨rfl, _⟩
  · rw [G.trip_lt h]; exact (G.firm e h hm).1
  · exact G.s0

/-- 모양에 있는 번호는 그 줄 위에 있다 -/
theorem Grid.on (G : Grid g m) (T : Trip) {x} (h : x ∈ (T.shape g).E ++ (T.shape g).O) : x < 5 ∧ (if T.v then G.c x else G.r x) = T.o := by
  have hL := line_in g T.v T.o
  have hN := names G.lone T.v T.o
  have hx := (Trip.ok G.lone T).lt x h
  refine ⟨hx, ?_⟩
  have : ∃ p, lineName g T.v T.o p = some x := by
    have h : x ∈ (shapeOf (lineOf g T.v T.o) (lineName g T.v T.o) T.s T.e).E ++ (shapeOf (lineOf g T.v T.o) (lineName g T.v T.o) T.s T.e).O := by
      unfold Trip.shape at h
      cases hu : T.u with
      | true => rw [hu] at h; exact h
      | false =>
        have h : x ∈ (Shape.flip (shapeOf (lineOf g T.v T.o) (lineName g T.v T.o) T.s T.e)).E ++ (Shape.flip (shapeOf (lineOf g T.v T.o) (lineName g T.v T.o) T.s T.e)).O := by
          simpa [hu] using h
        simpa [Shape.flip] using h
    rcases List.mem_append.1 h with h | h <;> obtain ⟨p, h, _⟩ := (mem_pick hL hN).1 h <;> exact ⟨p, h⟩
  obtain ⟨p, h⟩ := this
  unfold lineName at h
  cases hv : T.v with
  | true => rw [hv] at h; exact ((G.lone _ _ _ _ x (G.name x hx) (show nameAt g p T.o = some x from h)).2)
  | false => rw [hv] at h; exact ((G.lone _ _ _ _ x (G.name x hx) (show nameAt g T.o p = some x from h)).1)

/-- 서로 다른 두 칸을 함께 지나는 비행은 같은 줄에 있다 -/
theorem Grid.line (G : Grid g m) {T T' : Trip} {x y} (hxy : x ≠ y) (h1 : x ∈ (T.shape g).E ++ (T.shape g).O) (h2 : y ∈ (T.shape g).E ++ (T.shape g).O)
    (h3 : x ∈ (T'.shape g).E ++ (T'.shape g).O) (h4 : y ∈ (T'.shape g).E ++ (T'.shape g).O) : T.v = T'.v ∧ T.o = T'.o := by
  obtain ⟨hx, a1⟩ := G.on T h1
  obtain ⟨hy, a2⟩ := G.on T h2
  have a3 := (G.on T' h3).2
  have a4 := (G.on T' h4).2
  have ne : ¬ (G.r x = G.r y ∧ G.c x = G.c y) := fun ⟨e1, e2⟩ => by
    have := G.name x hx; rw [e1, e2, G.name y hy] at this; exact hxy (Option.some.inj this).symm
  cases hv : T.v <;> cases hv' : T'.v <;> simp only [hv, hv', if_true, Bool.false_eq_true, if_false] at a1 a2 a3 a4 ⊢ <;>
    first | (constructor <;> first | trivial | omega) | (exfalso; exact ne ⟨by omega, by omega⟩)

theorem arr_on {e e' : Nat} {r x a} (h : arr m e r = some (.on e' x a)) : r = some (x, a) ∧ m.testBit x = false := by
  cases r with
  | none => cases h
  | some p =>
    obtain ⟨y, δ⟩ := p
    have h : some (bif m.testBit y then Pos.firm y else .on e y δ) = some (.on e' x a) := h
    cases g : m.testBit y with
    | true => rw [g] at h; cases h
    | false => rw [g] at h; cases h; exact ⟨rfl, g⟩
theorem arr_firm {e : Nat} {r t} (h : arr m e r = some (.firm t)) : ∃ a, r = some (t, a) := by
  cases r with
  | none => cases h
  | some p =>
    obtain ⟨y, δ⟩ := p
    have h : some (bif m.testBit y then Pos.firm y else .on e y δ) = some (.firm t) := h
    cases g : m.testBit y with
    | true => rw [g] at h; cases h; exact ⟨_, rfl⟩
    | false => rw [g] at h; cases h

theorem used_firm {c} (h : c < 5) (hm : m.testBit c = true) : Used m c := .inl ⟨h, hm⟩
theorem dad_shape {W : World} {e t} (h : W.Dad m e t) : (W.S e).Dad (!m.testBit 4) (W.b e 4) (W.b e) true e t ∧ m.testBit 2 = false ∧ m.testBit 3 = false := by
  obtain ⟨a, b, c, h1, h2, h3, h4⟩ := h
  obtain ⟨h1, f3⟩ := arr_on h1
  obtain ⟨h2, f2⟩ := arr_on h2
  obtain ⟨h3, _⟩ := arr_on h3
  obtain ⟨d, h4⟩ := arr_firm h4
  rw [Bool.not_true, Bool.xor_false] at h2 h3 h4
  exact ⟨⟨a, b, c, d, h1, h2, h3, h4⟩, f2, f3⟩

/-- **격자에서 온 배치는 탐색이 요구하는 관계를 지킨다.** -/
theorem Grid.ok (G : Grid g m) : G.world.Ok m := by
  refine ⟨fun e _ => Trip.ok G.lone _, fun e h => Trip.base G.lone _ (G.base h), fun e e' _ _ x y hxy h1 h2 h3 h4 => ?_, fun e e' t t' he he' hne hm hm' hd hd' ht ht' => ?_⟩
  · have := (G.line (T := G.trip e) (T' := G.trip e') hxy h1 h2 h3 h4).1
    funext z; show G.b z _ = G.b z _; rw [this]
  · obtain ⟨d1, f2, f3⟩ := dad_shape hd
    obtain ⟨d2, _, _⟩ := dad_shape hd'
    have on : ∀ {e t}, (G.world.S e).Dad (!m.testBit 4) (G.world.b e 4) (G.world.b e) true e t → 3 ∈ (G.world.S e).E ++ (G.world.S e).O ∧ 2 ∈ (G.world.S e).E ++ (G.world.S e).O := by
      rintro e t ⟨_, _, _, _, a, b, _⟩; exact ⟨hop_mem a, hop_mem b⟩
    obtain ⟨hv, ho⟩ := G.line (T := G.trip e) (T' := G.trip e') (x := 3) (y := 2) (by decide) (on d1).1 (on d1).2 (on d2).1 (on d2).2
    have hb : G.world.b e' = G.world.b e := by funext z; show G.b z _ = G.b z _; rw [hv]
    rw [hb] at d2
    have hU := used_firm he hm
    have hU' := used_firm he' hm'
    have hc : ∀ {e}, e < 5 → m.testBit e = true → e ∈ [0, 1, 4] := fun {e} h hm => cell3 h (fun h => by rw [h, f2] at hm; cases hm) (fun h => by rw [h, f3] at hm; cases hm)
    have h4 : ∀ {e}, m.testBit e = true → (!m.testBit 4) = true → e ≠ 4 := fun {e} hm h h' => by rw [← h', hm] at h; cases h
    have c5 : ∀ {e}, e < 5 → cellOf e = e := fun {e} h => if_neg (by omega)
    have b1 := G.base hU; rw [c5 he] at b1
    have b2 := G.base hU'; rw [c5 he'] at b2
    exact trip_dad G.lone hv ho (G.step hU) (G.step hU') (hc he hm) (hc he' hm') (fun h => ⟨h4 hm h, h4 hm' h⟩) hne b1 b2 d1 d2 ht ht'

end Aheui
#print axioms Aheui.Grid.ok
