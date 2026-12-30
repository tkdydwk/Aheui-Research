import Machine
import Dad
/-! # 실제 격자에서 온 배치
  `타` 7자 코드의 배치(`Tile`)에서 탐색이 쓰는 `World` 를 만든다. 비행 하나는 배치의 줄 하나를 떠난 칸에서 본 것이다.
  그것이 탐색이 요구하는 관계 `World.Ok` 를 지키고, 실제 실행이 `World.mv` 를 따라 움직인다는 것을 보인다. -/
namespace Aheui

/-- 배치 T 와, 방향이 정해진 칸의 집합 m. o0 은 정해지지 않은 밯 에 처음 온 비행의 줄(세로인가)·걸음(두 칸인가)·방향이다. -/
structure Grid (g : List (List Char)) (m : Nat) where
  T : Tile .sub g
  hm : ∀ x < 5, m.testBit x = T.fm x
  o0 : Bool × Bool × Bool

variable {g : List (List Char)} {m : Nat}

/-- 축 v 에서 되돌리는가 -/
def Vw.bn (t : Vw) (v : Bool) : Bool := match t with | .slide a b => if v then b else a | .firm _ _ _ => false
def Grid.wd (G : Grid g m) : Wd := G.T.wd ⟨false, false⟩
/-- 비행 e 의 줄·걸음·방향 -/
def Grid.o (G : Grid g m) (e : Nat) : Bool × Bool × Bool := if e = 5 then G.o0 else (G.wd.ty e).out false false false true
/-- 비행 e 의 줄 -/
def Grid.ln (G : Grid g m) (e : Nat) : Rail := G.wd.J (G.o e).1 (cellOf e)
def Grid.world (G : Grid g m) : World := ⟨fun e => (G.ln e).face (G.o e).2.1 (G.o e).2.2 (cellOf e), fun e x => (G.wd.ty x).bn (G.o e).1⟩

theorem Grid.wok (G : Grid g m) : G.wd.Ok := G.T.wd_ok _
theorem used_firm {c} (h : c < 5) (hm : m.testBit c = true) : Used m c := .inl ⟨h, hm⟩
theorem used_cell {e} (h : Used m e) : cellOf e < 5 := by
  unfold cellOf; split
  · decide
  · rcases h with h | h; exact h.1; omega
theorem Grid.ln_ok (G : Grid g m) {e} (h : Used m e) : (G.ln e).Ok := G.wok.ok _ _ (used_cell h)
theorem Grid.ln_self (G : Grid g m) {e} (h : Used m e) : cellOf e ∈ (G.ln e).l.map Prod.fst := G.wok.self _ _ (used_cell h)
theorem Grid.ty_firm (G : Grid g m) {x} (h : x < 5) (hm : m.testBit x = true) : ∃ v s d, G.wd.ty x = .firm v s d := by
  rw [G.hm x h] at hm; exact ⟨_, _, _, by unfold Grid.wd Tile.wd; simp only [hm, if_true]; rfl⟩
theorem Grid.ty_slide (G : Grid g m) {x} (h : x < 5) (hm : m.testBit x = false) : ∃ a b, G.wd.ty x = .slide a b := by
  rw [G.hm x h] at hm; exact ⟨_, _, by unfold Grid.wd Tile.wd; simp only [hm, Bool.false_eq_true, if_false]; rfl⟩

/-- 서로 다른 두 칸을 함께 지나는 비행은 같은 줄에 있다 -/
theorem Grid.line (G : Grid g m) {e e'} (h : Used m e) (h' : Used m e') {x y} (hxy : x ≠ y) (h1 : x ∈ (G.ln e).l.map Prod.fst) (h2 : y ∈ (G.ln e).l.map Prod.fst)
    (h3 : x ∈ (G.ln e').l.map Prod.fst) (h4 : y ∈ (G.ln e').l.map Prod.fst) : (G.o e).1 = (G.o e').1 ∧ G.ln e = G.ln e' := by
  have hx := (G.ln_ok h).lt x h1
  have e1 := G.wok.line _ _ _ (used_cell h) h1
  have e2 := G.wok.line _ _ _ (used_cell h') h3
  have h2 : y ∈ (G.wd.J (G.o e).1 x).l.map Prod.fst := by rw [e1]; exact h2
  have h4 : y ∈ (G.wd.J (G.o e').1 x).l.map Prod.fst := by rw [e2]; exact h4
  have hv : (G.o e).1 = (G.o e').1 := by
    by_cases hv : (G.o e).1 = (G.o e').1
    · exact hv
    · have hv : (G.o e').1 = !(G.o e).1 := by revert hv; cases (G.o e).1 <;> cases (G.o e').1 <;> simp
      rw [hv] at h4; exact absurd h4 (G.wok.cross _ _ _ hx hxy h2)
  exact ⟨hv, by rw [hv] at e1; unfold Grid.ln; rw [hv]; exact e1.symm.trans e2⟩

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
  have mem : ∀ {e x}, x ∈ (G.world.S e).E ++ (G.world.S e).O → x ∈ (G.ln e).l.map Prod.fst := fun h => (Rail.face_mem ..).1 h
  refine ⟨fun e h => (G.ln_ok h).face _ _ _, fun e h => ?_, fun e e' hU hU' x y hxy h1 h2 h3 h4 => ?_, fun e e' t t' he he' hne hm hm' hd hd' ht ht' => ?_⟩
  · have := (G.ln_ok h).self (G.o e).2.1 (G.ln_self h)
    show _ ∈ (Rail.face _ _ _ _).E
    unfold Rail.face; split
    · exact this
    · exact List.mem_reverse.2 this
  · have := (G.line hU hU' hxy (mem h1) (mem h2) (mem h3) (mem h4)).1
    funext z; show Vw.bn _ _ = Vw.bn _ _; rw [this]
  · obtain ⟨d1, f2, f3⟩ := dad_shape hd
    obtain ⟨d2, _, _⟩ := dad_shape hd'
    have on : ∀ {e t}, (G.world.S e).Dad (!m.testBit 4) (G.world.b e 4) (G.world.b e) true e t → 3 ∈ (G.ln e).l.map Prod.fst ∧ 2 ∈ (G.ln e).l.map Prod.fst := by
      rintro e t ⟨_, _, _, _, a, b, _⟩; exact ⟨mem (hop_mem a), mem (hop_mem b)⟩
    have hU := used_firm he hm
    have hU' := used_firm he' hm'
    obtain ⟨hv, hl⟩ := G.line hU hU' (x := 3) (y := 2) (by decide) (on d1).1 (on d1).2 (on d2).1 (on d2).2
    have hb : G.world.b e' = G.world.b e := by funext z; show Vw.bn _ _ = Vw.bn _ _; rw [hv]
    rw [hb] at d2
    have hc : ∀ {e}, e < 5 → m.testBit e = true → e ∈ [0, 1, 4] := fun {e} h hm => cell3 h (fun h => by rw [h, f2] at hm; cases hm) (fun h => by rw [h, f3] at hm; cases hm)
    have h4 : ∀ {e}, m.testBit e = true → (!m.testBit 4) = true → e ≠ 4 := fun {e} hm h h' => by rw [← h', hm] at h; cases h
    have c5 : ∀ {e}, e < 5 → cellOf e = e := fun {e} h => if_neg (by omega)
    have b1 := G.ln_self hU; rw [c5 he] at b1
    have b2 := G.ln_self hU'; rw [c5 he', ← hl] at b2
    have d1 : ((G.ln e).face _ _ (cellOf e)).Dad _ _ _ true e t := d1
    have d2 : ((G.ln e').face _ _ (cellOf e')).Dad _ _ _ true e' t' := d2
    rw [c5 he] at d1; rw [c5 he', ← hl] at d2
    exact rail_dad (G.ln_ok hU) (hc he hm) (hc he' hm') (fun h => ⟨h4 hm h, h4 hm' h⟩) hne b1 b2 d1 d2 ht ht'

/-! ### 실제 실행은 `World` 를 따라 움직인다 -/

/-- 탐색의 자리를 배치의 자리로 -/
def Grid.ps (G : Grid g m) : Pos → Ps
  | .firm c => ⟨c, false, false, false⟩
  | .on e x δ => ⟨x, (G.o e).1, (G.o e).2.1, δ == (G.o e).2.2⟩
def Grid.Fit (G : Grid g m) : Pos → Prop
  | .firm c => c < 5 ∧ m.testBit c = true
  | .on e x _ => Used m e ∧ x < 5 ∧ m.testBit x = false ∧ x ∈ (G.ln e).l.map Prod.fst
/-- 실제 자리 k 가 배치 위의 자리 p 이다 -/
def Grid.At (G : Grid g m) (p : Pos) (k : Ctl) : Prop := G.Fit p ∧ k = G.T.k ⟨false, false⟩ (G.ps p)

/-- 비행 e 위의 칸 x 를 떠나 k' 에 닿은 뒤: 지나가는 상 을 건너뛰고 다음 칸에 닿거나 끝난다 -/
theorem Grid.chase (G : Grid g m) {e} (he : Used m e) {l : List Int} {i} : ∀ N n q f d T, n ≤ N → q.c < 5 → q.c ∈ (G.ln e).l.map Prod.fst →
    (G.wd.ty q.c).out q.v q.s q.d f = ((G.o e).1, (G.o e).2.1, d) → veval wrap64 g n (next g (G.T.k ⟨false, false⟩ q) f) 21 l i = some T →
    Stops wrap64 g (next g (G.T.k ⟨false, false⟩ q) f) ∨ ∃ y δ, (G.world.S e).hop (!m.testBit 4) (G.world.b e 4) (N+1) (d == (G.o e).2.2) q.c = some (y, δ) ∧ y < 5 ∧ y ∈ (G.ln e).l.map Prod.fst ∧
      To wrap64 g (next g (G.T.k ⟨false, false⟩ q) f) (G.T.k ⟨false, false⟩ (G.wd.at' y (G.o e).1 (G.o e).2.1 (δ == (G.o e).2.2))) := by
  intro N; induction N with
  | zero =>
    intro n q f d T hn _ _ _ h
    rw [Nat.le_zero.1 hn] at h; cases h
  | succ N ih =>
    intro n q f d T hn hq hl ho h
    rcases G.T.edge _ hq h with ⟨hs, _⟩ | ⟨p', hmv, _, hrun, _⟩
    · exact .inl hs
    have hmv : G.wd.mv q f = some p' := hmv
    have hJ : G.wd.J (G.o e).1 q.c = G.ln e := G.wok.line _ _ _ (used_cell he) hl
    unfold Wd.mv at hmv; simp only [ho, hJ] at hmv
    cases hy : (G.ln e).nxt (G.o e).2.1 d q.c with
    | none => rw [hy] at hmv; cases hmv
    | some y =>
      rw [hy] at hmv
      have hmv : G.wd.at' y (G.o e).1 (G.o e).2.1 d = p' := Option.some.inj hmv
      have hyl := rail_nxt_mem hy
      have hy5 := (G.ln_ok he).lt y hyl
      have dd : ∀ a b : Bool, ((a == b) == b) = a := by decide
      have h1 : (G.world.S e).nxt (d == (G.o e).2.2) q.c = some y := by
        show (Rail.face _ _ _ _).nxt _ _ = _
        rw [Rail.face_nxt, dd, ← hy]
        have := (G.ln_ok he).way (G.o e).2.1 q.c (cellOf e) d q.c
        rw [Bool.xor_false] at this; exact this
      have hto : To wrap64 g (next g (G.T.k ⟨false, false⟩ q) f) (G.T.k ⟨false, false⟩ p') := fun n l i T h => hrun n l i T h
      cases hc : (!m.testBit 4) && Nat.beq y 4 with
      | false =>
        refine .inr ⟨y, d == (G.o e).2.2, ?_, hy5, hyl, ?_⟩
        · unfold Shape.hop; rw [h1]; simp only; rw [hc, cond_false]
        · rw [dd, hmv]; exact hto
      | true =>
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hy4 : y = 4 := Nat.eq_of_beq_eq_true hc.2
        subst hy4
        obtain ⟨a, b, ht⟩ := G.ty_slide hy5 hc.1
        have hp : p' = ⟨4, (G.o e).1, (G.o e).2.1, d⟩ := by rw [← hmv]; unfold Wd.at'; rw [ht]
        subst hp
        have hf : fetch g (G.T.k ⟨false, false⟩ ⟨4, (G.o e).1, (G.o e).2.1, d⟩) = .sel 21 := G.T.fetch_k _ (p := ⟨4, _, _, _⟩) hy5
        have hst := to_step (w := wrap64) (g := g) (k := G.T.k ⟨false, false⟩ ⟨4, (G.o e).1, (G.o e).2.1, d⟩) fun l i => by rw [hf]; rfl
        obtain ⟨n1, a1, a2⟩ := hto _ _ _ _ h
        obtain ⟨n2, c1, c2⟩ := vstep' a2 (f := true) (s' := 21) (l' := l) (i' := i) (by rw [hf]; rfl)
        have ho' : (G.wd.ty 4).out (G.o e).1 (G.o e).2.1 d true = ((G.o e).1, (G.o e).2.1, d ^^ G.world.b e 4) := by
          show _ = (_, _, d ^^ (G.wd.ty 4).bn _); rw [ht]; simp [Vw.out, Vw.bn]
        rcases ih n2 ⟨4, _, _, d⟩ true _ T (by omega) hy5 hyl ho' c2 with hs | ⟨y, δ, b1, b2, b3, b4⟩
        · exact .inl (hs.back (hto.trans hst))
        · refine .inr ⟨y, δ, ?_, b2, b3, (hto.trans hst).trans b4⟩
          unfold Shape.hop; rw [h1]; simp only
          rw [hc.1] at b1 ⊢
          have sw : ((d ^^ G.world.b e 4) == (G.o e).2.2) = ((d == (G.o e).2.2) ^^ G.world.b e 4) := by cases d <;> cases G.world.b e 4 <;> cases (G.o e).2.2 <;> rfl
          rw [sw] at b1; exact b1

/-- **실제 실행은 `World.mv` 를 따라간다.** 명령을 마치고 f 쪽으로 떠난 실행이 끝까지 간다면, 다음 칸으로 가거나 그 전에 멈추거나 큐의 맨 앞을 찍는다.
어느 쪽인지, 어느 자리로 가는지는 큐와 입력에 상관없다. -/
theorem Grid.follow (G : Grid g m) {p k f l i n T} (hp : G.At p k) (h : veval wrap64 g n (next g k f) 21 l i = some T) :
    Stops wrap64 g (next g k f) ∨ ∃ p' k', G.world.mv m f p = some p' ∧ G.At p' k' ∧ To wrap64 g (next g k f) k' := by
  obtain ⟨hF, rfl⟩ := hp
  have fin : ∀ {e d}, Used m e → (G.ps p).c < 5 → (G.ps p).c ∈ (G.ln e).l.map Prod.fst → (G.wd.ty (G.ps p).c).out (G.ps p).v (G.ps p).s (G.ps p).d f = ((G.o e).1, (G.o e).2.1, d) →
      arr m e ((G.world.S e).mv (!m.testBit 4) (G.world.b e 4) (d == (G.o e).2.2) (G.ps p).c) = G.world.mv m f p →
      Stops wrap64 g (next g (G.T.k ⟨false, false⟩ (G.ps p)) f) ∨ ∃ p' k', G.world.mv m f p = some p' ∧ G.At p' k' ∧ To wrap64 g (next g (G.T.k ⟨false, false⟩ (G.ps p)) f) k' := by
    intro e d he h1 h2 h3 hmv
    rcases G.chase he n n _ f d T (Nat.le_refl _) h1 h2 h3 h with h4 | ⟨y, δ, b1, b2, b3, b4⟩
    · exact .inl h4
    · right
      rw [hop_mv b1] at hmv
      refine ⟨_, _, hmv.symm, ⟨?_, rfl⟩, ?_⟩
      · cases hy : m.testBit y with
        | true => exact ⟨b2, hy⟩
        | false => exact ⟨he, b2, hy, b3⟩
      · have : G.ps (bif m.testBit y then .firm y else .on e y δ) = G.wd.at' y (G.o e).1 (G.o e).2.1 (δ == (G.o e).2.2) := by
          unfold Wd.at'
          cases hy : m.testBit y with
          | true => obtain ⟨_, _, _, ht⟩ := G.ty_firm b2 hy; rw [ht]; rfl
          | false => obtain ⟨_, _, ht⟩ := G.ty_slide b2 hy; rw [ht]; rfl
        rw [this]; exact b4
  cases p with
  | firm c =>
    obtain ⟨hc, hm⟩ := hF
    obtain ⟨v, s, d, ht⟩ := G.ty_firm hc hm
    have hU := used_firm hc hm
    have c5 : cellOf c = c := if_neg (by omega)
    have ho : G.o c = (v, s, d) := by unfold Grid.o; rw [if_neg (by omega), ht]; simp [Vw.out]
    refine fin (e := c) (d := d ^^ !f) hU hc (by have := G.ln_self hU; rw [c5] at this; exact this) (by rw [ho]; show (G.wd.ty c).out _ _ _ _ = _; rw [ht]; rfl) ?_
    rw [ho]
    have : ((d ^^ !f) == d) = f := by cases d <;> cases f <;> rfl
    rw [this]; rfl
  | on e x δ =>
    obtain ⟨hU, hx, hm, hl⟩ := hF
    obtain ⟨a, b, ht⟩ := G.ty_slide hx hm
    refine fin (e := e) (d := ((δ == (G.o e).2.2) ^^ G.world.b e x) ^^ !f) hU hx hl (by show (G.wd.ty x).out _ _ _ _ = (_, _, (_ ^^ (G.wd.ty x).bn _) ^^ _); rw [ht]; rfl) ?_
    have : ((((δ == (G.o e).2.2) ^^ G.world.b e x) ^^ !f) == (G.o e).2.2) = (δ ^^ (G.world.b e x ^^ !f)) := by cases δ <;> cases (G.o e).2.2 <;> cases G.world.b e x <;> cases f <;> rfl
    rw [this]; rfl

end Aheui
#print axioms Aheui.Grid.ok
#print axioms Aheui.Grid.follow
