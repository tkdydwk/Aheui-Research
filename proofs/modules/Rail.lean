import Real
import Seven
/-! # 한 줄의 모양을 걸음 크기와 상관없이 적기
  `Flight` 의 모양은 떠난 칸과 걸음 크기마다 따로였다. 여기서는 한 줄에 글자의 순서와 저마다의 홀짝, 넘을 때의 홀짝을 한꺼번에 적는다(`Rail`).
  같은 줄을 한 칸 걸음으로 가든 두 칸 걸음으로 가든 같은 `Rail` 이 다음 글자를 정한다. 그래서 서로 맞지 않는 배치가 끼어들지 않는다.
  실제 격자에서 산술 a 를 쓰는 7자 코드의 한 걸음은 이런 줄들로 만든 `Wd` 의 한 걸음이다(`Tile.step`). `타` 와 `다` 가 함께 쓴다. -/
namespace Aheui

/-- 줄 하나: 앞에서부터 글자의 번호와 홀짝, 앞으로 넘어 닿는 자리와 뒤로 넘어 닿는 자리의 홀짝 -/
structure Rail where
  l : List (Nat × Bool)
  lo : Bool
  hi : Bool

/-- 글자 x 의 홀짝 -/
def parOf (x : Nat) : List (Nat × Bool) → Bool
  | [] => false
  | a :: t => if a.1 = x then a.2 else parOf x t

/-- x 에서 걸음 크기 s (참이면 두 칸) 로 떠날 때의 모양 -/
def Rail.shape (J : Rail) (s : Bool) (x : Nat) : Shape :=
  if s then ⟨(J.l.filter fun a => a.2 == parOf x J.l).map Prod.fst, (J.l.filter fun a => !(a.2 == parOf x J.l)).map Prod.fst, J.lo == parOf x J.l, J.hi == parOf x J.l⟩
  else ⟨J.l.map Prod.fst, [], true, true⟩
def Rail.nxt (J : Rail) (s f : Bool) (x : Nat) : Option Nat := (J.shape s x).nxt f x
def Rail.rev (J : Rail) : Rail := ⟨J.l.reverse, J.hi, J.lo⟩
/-- 번호가 겹치지 않고 5보다 작다 -/
structure Rail.Ok (J : Rail) : Prop where
  nd : (J.l.map Prod.fst).Nodup
  lt : ∀ x ∈ J.l.map Prod.fst, x < 5

theorem parOf_mem {x b} : ∀ {l : List (Nat × Bool)}, (l.map Prod.fst).Nodup → (x, b) ∈ l → parOf x l = b := by
  intro l; induction l with
  | nil => intro _ h; cases h
  | cons a t ih =>
    intro nd h
    have nd := List.nodup_cons.1 nd
    unfold parOf
    rcases List.mem_cons.1 h with e | h
    · subst e; exact if_pos rfl
    · rw [if_neg (fun e => nd.1 (by rw [e]; exact List.mem_map.2 ⟨_, h, rfl⟩))]; exact ih nd.2 h

theorem parOf_out {x} : ∀ {l : List (Nat × Bool)}, x ∉ l.map Prod.fst → parOf x l = false := by
  intro l; induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold parOf; rw [if_neg (fun e => h.1 e.symm)]; exact ih h.2

theorem parOf_rev {x} {l : List (Nat × Bool)} (nd : (l.map Prod.fst).Nodup) : parOf x l.reverse = parOf x l := by
  have nd' : (l.reverse.map Prod.fst).Nodup := by rw [List.map_reverse]; exact List.pairwise_reverse.2 (nd.imp fun h => h.symm)
  by_cases h : x ∈ l.map Prod.fst
  · obtain ⟨⟨y, b⟩, h1, h2⟩ := List.mem_map.1 h
    have h2 : y = x := h2
    subst h2
    rw [parOf_mem nd h1, parOf_mem nd' (List.mem_reverse.2 h1)]
  · rw [parOf_out h, parOf_out (by rw [List.map_reverse, List.mem_reverse]; exact h)]

theorem Rail.rev_nxt {J : Rail} (h : J.Ok) (s f x) : J.rev.nxt s f x = J.nxt s (!f) x := by
  have : J.rev.shape s x = (J.shape s x).flip := by
    unfold Rail.shape Rail.rev
    simp only [parOf_rev h.nd]
    cases s <;> simp [Shape.flip, List.filter_reverse, List.map_reverse]
  unfold Rail.nxt; rw [this, flip_nxt]
theorem Rail.Ok.rev {J : Rail} (h : J.Ok) : J.rev.Ok := by
  refine ⟨?_, fun x hx => h.lt x (by simpa [Rail.rev] using hx)⟩
  show (J.l.reverse.map Prod.fst).Nodup
  rw [List.map_reverse]; exact List.pairwise_reverse.2 (h.nd.imp fun h => h.symm)

theorem shape_nxt_mem {S : Shape} {f x y} (h : S.nxt f x = some y) : y ∈ S.E ∨ y ∈ S.O := by
  have am : ∀ {x z} {l : List Nat}, aft x l = some z → z ∈ l := by
    intro x z l; induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      intro h; unfold aft at h; split at h
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_head? h)
      · exact List.mem_cons_of_mem _ (ih h)
  have core : ∀ (E O : List Nat) (p : Bool), (if x ∈ E then (aft x E).or (if p then E.head? else O.head?) else (aft x O).or (if p then E.head? else O.head?)) = some y → y ∈ E ∨ y ∈ O := by
    intro E O p h
    have hd : (if p then E.head? else O.head?) = some y → y ∈ E ∨ y ∈ O := fun h => by
      cases p
      · exact .inr (List.mem_of_mem_head? h)
      · exact .inl (List.mem_of_mem_head? h)
    split at h
    · cases e : aft x E with
      | none => rw [e] at h; exact hd h
      | some z => rw [e] at h; cases h; exact .inl (am e)
    · cases e : aft x O with
      | none => rw [e] at h; exact hd h
      | some z => rw [e] at h; cases h; exact .inr (am e)
  cases f with
  | true => exact core S.E S.O S.pf h
  | false => have := core S.E.reverse S.O.reverse S.pb h; simpa using this
/-- 다음 글자도 그 줄 위에 있다 -/
theorem rail_nxt_mem {J : Rail} {s f x y} (h : J.nxt s f x = some y) : y ∈ J.l.map Prod.fst := by
  have hz := shape_nxt_mem h
  unfold Rail.shape at hz
  cases s with
  | false => simpa using hz
  | true =>
    simp only [if_true] at hz
    rcases hz with hz | hz <;> obtain ⟨a, h1, h2⟩ := List.mem_map.1 hz <;> exact List.mem_map.2 ⟨a, (List.mem_filter.1 h1).1, h2⟩

/-! ### 실제 줄 -/

/-- 줄 L 위의 자리에 I 로 번호를 매긴 것 -/
def railOf (L : Ln) (I : Nat → Option Nat) : Rail :=
  ⟨(List.range L.B).filterMap fun p => (I p).map fun x => (x, p % 2 == 1), L.lo % 2 == 1, L.hi % 2 == 1⟩

theorem rail_names (L : Ln) (I : Nat → Option Nat) : (railOf L I).l.map Prod.fst = pick L I 1 0 true := by
  unfold railOf pick
  rw [List.map_filterMap]
  congr 1; funext p
  rw [if_pos (by simp [Nat.mod_one])]
  cases I p <;> rfl

theorem rail_ok {L C I} (hL : L.In C) (N : Names L C I) : (railOf L I).Ok := by
  have h := shape_ok (s := 1) (e := 0) hL N
  have e : (shapeOf L I 1 0).E = pick L I 1 0 true := rfl
  refine ⟨?_, fun x hx => ?_⟩
  · rw [rail_names]; exact (List.nodup_append.1 h.nd).1
  · rw [rail_names] at hx; exact h.lt x (List.mem_append_left _ hx)

theorem rail_mem {L C I x} (hL : L.In C) (N : Names L C I) : x ∈ (railOf L I).l.map Prod.fst ↔ ∃ p, I p = some x := by
  rw [rail_names, mem_pick hL N]; simp [Nat.mod_one]

theorem rail_par {L C I p x} (hL : L.In C) (N : Names L C I) (h : I p = some x) : parOf x (railOf L I).l = (p % 2 == 1) := by
  refine parOf_mem (rail_ok hL N).nd ?_
  exact List.mem_filterMap.2 ⟨p, List.mem_range.2 (hL.top p (N.cell p x h)), by rw [h]; rfl⟩

theorem rail_shape {L C I p x} (hL : L.In C) (N : Names L C I) (h : I p = some x) (s : Bool) :
    (railOf L I).shape s x = shapeOf L I (if s then 2 else 1) p := by
  unfold Rail.shape
  rw [rail_par hL N h]
  have b2 : ∀ a b : Nat, ((a % 2 == 1) == (b % 2 == 1)) = (a % 2 == b % 2) := fun a b => by
    rcases Nat.mod_two_eq_zero_or_one a with e | e <;> rcases Nat.mod_two_eq_zero_or_one b with e' | e' <;> rw [e, e'] <;> rfl
  cases s with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    unfold shapeOf
    congr 1
    · rw [rail_names]; unfold pick; congr 1; funext q; simp [Nat.mod_one]
    · unfold pick
      symm; rw [List.filterMap_eq_nil_iff]
      intro q _; simp [Nat.mod_one]
    · simp [Nat.mod_one]
    · simp [Nat.mod_one]
  | true =>
    simp only [if_true]
    have key : ∀ b : Bool, ((railOf L I).l.filter fun a => (a.2 == (p % 2 == 1)) == b).map Prod.fst = pick L I 2 p b := fun b => by
      unfold railOf pick
      rw [List.filter_filterMap, List.map_filterMap]
      congr 1; funext q
      cases hq : I q with
      | none => simp
      | some y =>
        by_cases e : (q % 2 == p % 2) = b
        · rw [if_pos e]; rw [← b2] at e; simp only [Option.map_some, Option.filter, e]; simp
        · rw [if_neg e]; rw [← b2] at e; simp only [Option.map_some, Option.filter]; simp [e]
    unfold shapeOf
    congr 1
    · rw [← key true]; congr 2; funext a; cases (a.2 == (p % 2 == 1)) <;> rfl
    · rw [← key false]; congr 2; funext a; cases (a.2 == (p % 2 == 1)) <;> rfl
    · exact b2 _ _
    · exact b2 _ _

/-- **줄 하나가 두 가지 걸음의 다음 글자를 모두 정한다.** -/
theorem rail_nxt {L C I s p q x y f} (hL : L.In C) (N : Names L C I) (hx : I p = some x) (hy : I q = some y)
    (h : Hit L C (if s then 2 else 1) f p q) : (railOf L I).nxt s f x = some y := by
  unfold Rail.nxt; rw [rail_shape hL N hx s]
  exact shape_nxt hL N (by cases s <;> simp) hx hy h

/-! ### 배치 -/

/-- 모음: 방향이 정해져 있거나(세로인가, 두 칸인가, 앞쪽인가), 가로와 세로에서 되돌리는지만 정한다 -/
inductive Vw where
  | firm (v s d : Bool)
  | slide (h v : Bool)

/-- 떠나는 줄, 걸음, 방향. f 는 명령이 모음 방향으로 보내는가 -/
def Vw.out (v s d f : Bool) : Vw → Bool × Bool × Bool
  | .firm v' s' d' => (v', s', d' ^^ !f)
  | .slide a b => (v, s, (d ^^ (if v then b else a)) ^^ !f)

/-- 자리: 칸과, 거기에 온 줄(세로인가)·걸음(두 칸인가)·방향(앞쪽인가). 정해진 칸에서는 온 방향이 상관없으므로 모두 거짓으로 적는다. -/
structure Ps where
  c : Nat
  v : Bool
  s : Bool
  d : Bool
  deriving DecidableEq

/-- 배치: 칸 x 를 지나는 가로줄과 세로줄, 칸마다의 모음 -/
structure Wd where
  J : Bool → Nat → Rail
  ty : Nat → Vw

def Wd.at' (W : Wd) (c : Nat) (v s d : Bool) : Ps := match W.ty c with
  | .firm _ _ _ => ⟨c, false, false, false⟩
  | .slide _ _ => ⟨c, v, s, d⟩
def Wd.mv (W : Wd) (p : Ps) (f : Bool) : Option Ps :=
  let o := (W.ty p.c).out p.v p.s p.d f
  ((W.J o.1 p.c).nxt o.2.1 o.2.2 p.c).map fun y => W.at' y o.1 o.2.1 o.2.2

/-- 탐색이 쓰는 관계: 줄마다 번호가 겹치지 않고, 같은 줄이면 `Rail` 도 같고, 서로 다른 두 칸이 가로줄과 세로줄을 함께 쓰지 않는다 -/
structure Wd.Ok (W : Wd) : Prop where
  ok : ∀ v x, x < 5 → (W.J v x).Ok
  self : ∀ v x, x < 5 → x ∈ (W.J v x).l.map Prod.fst
  line : ∀ v x y, x < 5 → y ∈ (W.J v x).l.map Prod.fst → W.J v y = W.J v x
  cross : ∀ v x y, x < 5 → x ≠ y → y ∈ (W.J v x).l.map Prod.fst → y ∉ (W.J (!v) x).l.map Prod.fst

/-! ### 실제 코드 -/

/-- 번호 x 의 명령: ㅊ 0, 밯 1, 산술 a 2, ㅃ 3, 상 4 -/
def opB (a : Op) : Nat → Op | 0 => .br | 1 => .readChr | 2 => a | 3 => .dup | _ => .sel 21
def nmO (a : Op) : Op → Option Nat
  | .nop => none | .br => some 0 | .readChr => some 1 | .dup => some 3 | .sel 21 => some 4 | o => if o = a then some 2 else none
theorem nm_op {a o x} (h : nmO a o = some x) : x < 5 ∧ o = opB a x := by
  unfold nmO at h
  split at h <;> first | cases h; done | (cases h; exact ⟨by decide, rfl⟩) | (split at h <;> cases h; exact ⟨by decide, by assumption⟩)
/-- 칸 (r, c) 의 번호 -/
def nmAt (a : Op) (g : List (List Char)) (r c : Nat) : Option Nat :=
  match cellAt g r c with
  | none => none
  | some ch => nmO a (opOf ch)
def lnAt (a : Op) (g : List (List Char)) (v : Bool) (o p : Nat) : Option Nat := if v then nmAt a g p o else nmAt a g o p

theorem nm_hg {a g r c x} (h : nmAt a g r c = some x) : Hg g r c := by
  unfold nmAt at h
  split at h
  · cases h
  · rename_i ch e
    refine ⟨ch, e, ?_⟩
    cases hh : isHangul ch with
    | true => rfl
    | false => simp [opOf, hh, nmO] at h
theorem nm_lt {a g r c x} (h : nmAt a g r c = some x) : x < 5 := by
  unfold nmAt at h
  split at h
  · cases h
  · exact (nm_op h).1

/-- 격자 g 에서 다섯 칸의 자리, 글자, 모음 -/
structure Tile (a : Op) (g : List (List Char)) where
  r : Nat → Nat
  c : Nat → Nat
  ch : Nat → Char
  d : Nat → Dir
  s : Nat → Nat
  b : Nat → Bool → Bool
  fm : Nat → Bool
  lone : ∀ r c r' c' x, nmAt a g r c = some x → nmAt a g r' c' = some x → r = r' ∧ c = c'
  cell : ∀ x < 5, cellAt g (r x) (c x) = some (ch x)
  name : ∀ x < 5, nmAt a g (r x) (c x) = some x
  firm : ∀ x < 5, fm x = true → Firm (ch x) (d x) (s x)
  slide : ∀ x < 5, fm x = false → Slide (ch x) (b x)
  rest : ∀ r c ch, cellAt g r c = some ch → isHangul ch = true → nmAt a g r c = none → opOf ch = .halt ∨ opOf ch = .printChr

variable {a : Op} {g : List (List Char)}

theorem ln_names (G : Tile a g) (v o) : Names (lineOf g v o) (onLine g v o) (lnAt a g v o) := by
  cases v with
  | true => exact ⟨fun p x h => nm_hg (show nmAt a g p o = some x from h), fun p q x h h' => (G.lone _ _ _ _ x (show nmAt a g p o = some x from h) (show nmAt a g q o = some x from h')).1, fun p x h => nm_lt (show nmAt a g p o = some x from h)⟩
  | false => exact ⟨fun p x h => nm_hg (show nmAt a g o p = some x from h), fun p q x h h' => (G.lone _ _ _ _ x (show nmAt a g o p = some x from h) (show nmAt a g o q = some x from h')).2, fun p x h => nm_lt (show nmAt a g o p = some x from h)⟩

/-- 줄 (v, o) 의 `Rail` -/
def grail (a : Op) (g : List (List Char)) (v : Bool) (o : Nat) : Rail := railOf (lineOf g v o) (lnAt a g v o)
theorem grail_ok (G : Tile a g) (v o) : (grail a g v o).Ok := rail_ok (line_in g v o) (ln_names G v o)

/-- 칸 x 의, 축 v 에서의 줄 번호 -/
def Tile.off (G : Tile a g) (v : Bool) (x : Nat) : Nat := if v then G.c x else G.r x

theorem grail_mem (G : Tile a g) {v o x} : x ∈ (grail a g v o).l.map Prod.fst ↔ x < 5 ∧ G.off v x = o := by
  unfold grail
  rw [rail_mem (line_in g v o) (ln_names G v o)]
  constructor
  · rintro ⟨p, h⟩
    unfold lnAt at h; unfold Tile.off
    cases v with
    | true => have h := show nmAt a g p o = some x from h; exact ⟨nm_lt h, (G.lone _ _ _ _ x (G.name x (nm_lt h)) h).2⟩
    | false => have h := show nmAt a g o p = some x from h; exact ⟨nm_lt h, (G.lone _ _ _ _ x (G.name x (nm_lt h)) h).1⟩
  · rintro ⟨hx, rfl⟩
    cases v with
    | true => exact ⟨G.r x, G.name x hx⟩
    | false => exact ⟨G.c x, G.name x hx⟩

/-- 배치를 볼 때 가로세로를 바꾸는가(a), 첫 축의 앞뒤를 뒤집는가(r). 시작 방향을 하나로 맞추는 데 쓴다. -/
structure View2 where
  a : Bool
  r : Bool
def View2.x (V : View2) (v : Bool) : Bool := V.r && !v

def Tile.wd (G : Tile a g) (V : View2) : Wd :=
  ⟨fun v x => let j := grail a g (v ^^ V.a) (G.off (v ^^ V.a) x); if V.x v then j.rev else j,
   fun x => if G.fm x then .firm ((G.d x).vert ^^ V.a) (G.s x == 2) ((G.d x).fw ^^ V.x ((G.d x).vert ^^ V.a)) else .slide (G.b x V.a) (G.b x (!V.a))⟩

theorem Tile.names_wd (G : Tile a g) (V v x) {y} : y ∈ ((G.wd V).J v x).l.map Prod.fst ↔ y < 5 ∧ G.off (v ^^ V.a) y = G.off (v ^^ V.a) x := by
  have : y ∈ ((G.wd V).J v x).l.map Prod.fst ↔ y ∈ (grail a g (v ^^ V.a) (G.off (v ^^ V.a) x)).l.map Prod.fst := by
    unfold Tile.wd; simp only; split
    · show y ∈ (List.reverse _).map Prod.fst ↔ _
      rw [List.map_reverse, List.mem_reverse]
    · exact Iff.rfl
  rw [this, grail_mem G]

theorem Tile.wd_ok (G : Tile a g) (V : View2) : (G.wd V).Ok := by
  refine ⟨fun v x _ => ?_, fun v x hx => (G.names_wd V v x).2 ⟨hx, rfl⟩, fun v x y _ h => ?_, fun v x y hx hne h h' => ?_⟩
  · unfold Tile.wd; simp only; split
    · exact (grail_ok G _ _).rev
    · exact grail_ok G _ _
  · have := ((G.names_wd V v x).1 h).2
    unfold Tile.wd; simp only [this]
  · obtain ⟨hy, h1⟩ := (G.names_wd V v x).1 h
    have h2 := ((G.names_wd V (!v) x).1 h').2
    have : G.r y = G.r x ∧ G.c y = G.c x := by
      unfold Tile.off at h1 h2
      cases v <;> cases ha : V.a <;> simp [ha] at h1 h2 <;> exact ⟨by assumption, by assumption⟩
    have e := G.name y hy
    rw [this.1, this.2, G.name x hx] at e
    exact hne (Option.some.inj e)

/-- 방향 하나를 되살린다: 세로인가, 앞쪽인가 -/
def dirOf (v f : Bool) : Dir := if v then (if f then .down else .up) else (if f then .right else .left)
theorem dirOf_vert (v f) : (dirOf v f).vert = v := by cases v <;> cases f <;> rfl
theorem dirOf_fw (v f) : (dirOf v f).fw = f := by cases v <;> cases f <;> rfl
/-- 자리 p 의 실제 자리와 방향 -/
def Tile.k (G : Tile a g) (V : View2) (p : Ps) : Ctl := ⟨G.r p.c, G.c p.c, dirOf (p.v ^^ V.a) (p.d ^^ V.x p.v), if p.s then 2 else 1⟩

/-- 정해진 칸에서는 온 방향이 상관없다 -/
theorem Tile.next_firm (G : Tile a g) {x} (hx : x < 5) (h : G.fm x = true) {k k' : Ctl} (hr : k.r = G.r x) (hc : k.c = G.c x) (hr' : k'.r = G.r x) (hc' : k'.c = G.c x) (f) :
    next g k f = next g k' f := by
  have e := G.cell x hx
  unfold next
  rw [hr, hc, hr', hc', e]
  simp only [(G.firm x hx h).2]

theorem Tile.k_at (G : Tile a g) (V) {y v s d} (hy : y < 5) {k : Ctl} (hr : k.r = G.r y) (hc : k.c = G.c y) (hd : k.d = dirOf (v ^^ V.a) (d ^^ V.x v)) (hs : k.s = if s then 2 else 1) :
    (∀ f, next g k f = next g (G.k V ((G.wd V).at' y v s d)) f) ∧ fetch g k = fetch g (G.k V ((G.wd V).at' y v s d)) := by
  have hc0 : ((G.wd V).at' y v s d).c = y := by unfold Wd.at'; split <;> rfl
  refine ⟨fun f => ?_, by unfold fetch Tile.k; rw [hc0, hr, hc]⟩
  cases hm : G.fm y with
  | true => exact G.next_firm hy hm hr hc (by unfold Tile.k; rw [hc0]) (by unfold Tile.k; rw [hc0]) f
  | false =>
    have : (G.wd V).at' y v s d = ⟨y, v, s, d⟩ := by unfold Wd.at' Tile.wd; simp [hm]
    rw [this]
    have : k = G.k V ⟨y, v, s, d⟩ := by
      cases k; simp only at hr hc hd hs; subst hr; subst hc; subst hd; subst hs; rfl
    rw [this]

/-- 온 방향만 다르고 하는 일이 같은 두 자리의 실행은 같다 -/
theorem veval_same {w k k'} (h : ∀ f, next g k f = next g k' f) (hf : fetch g k = fetch g k') : ∀ n s l i, veval w g n k s l i = veval w g n k' s l i := by
  intro n; cases n with
  | zero => intros; rfl
  | succ n => intro s l i; simp only [veval, hf, h]

/-- 칸 x 의, 축 v 에서 본 줄 위의 자리 -/
def Tile.psn (G : Tile a g) (v : Bool) (x : Nat) : Nat := if v then G.r x else G.c x

/-- **실제 한 걸음은 줄 위의 한 걸음이다.** 칸을 f 쪽으로 떠나 처음 만나는 글자는 배치가 말하는 줄에 있다. -/
theorem Tile.hit (G : Tile a g) (V : View2) {p : Ps} (hp : p.c < 5) {f k'} (hl : Land g (next g (G.k V p) f) k') {v s d} (ho : ((G.wd V).ty p.c).out p.v p.s p.d f = (v, s, d)) :
    k'.oth = G.off (v ^^ V.a) p.c ∧ k'.d = dirOf (v ^^ V.a) (d ^^ V.x v) ∧ k'.s = (if s then 2 else 1) ∧
    Hit (lineOf g (v ^^ V.a) (G.off (v ^^ V.a) p.c)) (onLine g (v ^^ V.a) (G.off (v ^^ V.a) p.c)) (if s then 2 else 1) (d ^^ V.x v) (G.psn (v ^^ V.a) p.c) k'.pos := by
  have hcell : cellAt g (G.k V p).r (G.k V p).c = some (G.ch p.c) := G.cell p.c hp
  have e : next g (G.k V p) f = leave g (G.r p.c) (G.c p.c) (dirOf (v ^^ V.a) (d ^^ V.x v)) (if s then 2 else 1) := by
    rw [next_leave hcell]
    have flipd : ∀ (D : Dir) (b : Bool), (if f then D else D.rev) = dirOf D.vert (D.fw ^^ !f) := fun D _ => by cases D <;> cases f <;> rfl
    rw [flipd _ true]
    cases hm : G.fm p.c with
    | true =>
      have hf := G.firm p.c hp hm
      simp only [Tile.wd, hm, if_true, Vw.out, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl⟩ := ho
      simp only [hf.2]
      congr 1
      · obtain ⟨a, r⟩ := V
        cases (G.d p.c).vert <;> cases (G.d p.c).fw <;> cases f <;> cases a <;> cases r <;> rfl
      · rcases hf.1 with e | e <;> rw [e] <;> rfl
    | false =>
      have hb := G.slide p.c hp hm
      simp only [Tile.wd, hm, Bool.false_eq_true, if_false, Vw.out, Prod.mk.injEq] at ho
      obtain ⟨rfl, rfl, rfl⟩ := ho
      rw [hb]
      simp only [Tile.k, dirOf_vert]
      congr 1
      generalize G.b p.c = b
      obtain ⟨a, r⟩ := V
      cases ht : b true <;> cases hf : b false <;> cases p.v <;> cases p.d <;> cases f <;> cases a <;> cases r <;> simp [dirOf, Dir.vert, Dir.fw, Dir.rev, View2.x, ht, hf]
  rw [e] at hl
  obtain ⟨h1, h2, h3, h4⟩ := land_hit hl
  rw [dirOf_vert, dirOf_fw] at h4
  have hoth : k'.oth = G.off (v ^^ V.a) p.c := by
    rw [← h3]; unfold Ctl.oth Tile.off; simp only [dirOf_vert]
  rw [hoth] at h4
  refine ⟨hoth, h1, h2, ?_⟩
  have : (Ctl.mk (G.r p.c) (G.c p.c) (dirOf (v ^^ V.a) (d ^^ V.x v)) (if s then 2 else 1)).pos = G.psn (v ^^ V.a) p.c := by
    unfold Ctl.pos Tile.psn; simp only [dirOf_vert]
  rw [this] at h4; exact h4

/-- **실제 한 걸음.** 칸을 f 쪽으로 떠나 처음 만나는 글자가 다섯 칸 가운데 하나이면, 그 칸은 배치의 한 걸음이 준다. -/
theorem Tile.step (G : Tile a g) (V : View2) {p : Ps} (hp : p.c < 5) {f k' y} (hl : Land g (next g (G.k V p) f) k') (hy : nmAt a g k'.r k'.c = some y) :
    ∃ p', (G.wd V).mv p f = some p' ∧ p'.c = y ∧ y < 5 ∧ ∀ n s l i, veval wrap64 g n k' s l i = veval wrap64 g n (G.k V p') s l i := by
  have hy5 := nm_lt hy
  obtain ⟨v, s, d, ho⟩ : ∃ v s d, ((G.wd V).ty p.c).out p.v p.s p.d f = (v, s, d) := ⟨_, _, _, rfl⟩
  obtain ⟨hoth, h1, h2, h4⟩ := G.hit V hp hl ho
  have hpos : lnAt a g (v ^^ V.a) (G.off (v ^^ V.a) p.c) (G.psn (v ^^ V.a) p.c) = some p.c := by
    unfold lnAt Tile.psn Tile.off
    cases (v ^^ V.a) <;> exact G.name p.c hp
  have hq : lnAt a g (v ^^ V.a) (G.off (v ^^ V.a) p.c) k'.pos = some y := by
    rw [← hoth]; unfold lnAt Ctl.pos Ctl.oth; rw [h1, dirOf_vert]
    cases (v ^^ V.a) <;> exact hy
  have key : (grail a g (v ^^ V.a) (G.off (v ^^ V.a) p.c)).nxt s (d ^^ V.x v) p.c = some y := rail_nxt (line_in g _ _) (ln_names G _ _) hpos hq h4
  have hJ : ((G.wd V).J v p.c).nxt s d p.c = some y := by
    unfold Tile.wd; simp only
    cases hx : V.x v with
    | true => rw [hx] at key; simp only [if_true]; rw [Rail.rev_nxt (grail_ok G _ _)]; simpa using key
    | false => rw [hx] at key; simp only [Bool.false_eq_true, if_false]; simpa using key
  refine ⟨(G.wd V).at' y v s d, ?_, by unfold Wd.at'; split <;> rfl, hy5, ?_⟩
  · unfold Wd.mv; rw [ho]; simp only; rw [hJ]; rfl
  · obtain ⟨a1, a2⟩ := G.lone _ _ _ _ y hy (G.name y hy5)
    obtain ⟨b1, b2⟩ := G.k_at V (v := v) (s := s) (d := d) hy5 a1 a2 h1 h2
    exact veval_same b1 b2

theorem Tile.fetch_k (G : Tile a g) (V) {p : Ps} (hp : p.c < 5) : fetch g (G.k V p) = opB a p.c := by
  have h1 := G.cell p.c hp
  have h2 := G.name p.c hp
  unfold nmAt at h2; rw [h1] at h2
  unfold fetch Tile.k; rw [h1]; exact (nm_op h2).2

/-- 자리 p 에서 큐 Q, 입력 I 로 시작한 실행이 n 걸음 안에 T 를 찍고 끝난다 -/
def Tile.Run (G : Tile a g) (V : View2) (n : Nat) (p : Ps) (Q : List Int) (I : List Char) (T : List Char) : Prop :=
  veval wrap64 g n (G.k V p) 21 Q I = some T

/-- p 를 f 쪽으로 떠나면 ㅎ 이나 맣 을 만나지 않고 p' 으로 간다. 처음 닿는 글자가 p' 의 칸이다. -/
def Tile.Clr (G : Tile a g) (V : View2) (p : Ps) (f : Bool) (p' : Ps) : Prop :=
  (G.wd V).mv p f = some p' ∧ p'.c < 5 ∧ (∀ n l i T, veval wrap64 g n (next g (G.k V p) f) 21 l i = some T → ∃ n', n' ≤ n ∧ G.Run V n' p' l i T) ∧
    ∃ k', Land g (next g (G.k V p) f) k' ∧ nmAt a g k'.r k'.c = some p'.c

/-- 떠난 실행이 끝난다면, ㅎ 이나 맣 에 닿았거나 다섯 칸 가운데 하나로 간다 -/
theorem Tile.edge (G : Tile a g) (V) {p : Ps} (hp : p.c < 5) {f n l i T} (h : veval wrap64 g n (next g (G.k V p) f) 21 l i = some T) :
    (Stops wrap64 g (next g (G.k V p) f) ∧ ∃ k', Land g (next g (G.k V p) f) k' ∧ nmAt a g k'.r k'.c = none ∧ Hg g k'.r k'.c) ∨ ∃ p', G.Clr V p f p' := by
  obtain ⟨k', hl⟩ := veval_land h
  cases e : nmAt a g k'.r k'.c with
  | none =>
    left
    have hh := land_hg hl
    obtain ⟨ch, h1, h2⟩ := land_hg hl
    have hf : fetch g k' = opOf ch := by unfold fetch; rw [h1]
    refine ⟨?_, k', hl, e, hh⟩
    rcases G.rest _ _ _ h1 h2 e with e | e
    · exact (halt_stops (hf.trans e)).back (land_to hl)
    · exact (print_stops (hf.trans e)).back (land_to hl)
  | some y =>
    right
    obtain ⟨p', h1, h2, h3, h4⟩ := G.step V hp hl e
    refine ⟨p', h1, h2 ▸ h3, fun n l i T h => ?_, k', hl, h2 ▸ e⟩
    obtain ⟨n', a, b⟩ := land_to (w := wrap64) hl _ _ _ _ h
    exact ⟨n', a, by unfold Tile.Run; rw [← h4]; exact b⟩

end Aheui
#print axioms Aheui.Tile.edge
#print axioms Aheui.Tile.step
#print axioms Aheui.Tile.wd_ok
