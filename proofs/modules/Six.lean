import Rail
/-! # 여섯 칸의 배치
  `ㅊ 밯 타 ㅃ 상` 에 `ㅃ` 한 칸을 더한 여섯 칸이다. 둘째 `ㅃ` 의 번호는 5 이다. `Flight` 와 `Rail` 에서 칸이 여섯 개라는 것을 여섯 개로 바꾼 것이다. -/
namespace Aheui.Six

/-- 줄 위의 자리에 적힌 글자 번호. 같은 번호는 한 자리에만 있다. -/
structure Names (L : Ln) (C : Nat → Prop) (I : Nat → Option Nat) : Prop where
  cell : ∀ p x, I p = some x → C p
  one : ∀ p q x, I p = some x → I q = some x → p = q
  lt : ∀ p x, I p = some x → x < 6

theorem Bef.as {L C I} (N : Names L C I) (a b) (h : Bef I a b) : ¬ Bef I b a := by
  obtain ⟨p, q, h1, h2, h3⟩ := h
  rintro ⟨q', p', h1', h2', h3'⟩
  have := N.one _ _ _ h1 h2'; have := N.one _ _ _ h2 h1'; omega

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

/-- 번호 여섯 개가 겹치지 않게 놓인 모양 -/
structure Shape.Ok (S : Shape) : Prop where
  nd : (S.E ++ S.O).Nodup
  lt : ∀ x ∈ S.E ++ S.O, x < 6

theorem shape_ok {L C I s e} (hL : L.In C) (N : Names L C I) : Shape.Ok (shapeOf L I s e) := by
  have nd : ∀ b, (pick L I s e b).Nodup := fun b => (pick_pw L I s e b).imp fun {a b} h e => by
    subst e; exact Bef.as N _ _ h h
  refine ⟨List.nodup_append.2 ⟨nd true, nd false, fun a ha b hb e => ?_⟩, fun x hx => ?_⟩
  · subst e
    obtain ⟨p, h1, h2⟩ := (mem_pick hL N).1 ha
    obtain ⟨q, h3, h4⟩ := (mem_pick hL N).1 hb
    rw [N.one _ _ _ h1 h3, h4] at h2; cases h2
  · rcases List.mem_append.1 hx with h | h <;> obtain ⟨p, h1, _⟩ := (mem_pick hL N).1 h <;> exact N.lt p x h1

/-- 번호가 겹치지 않고 6보다 작다 -/
structure Rail.Ok (J : Rail) : Prop where
  nd : (J.l.map Prod.fst).Nodup
  lt : ∀ x ∈ J.l.map Prod.fst, x < 6

theorem Rail.rev_nxt {J : Rail} (h : Rail.Ok J) (s f x) : J.rev.nxt s f x = J.nxt s (!f) x := by
  have : J.rev.shape s x = (J.shape s x).flip := by
    unfold Rail.shape Rail.rev
    simp only [parOf_rev h.nd]
    cases s <;> simp [Shape.flip, List.filter_reverse, List.map_reverse]
  unfold Rail.nxt; rw [this, flip_nxt]
theorem Rail.Ok.rev {J : Rail} (h : Rail.Ok J) : Rail.Ok J.rev := by
  refine ⟨?_, fun x hx => h.lt x (by simpa [Rail.rev] using hx)⟩
  show (J.l.reverse.map Prod.fst).Nodup
  rw [List.map_reverse]; exact List.pairwise_reverse.2 (h.nd.imp fun h => h.symm)

theorem rail_ok {L C I} (hL : L.In C) (N : Names L C I) : Rail.Ok (railOf L I) := by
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

/-- 탐색이 쓰는 관계: 줄마다 번호가 겹치지 않고, 같은 줄이면 `Rail` 도 같고, 서로 다른 두 칸이 가로줄과 세로줄을 함께 쓰지 않는다 -/
structure Wd.Ok (W : Wd) : Prop where
  ok : ∀ v x, x < 6 → Rail.Ok (W.J v x)
  self : ∀ v x, x < 6 → x ∈ (W.J v x).l.map Prod.fst
  line : ∀ v x y, x < 6 → y ∈ (W.J v x).l.map Prod.fst → W.J v y = W.J v x
  cross : ∀ v x y, x < 6 → x ≠ y → y ∈ (W.J v x).l.map Prod.fst → y ∉ (W.J (!v) x).l.map Prod.fst

/-- 번호 x 의 명령: ㅊ 0, 밯 1, 타 2, ㅃ 3 과 5, 상 4 -/
def opB : Nat → Op | 0 => .br | 1 => .readChr | 2 => .sub | 4 => .sel 21 | _ => .dup
/-- 칸 (r, c) 의 번호. P 에 있는 `ㅃ` 은 5 이다. -/
def nmAt (P : Nat × Nat) (g : List (List Char)) (r c : Nat) : Option Nat :=
  match Aheui.nmAt .sub g r c with
  | some 3 => if (r, c) = P then some 5 else some 3
  | o => o
theorem nm_split {P g r c x} (h : nmAt P g r c = some x) : (Aheui.nmAt .sub g r c = some x ∧ (x = 3 → (r, c) ≠ P)) ∨ (Aheui.nmAt .sub g r c = some 3 ∧ x = 5 ∧ (r, c) = P) := by
  unfold nmAt at h
  split at h
  · rename_i e
    split at h
    · cases h; exact .inr ⟨e, rfl, by assumption⟩
    · cases h; exact .inl ⟨e, fun _ => by assumption⟩
  · rename_i hn; exact .inl ⟨h, fun e => absurd (e ▸ h) hn⟩
def lnAt (P : Nat × Nat) (g : List (List Char)) (v : Bool) (o p : Nat) : Option Nat := if v then nmAt P g p o else nmAt P g o p
theorem nm_hg {P g r c x} (h : nmAt P g r c = some x) : Hg g r c := by
  rcases nm_split h with h | h <;> exact Aheui.nm_hg h.1
theorem nm_lt {P g r c x} (h : nmAt P g r c = some x) : x < 6 := by
  rcases nm_split h with h | h
  · have := Aheui.nm_lt h.1; omega
  · omega
theorem nm_none {P g r c} : nmAt P g r c = none ↔ Aheui.nmAt .sub g r c = none := by
  unfold nmAt; split
  · rename_i e; rw [e]; split <;> simp
  · exact Iff.rfl

/-- 격자 g 에서 여섯 칸의 자리, 글자, 모음 -/
structure Tile (P : Nat × Nat) (g : List (List Char)) where
  r : Nat → Nat
  c : Nat → Nat
  ch : Nat → Char
  d : Nat → Dir
  s : Nat → Nat
  b : Nat → Bool → Bool
  fm : Nat → Bool
  lone : ∀ r c r' c' x, nmAt P g r c = some x → nmAt P g r' c' = some x → r = r' ∧ c = c'
  cell : ∀ x < 6, cellAt g (r x) (c x) = some (ch x)
  name : ∀ x < 6, nmAt P g (r x) (c x) = some x
  firm : ∀ x < 6, fm x = true → Firm (ch x) (d x) (s x)
  slide : ∀ x < 6, fm x = false → Slide (ch x) (b x)
  rest : ∀ r c ch, cellAt g r c = some ch → isHangul ch = true → nmAt P g r c = none → opOf ch = .halt ∨ opOf ch = .printChr

variable {P : Nat × Nat} {g : List (List Char)}

theorem ln_names (G : Tile P g) (v o) : Names (lineOf g v o) (onLine g v o) (lnAt P g v o) := by
  cases v with
  | true => exact ⟨fun p x h => nm_hg (show nmAt P g p o = some x from h), fun p q x h h' => (G.lone _ _ _ _ x (show nmAt P g p o = some x from h) (show nmAt P g q o = some x from h')).1, fun p x h => nm_lt (show nmAt P g p o = some x from h)⟩
  | false => exact ⟨fun p x h => nm_hg (show nmAt P g o p = some x from h), fun p q x h h' => (G.lone _ _ _ _ x (show nmAt P g o p = some x from h) (show nmAt P g o q = some x from h')).2, fun p x h => nm_lt (show nmAt P g o p = some x from h)⟩

/-- 줄 (v, o) 의 `Rail` -/
def grail (P : Nat × Nat) (g : List (List Char)) (v : Bool) (o : Nat) : Rail := railOf (lineOf g v o) (lnAt P g v o)
theorem grail_ok (G : Tile P g) (v o) : Rail.Ok (grail P g v o) := rail_ok (line_in g v o) (ln_names G v o)

/-- 칸 x 의, 축 v 에서의 줄 번호 -/
def Tile.off (G : Tile P g) (v : Bool) (x : Nat) : Nat := if v then G.c x else G.r x

theorem grail_mem (G : Tile P g) {v o x} : x ∈ (grail P g v o).l.map Prod.fst ↔ x < 6 ∧ G.off v x = o := by
  unfold grail
  rw [rail_mem (line_in g v o) (ln_names G v o)]
  constructor
  · rintro ⟨p, h⟩
    unfold lnAt at h; unfold Tile.off
    cases v with
    | true => have h := show nmAt P g p o = some x from h; exact ⟨nm_lt h, (G.lone _ _ _ _ x (G.name x (nm_lt h)) h).2⟩
    | false => have h := show nmAt P g o p = some x from h; exact ⟨nm_lt h, (G.lone _ _ _ _ x (G.name x (nm_lt h)) h).1⟩
  · rintro ⟨hx, rfl⟩
    cases v with
    | true => exact ⟨G.r x, G.name x hx⟩
    | false => exact ⟨G.c x, G.name x hx⟩

def Tile.wd (G : Tile P g) (V : View2) : Wd :=
  ⟨fun v x => let j := grail P g (v ^^ V.a) (G.off (v ^^ V.a) x); if V.x v then j.rev else j,
   fun x => if G.fm x then .firm ((G.d x).vert ^^ V.a) (G.s x == 2) ((G.d x).fw ^^ V.x ((G.d x).vert ^^ V.a)) else .slide (G.b x V.a) (G.b x (!V.a))⟩

theorem Tile.names_wd (G : Tile P g) (V v x) {y} : y ∈ ((G.wd V).J v x).l.map Prod.fst ↔ y < 6 ∧ G.off (v ^^ V.a) y = G.off (v ^^ V.a) x := by
  have : y ∈ ((G.wd V).J v x).l.map Prod.fst ↔ y ∈ (grail P g (v ^^ V.a) (G.off (v ^^ V.a) x)).l.map Prod.fst := by
    unfold Tile.wd; simp only; split
    · show y ∈ (List.reverse _).map Prod.fst ↔ _
      rw [List.map_reverse, List.mem_reverse]
    · exact Iff.rfl
  rw [this, grail_mem G]

theorem Tile.wd_ok (G : Tile P g) (V : View2) : Wd.Ok (G.wd V) := by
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

/-- 자리 p 의 실제 자리와 방향 -/
def Tile.k (G : Tile P g) (V : View2) (p : Ps) : Ctl := ⟨G.r p.c, G.c p.c, dirOf (p.v ^^ V.a) (p.d ^^ V.x p.v), if p.s then 2 else 1⟩

/-- 정해진 칸에서는 온 방향이 상관없다 -/
theorem Tile.next_firm (G : Tile P g) {x} (hx : x < 6) (h : G.fm x = true) {k k' : Ctl} (hr : k.r = G.r x) (hc : k.c = G.c x) (hr' : k'.r = G.r x) (hc' : k'.c = G.c x) (f) :
    next g k f = next g k' f := by
  have e := G.cell x hx
  unfold next
  rw [hr, hc, hr', hc', e]
  simp only [(G.firm x hx h).2]

theorem Tile.k_at (G : Tile P g) (V) {y v s d} (hy : y < 6) {k : Ctl} (hr : k.r = G.r y) (hc : k.c = G.c y) (hd : k.d = dirOf (v ^^ V.a) (d ^^ V.x v)) (hs : k.s = if s then 2 else 1) :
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

/-- 칸 x 의, 축 v 에서 본 줄 위의 자리 -/
def Tile.psn (G : Tile P g) (v : Bool) (x : Nat) : Nat := if v then G.r x else G.c x

/-- **실제 한 걸음은 줄 위의 한 걸음이다.** 칸을 f 쪽으로 떠나 처음 만나는 글자는 배치가 말하는 줄에 있다. -/
theorem Tile.hit (G : Tile P g) (V : View2) {p : Ps} (hp : p.c < 6) {f k'} (hl : Land g (next g (G.k V p) f) k') {v s d} (ho : ((G.wd V).ty p.c).out p.v p.s p.d f = (v, s, d)) :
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

/-- **실제 한 걸음.** 칸을 f 쪽으로 떠나 처음 만나는 글자가 여섯 칸 가운데 하나이면, 그 칸은 배치의 한 걸음이 준다. -/
theorem Tile.step (G : Tile P g) (V : View2) {p : Ps} (hp : p.c < 6) {f k' y} (hl : Land g (next g (G.k V p) f) k') (hy : nmAt P g k'.r k'.c = some y) :
    ∃ p', (G.wd V).mv p f = some p' ∧ p'.c = y ∧ y < 6 ∧ ∀ n s l i, veval wrap64 g n k' s l i = veval wrap64 g n (G.k V p') s l i := by
  have hy5 := nm_lt hy
  obtain ⟨v, s, d, ho⟩ : ∃ v s d, ((G.wd V).ty p.c).out p.v p.s p.d f = (v, s, d) := ⟨_, _, _, rfl⟩
  obtain ⟨hoth, h1, h2, h4⟩ := G.hit V hp hl ho
  have hpos : lnAt P g (v ^^ V.a) (G.off (v ^^ V.a) p.c) (G.psn (v ^^ V.a) p.c) = some p.c := by
    unfold lnAt Tile.psn Tile.off
    cases (v ^^ V.a) <;> exact G.name p.c hp
  have hq : lnAt P g (v ^^ V.a) (G.off (v ^^ V.a) p.c) k'.pos = some y := by
    rw [← hoth]; unfold lnAt Ctl.pos Ctl.oth; rw [h1, dirOf_vert]
    cases (v ^^ V.a) <;> exact hy
  have key : (grail P g (v ^^ V.a) (G.off (v ^^ V.a) p.c)).nxt s (d ^^ V.x v) p.c = some y := rail_nxt (line_in g _ _) (ln_names G _ _) hpos hq h4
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

theorem Tile.fetch_k (G : Tile P g) (V) {p : Ps} (hp : p.c < 6) : fetch g (G.k V p) = opB p.c := by
  have h1 := G.cell p.c hp
  rcases nm_split (G.name p.c hp) with ⟨h2, _⟩ | ⟨h2, h3, _⟩
  · have h5 : p.c < 5 := Aheui.nm_lt h2
    unfold Aheui.nmAt at h2; rw [h1] at h2
    unfold fetch Tile.k; rw [h1]; simp only
    rw [(nm_op h2).2]
    match p.c, h5 with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
  · unfold Aheui.nmAt at h2; rw [h1] at h2
    unfold fetch Tile.k; rw [h1]; simp only
    rw [(nm_op h2).2, h3]; rfl

/-- 자리 p 에서 큐 Q, 입력 I 로 시작한 실행이 n 걸음 안에 T 를 찍고 끝난다 -/
def Tile.Run (G : Tile P g) (V : View2) (n : Nat) (p : Ps) (Q : List Int) (I : List Char) (T : List Char) : Prop :=
  veval wrap64 g n (G.k V p) 21 Q I = some T

/-- p 를 f 쪽으로 떠나면 ㅎ 이나 맣 을 만나지 않고 p' 으로 간다. 처음 닿는 글자가 p' 의 칸이다. -/
def Tile.Clr (G : Tile P g) (V : View2) (p : Ps) (f : Bool) (p' : Ps) : Prop :=
  (G.wd V).mv p f = some p' ∧ p'.c < 6 ∧ (∀ n l i T, veval wrap64 g n (next g (G.k V p) f) 21 l i = some T → ∃ n', n' ≤ n ∧ G.Run V n' p' l i T) ∧
    ∃ k', Land g (next g (G.k V p) f) k' ∧ nmAt P g k'.r k'.c = some p'.c

/-- 떠난 실행이 끝난다면, ㅎ 이나 맣 에 닿았거나 여섯 칸 가운데 하나로 간다 -/
theorem Tile.edge (G : Tile P g) (V) {p : Ps} (hp : p.c < 6) {f n l i T} (h : veval wrap64 g n (next g (G.k V p) f) 21 l i = some T) :
    (Stops wrap64 g (next g (G.k V p) f) ∧ ∃ k', Land g (next g (G.k V p) f) k' ∧ nmAt P g k'.r k'.c = none ∧ Hg g k'.r k'.c) ∨ ∃ p', G.Clr V p f p' := by
  obtain ⟨k', hl⟩ := veval_land h
  cases e : nmAt P g k'.r k'.c with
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

end Aheui.Six
#print axioms Aheui.Six.Tile.edge
#print axioms Aheui.Six.Tile.step
#print axioms Aheui.Six.Tile.wd_ok
