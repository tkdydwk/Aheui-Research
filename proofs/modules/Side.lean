import Post
/-! # 여섯째 이름
  한 줄에서 다섯 칸 사이의 길 몇 개를 알면, 그 사이에 ㅎ 이나 맣 이 끼어 있을 수 없는 때가 있다. 쓰지 않는 이름 4 를 처음 만나는 ㅎ/맣 의 자리에 붙이면
  다시 이름 다섯 개짜리 줄이 되고, 그런 줄은 `rails` 에 모두 있으므로 하나씩 보면 된다. -/
namespace Aheui
variable {g : List (List Char)}

/-- p 를 f 쪽으로 떠나 처음 닿는 글자가 p' 의 칸이다 -/
def Lnd (G : Tile g) (V : View2) (p : Ps) (f : Bool) (p' : Ps) : Prop := ∃ k', Land g (next g (G.k V p) f) k' ∧ nmAt g k'.r k'.c = some p'.c ∧ (G.wd V).mv p f = some p'
/-- 칸 x 의, 축 v 에서 본 줄 위의 자리 -/
def Tile.psn (G : Tile g) (v : Bool) (x : Nat) : Nat := if v then G.r x else G.c x

theorem Tile.hit (G : Tile g) (V : View2) {p : Ps} (hp : p.c < 5) {f k'} (hl : Land g (next g (G.k V p) f) k') {v s d} (ho : ((G.wd V).ty p.c).out p.v p.s p.d f = (v, s, d)) :
    k'.oth = G.off (v ^^ V.a) p.c ∧ k'.d = dirOf (v ^^ V.a) (d ^^ V.x v) ∧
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
  refine ⟨hoth, h1, ?_⟩
  have : (Ctl.mk (G.r p.c) (G.c p.c) (dirOf (v ^^ V.a) (d ^^ V.x v)) (if s then 2 else 1)).pos = G.psn (v ^^ V.a) p.c := by
    unfold Ctl.pos Tile.psn; simp only [dirOf_vert]
  rw [this] at h4; exact h4

/-- 알고 있는 길: 두 칸 걸음으로 밯 ↔ 다, ㅃ → 다, ㅃ → ㅊ, 한 칸 걸음으로 ㅊ → ㅃ, ㅊ → 다 -/
def eK (d : Bool) : List (Bool × Bool × Nat × Nat) := [(true, d, 1, 2), (true, !d, 2, 1), (true, !d, 3, 2), (true, d, 3, 0), (false, d, 0, 3), (false, !d, 0, 2)]
/-- 그러면 한 칸 걸음으로 다 → 밯, 밯 → 다, 다 → ㅊ 사이에는 다른 글자가 없다 -/
def eL (d : Bool) : List (Bool × Nat) := [(!d, 2), (d, 1), (d, 2)]
/-- 표 T 에서 그 길이 모두 되는 줄의 집합 -/
noncomputable def sdT (T : List (List Nat)) : List (Bool × Bool × Nat × Nat) → Nat
  | [] => 0
  | [a] => nth 0 (nth [] T (10 * a.1.toNat + 5 * a.2.1.toNat + a.2.2.1)) a.2.2.2
  | a :: l => Nat.land (nth 0 (nth [] T (10 * a.1.toNat + 5 * a.2.1.toNat + a.2.2.1)) a.2.2.2) (sdT T l)
/-- 그런 줄은 없다 -/
def SideOk (T : List (List Nat)) : Prop := ∀ d : Bool, ∀ a ∈ eL d, emp (sdT T ((false, a.1, a.2, 4) :: eK d)) = true

theorem sdT_bit {T N H J i} (hR : Rix T N H J i) : ∀ {l : List (Bool × Bool × Nat × Nat)}, l ≠ [] → (∀ a ∈ l, a.2.2.1 ∈ J.l.map Prod.fst ∧ J.nxt a.1 a.2.1 a.2.2.1 = some a.2.2.2) → (sdT T l).testBit i = true := by
  intro l; induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _ h
    obtain ⟨h1, h2⟩ := h a (List.mem_cons_self ..)
    have ha := hR.nx _ _ _ _ h1 h2
    cases l with
    | nil => exact ha
    | cons b l =>
      show (Nat.land _ (sdT T (b :: l))).testBit i = true
      rw [land_bit, ha, ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl

/-- 줄 위에서의 결론 -/
theorem side_line {T N H} (hT : TabOk T N H) (hS : SideOk T) {L : Ln} {C I} (hL : L.In C) (hN : Names L C I) {q : Nat → Nat} (hq : ∀ x, x < 4 → I (q x) = some x) {d : Bool}
    (hK : ∀ a ∈ eK d, Hit L C (if a.1 then 2 else 1) a.2.1 (q a.2.2.1) (q a.2.2.2)) {a : Bool × Nat} (ha : a ∈ eL d) {m} (hm : Hit L C 1 a.1 (q a.2) m) (hC : C m) (h0 : I m = none) : False := by
  let I' : Nat → Option Nat := fun p => if p = m then some 4 else if I p = some 4 then none else I p
  have eI : ∀ {p x}, I p = some x → x < 4 → I' p = some x := fun {p x} h hx => by
    have h1 : p ≠ m := fun e => by rw [e, h0] at h; cases h
    simp only [I']; rw [if_neg h1, h, if_neg (by simp; omega)]
  have hN' : Names L C I' := by
    refine ⟨fun p x h => ?_, fun p p' x h h' => ?_, fun p x h => ?_⟩
    · simp only [I'] at h; split at h
      · rename_i e; rw [e]; exact hC
      · split at h
        · cases h
        · exact hN.cell p x h
    · simp only [I'] at h h'
      split at h <;> split at h'
      · rename_i e e'; rw [e, e']
      · cases h; split at h'
        · cases h'
        · rename_i h2; exact absurd h' h2
      · cases h'; split at h
        · cases h
        · rename_i h2; exact absurd h h2
      · split at h
        · cases h
        · split at h'
          · cases h'
          · exact hN.one p p' x h h'
    · simp only [I'] at h; split at h
      · cases h; decide
      · split at h
        · cases h
        · exact hN.lt p x h
  have hm4 : I' m = some 4 := by simp [I']
  have lt4 : ∀ a ∈ eK d, a.2.2.1 < 4 ∧ a.2.2.2 < 4 := by cases d <;> decide
  have lt4' : ∀ a ∈ eL d, a.2 < 4 := by cases d <;> decide
  have hok := rail_ok hL hN'
  have m4 : 4 ∈ (railOf L I').l.map Prod.fst := (rail_mem hL hN').2 ⟨m, hm4⟩
  obtain ⟨i, hi⟩ := rix_of hT hok (fun e => by rw [e] at m4; cases m4)
  have := sdT_bit hi (l := (false, a.1, a.2, 4) :: eK d) (by simp) (fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨(rail_mem hL hN').2 ⟨_, eI (hq _ (lt4' _ ha)) (lt4' _ ha)⟩, rail_nxt (s := false) hL hN' (eI (hq _ (lt4' _ ha)) (lt4' _ ha)) hm4 hm⟩
    · obtain ⟨l1, l2⟩ := lt4 b hb
      exact ⟨(rail_mem hL hN').2 ⟨_, eI (hq _ l1) l1⟩, rail_nxt hL hN' (eI (hq _ l1) l1) (eI (hq _ l2) l2) (hK b hb)⟩)
  have h2 := emp_false hi.i0 this
  rw [hS d a ha] at h2; cases h2

end Aheui
#print axioms Aheui.side_line
