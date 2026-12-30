import Late
import Rail
/-! # 7자 코드의 꼴
  7자 풀이에는 `ㅎ` `맣` `밯` `ㅊ` `ㅃ` `상` 과 산술 하나(a, `다` 나 `타`)가 하나씩 있다. 다섯 칸의 자리와 모음을 고르고, 나머지 글자는 ㅎ 과 맣 뿐임을 보인다.
  빈 큐에서는 아무것도 찍지 않고 끝나거나 `밯` 에 이른다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

def shL (a : Op) : List Op := [.halt, .printChr, .readChr, .br, .dup, .sel 21, a]
/-- 산술 a 를 쓰는 7자 코드의 꼴 -/
structure Shp (a : Op) (src : List Char) : Prop where
  ari : a = .add ∨ a = .sub
  use : ∀ x ∈ shL a, Uses src x
  only : ∀ x, Uses src x → x = .nop ∨ x ∈ shL a
  len : hangulCount src ≤ 7

theorem shp_of {a} (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (ha : a = .add ∨ a = .sub) (hs : Uses src a) : Shp a src := by
  obtain ⟨o, ho, h1, h2⟩ := seven_only h h7
  have : a = o := by
    rcases h2 _ hs with e | e
    · rcases ha with rfl | rfl <;> cases e
    · rcases ha with rfl | rfl <;> simpa using e
  subst this
  exact ⟨ha, h1, h2, h7⟩

variable {a : Op}
theorem Shp.ne (B : Shp a src) {x : Op} (h : x ∈ shL a) : x ≠ .nop := by
  rcases B.ari with rfl | rfl <;> (intro e; subst e; simp [shL] at h)
theorem Shp.nd (B : Shp a src) : (shL a).Nodup := by rcases B.ari with rfl | rfl <;> decide
theorem Shp.okay (B : Shp a src) (k) : Okay [a] (fetch (rows src) k) := by
  unfold Okay
  rcases fetch_uses src k with e | e
  · exact .inl e
  · rcases B.only _ e with e | e
    · exact .inl e
    · simp only [shL, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases B.ari with rfl | rfl <;> rcases e with e | e | e | e | e | e | e <;> rw [e] <;> simp [arith]
theorem Shp.no_nop (B : Shp a src) {r c ch} (h : cellAt (rows src) r c = some ch) (hh : isHangul ch = true) : opOf ch ≠ .nop :=
  no_spare B.nd (fun _ hx => ⟨B.ne hx, B.use _ hx⟩) B.len h hh

/-- **7자 코드에서 온 배치.** 다섯 칸의 자리와 모음을 고른다. 다른 글자는 ㅎ 이나 맣 이다. -/
theorem Shp.tile (B : Shp a src) : Nonempty (Tile a (rows src)) := by
  classical
  have hu : ∀ x ∈ shL a, x ≠ .nop ∧ Uses src x := fun _ hx => ⟨B.ne hx, B.use _ hx⟩
  have h2 : ∀ x < 5, nmO a (opB a x) = some x := by rcases B.ari with rfl | rfl <;> decide
  have mem : ∀ x < 5, opB a x ∈ shL a := fun x hx => by match x, hx with | 0, _ => simp [opB, shL] | 1, _ => simp [opB, shL] | 2, _ => simp [opB, shL] | 3, _ => simp [opB, shL] | 4, _ => simp [opB, shL]
  have cel : ∀ {r c x}, nmAt a (rows src) r c = some x → x < 5 ∧ HasOp (rows src) (opB a x) (r, c) := fun {r c x} h => by
    refine ⟨nm_lt h, ?_⟩
    unfold nmAt at h
    cases e : cellAt (rows src) r c with
    | none => rw [e] at h; cases h
    | some ch => rw [e] at h; exact ⟨ch, e, (nm_op h).2⟩
  obtain ⟨f, hf, all⟩ := all_cells B.nd hu B.len
  -- 칸마다 글자와 모음
  have h3 : ∀ x, ∃ v : Char × Bool × Dir × Nat × (Bool → Bool), x < 5 → cellAt (rows src) (f (opB a x)).1 (f (opB a x)).2 = some v.1 ∧ opOf v.1 = opB a x ∧
      (v.2.1 = true → Firm v.1 v.2.2.1 v.2.2.2.1) ∧ (v.2.1 = false → Slide v.1 v.2.2.2.2) := fun x => by
    by_cases hx : x < 5
    · obtain ⟨ch, e1, e2⟩ := hf _ (mem x hx)
      rcases vowel ch with ⟨d, s, h⟩ | ⟨b, h⟩
      · exact ⟨(ch, true, d, s, fun _ => false), fun _ => ⟨e1, e2, fun _ => h, (fun h => by cases h)⟩⟩
      · exact ⟨(ch, false, .up, 0, b), fun _ => ⟨e1, e2, (fun h => by cases h), fun _ => h⟩⟩
    · exact ⟨('a', false, .up, 0, fun _ => false), fun h => absurd h hx⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice h3
  refine ⟨⟨fun x => (f (opB a x)).1, fun x => (f (opB a x)).2, fun x => (v x).1, fun x => (v x).2.2.1, fun x => (v x).2.2.2.1, fun x => (v x).2.2.2.2, fun x => (v x).2.1,
    fun r c r' c' x h h' => ?_, fun x hx => (hv x hx).1, fun x hx => ?_, fun x hx => (hv x hx).2.2.1, fun x hx => (hv x hx).2.2.2, fun r c ch h hh hn => ?_⟩⟩
  · simpa using cell_uniq B.nd hu B.len (mem x (cel h).1) (cel h).2 (cel h').2
  · unfold nmAt; rw [(hv x hx).1]; simp only; rw [(hv x hx).2.1]; exact h2 x hx
  · obtain ⟨x, hx, e⟩ := all (r, c) ch h hh
    obtain ⟨ch', h4, h5⟩ := hf x hx
    rw [← e, h] at h4; cases h4
    have hn : nmO a (opOf ch) = none := by unfold nmAt at hn; rw [h] at hn; exact hn
    have key : ∀ y < 5, x ≠ opB a y := fun y hy e => by rw [h5, e, h2 y hy] at hn; cases hn
    rw [h5]
    simp only [shL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e
    · exact .inl e
    · exact .inr e
    · exact absurd e (key 1 (by decide))
    · exact absurd e (key 0 (by decide))
    · exact absurd e (key 3 (by decide))
    · exact absurd e (key 4 (by decide))
    · exact absurd e (key 2 (by decide))

/-! ### 빈 큐 -/

/-- 빈 큐로 k 에서 끝까지 가는 실행은 모두 k' 를 지난다 -/
def ToE (g : List (List Char)) (k k' : Ctl) : Prop := ∀ n i T, veval wrap64 g n k 21 [] i = some T → ∃ n', n' ≤ n ∧ veval wrap64 g n' k' 21 [] i = some T

/-- 큐가 비었으면 아무것도 찍지 않고 끝나거나 밯 에 이른다 -/
theorem empty_run {a : Op} (ha : a = .add ∨ a = .sub) (hok : ∀ k, Okay [a] (fetch g k)) : ∀ n k i T, (k.s = 1 ∨ k.s = 2) → veval wrap64 g n k 21 [] i = some T →
    T = [] ∨ ∃ k', nmAt a g k'.r k'.c = some 1 ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := by
  intro n; induction n with
  | zero => intro k i T _ h; cases h
  | succ n ih =>
    intro k i T hs h
    have go : ∀ f, (∀ i, vexec wrap64 (fetch g k) 21 [] i = .ok f [] 21 [] i) → T = [] ∨ ∃ k', nmAt a g k'.r k'.c = some 1 ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := fun f e => by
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
      have e1 : nmAt a g k.r k.c = some 1 := by
        obtain ⟨ch, e1, e2⟩ := hasop_fetch (by decide) e
        have e1 : cellAt g k.r k.c = some ch := e1
        unfold nmAt; rw [e1]; simp only; rw [e2]; rfl
      exact ⟨k, e1, hs, fun n i T h => ⟨n, Nat.le_refl _, h⟩⟩
    · exact go false fun i => by rw [e]; rfl
    · exact go true fun i => by rw [e]; rfl
    · simp at eA; rcases ha with rfl | rfl <;> exact go false fun i => by rw [eA]; rfl

end Aheui
