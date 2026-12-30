import Late
import Line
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

/-- 번호 x 의 명령: ㅊ 0, 밯 1, 산술 2, ㅃ 3, 상 4 -/
def opB (a : Op) : Nat → Op | 0 => .br | 1 => .readChr | 2 => a | 3 => .dup | _ => .sel 21
/-- N 이 매기는 번호로 본 칸 -/
def nmG (N : Op → Option Nat) (g : List (List Char)) (r c : Nat) : Option Nat := match cellAt g r c with | none => none | some ch => N (opOf ch)

/-- **다섯 칸의 자리와 모음.** 다른 글자는 ㅎ 이나 맣 이다. -/
theorem Shp.frame (B : Shp a src) {N : Op → Option Nat} (h1 : ∀ o x, N o = some x → x < 5 ∧ o = opB a x) (h2 : ∀ x < 5, N (opB a x) = some x) :
    ∃ (r c : Nat → Nat) (ch : Nat → Char) (d : Nat → Dir) (s : Nat → Nat) (b : Nat → Bool → Bool) (fm : Nat → Bool),
      (∀ r c r' c' x, nmG N (rows src) r c = some x → nmG N (rows src) r' c' = some x → r = r' ∧ c = c') ∧ (∀ x < 5, cellAt (rows src) (r x) (c x) = some (ch x)) ∧ (∀ x < 5, nmG N (rows src) (r x) (c x) = some x) ∧
      (∀ x < 5, fm x = true → Firm (ch x) (d x) (s x)) ∧ (∀ x < 5, fm x = false → Slide (ch x) (b x)) ∧
      ∀ r c ch, cellAt (rows src) r c = some ch → isHangul ch = true → nmG N (rows src) r c = none → opOf ch = .halt ∨ opOf ch = .printChr := by
  classical
  have mem : ∀ x < 5, opB a x ∈ shL a := fun x hx => by match x, hx with | 0, _ => simp [opB, shL] | 1, _ => simp [opB, shL] | 2, _ => simp [opB, shL] | 3, _ => simp [opB, shL] | 4, _ => simp [opB, shL]
  have cel : ∀ {r c x}, nmG N (rows src) r c = some x → ∃ ch, cellAt (rows src) r c = some ch ∧ N (opOf ch) = some x := fun {r c x} h => by
    unfold nmG at h
    cases e : cellAt (rows src) r c with
    | none => rw [e] at h; cases h
    | some ch => rw [e] at h; exact ⟨ch, rfl, h⟩
  have h3 : ∀ x, ∃ p : Nat × Nat × Char, x < 5 → nmG N (rows src) p.1 p.2.1 = some x ∧ cellAt (rows src) p.1 p.2.1 = some p.2.2 := fun x => by
    by_cases hx : x < 5
    · obtain ⟨p, ch, e1, e2⟩ := hasop_of_uses (B.ne (mem x hx)) (B.use _ (mem x hx))
      exact ⟨(p.1, p.2, ch), fun _ => ⟨by unfold nmG; simp only; rw [e1]; simp only; rw [e2]; exact h2 x hx, e1⟩⟩
    · exact ⟨(0, 0, 'a'), fun h => absurd h hx⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice h3
  have h4 : ∀ x, ∃ v : Bool × Dir × Nat × (Bool → Bool), (v.1 = true → Firm (p x).2.2 v.2.1 v.2.2.1) ∧ (v.1 = false → Slide (p x).2.2 v.2.2.2) := fun x => by
    rcases vowel (p x).2.2 with ⟨d, s, h⟩ | ⟨b, h⟩
    · exact ⟨(true, d, s, fun _ => false), fun _ => h, (fun h => by cases h)⟩
    · exact ⟨(false, .up, 0, b), (fun h => by cases h), fun _ => h⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice h4
  refine ⟨fun x => (p x).1, fun x => (p x).2.1, fun x => (p x).2.2, fun x => (v x).2.1, fun x => (v x).2.2.1, fun x => (v x).2.2.2, fun x => (v x).1,
    fun r c r' c' x h h' => ?_, fun x hx => (hp x hx).2, fun x hx => (hp x hx).1, fun x _ h => (hv x).1 h, fun x _ h => (hv x).2 h, fun r c ch h hh hn => ?_⟩
  · obtain ⟨ch, a1, a2⟩ := cel h
    obtain ⟨ch', b1, b2⟩ := cel h'
    obtain ⟨hx, a2⟩ := h1 _ _ a2
    have := cell_uniq B.nd (fun _ hx => ⟨B.ne hx, B.use _ hx⟩) B.len (p := (r, c)) (p' := (r', c')) (mem x hx) ⟨ch, a1, a2⟩ ⟨ch', b1, (h1 _ _ b2).2⟩
    simpa using this
  · obtain ⟨l, h5, h6⟩ : ∃ l ∈ rows src, ch ∈ l := by
      unfold cellAt at h
      split at h
      · cases h
      · rename_i l e; exact ⟨l, List.mem_of_getElem? e, List.mem_of_getElem? h⟩
    have hn : N (opOf ch) = none := by unfold nmG at hn; rw [h] at hn; exact hn
    have key : ∀ x < 5, opOf ch ≠ opB a x := fun x hx e => by rw [e, h2 x hx] at hn; cases hn
    rcases B.only (opOf ch) ⟨ch, mem_rows h5 h6, rfl⟩ with e | e
    · exact absurd e (B.no_nop h hh)
    · simp only [shL, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e | e | e | e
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
    T = [] ∨ ∃ k', fetch g k' = .readChr ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := by
  intro n; induction n with
  | zero => intro k i T _ h; cases h
  | succ n ih =>
    intro k i T hs h
    have go : ∀ f, (∀ i, vexec wrap64 (fetch g k) 21 [] i = .ok f [] 21 [] i) → T = [] ∨ ∃ k', fetch g k' = .readChr ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := fun f e => by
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
      exact ⟨k, e, hs, fun n i T h => ⟨n, Nat.le_refl _, h⟩⟩
    · exact go false fun i => by rw [e]; rfl
    · exact go true fun i => by rw [e]; rfl
    · simp at eA; rcases ha with rfl | rfl <;> exact go false fun i => by rw [eA]; rfl

end Aheui
