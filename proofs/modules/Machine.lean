import Walk
import Seven
/-! # 탐색이 따라가는 기계
  배치에서 남긴 것(`World`)은 비행마다의 줄 모양과, 칸마다 통과하는지 되돌리는지뿐이다. 큐에는 상수나 자유 글자의 번호만 있다.
  `Fin` 은 탐색이 말해 주는 것이다: 스무 글자 남짓을 읽기 전에 글자를 잃거나, 큐가 비거나, 자유 글자가 붙거나, 길이 끊기거나, 아니면 영원히 돈다. -/
namespace Aheui

inductive Elt where
  | con (c : Int)
  | fr (i : Nat)
  deriving DecidableEq

structure World where
  S : Nat → Shape
  b : Nat → Nat → Bool

/-- 자리: 방향이 정해진 칸 c 위, 또는 칸 e 를 떠난 비행 위의 칸 x 에서 δ 쪽으로 가는 중 (5 는 처음의 비행) -/
inductive Pos where
  | firm (c : Nat)
  | on (e x : Nat) (δ : Bool)

def Pos.cell : Pos → Nat | .firm c => c | .on _ x _ => x

def arr (m e : Nat) : Option (Nat × Bool) → Option Pos
  | none => none
  | some (y, δ) => some (bif m.testBit y then .firm y else .on e y δ)

/-- 다음 자리. m 은 방향이 정해진 칸의 집합 -/
def World.mv (W : World) (m : Nat) (f : Bool) : Pos → Option Pos
  | .firm c => arr m c ((W.S c).mv (!m.testBit 4) (W.b c 4) f c)
  | .on e x δ => arr m e ((W.S e).mv (!m.testBit 4) (W.b e 4) (δ ^^ (W.b e x ^^ !f)) x)

theorem wrap_id {v : Int} (h1 : -9000 ≤ v) (h2 : v ≤ 9000) : wrap64 v = v := by unfold wrap64; omega
theorem wrap_zero : wrap64 0 = 0 := by decide

/-- 명령 하나: ㅊ 0, 밯 1, 타 2, ㅃ 3, 상 4. 글자를 잃거나 큐가 비면 `none`. σ 는 읽을 글자들. -/
def aop (σ : Nat → Elt) : Nat → List Elt → Nat → Option (List Elt × Nat × Bool)
  | 0, [], _ => none
  | 0, .con c :: t, rd => if t = [] then none else some (t, rd, decide (c ≠ 0))
  | 0, .fr i :: t, rd => if t.head? = some (.fr i) then some (t, rd, true) else none
  | 1, q, rd => some (q ++ [σ rd], rd + 1, true)
  | 2, [], _ => none
  | 2, [a], rd => some ([a], rd, false)
  | 2, .con a :: .con b :: r, rd => some (r ++ [.con (wrap64 (b - a))], rd, true)
  | 2, .con _ :: .fr i :: r, rd => some (r ++ [.fr i], rd, true)
  | 2, .fr i :: .con _ :: r, rd => some (r ++ [.fr i], rd, true)
  | 2, .fr i :: .fr j :: r, rd => if i = j ∧ r.head? = some (.fr i) then some (r ++ [.con 0], rd, true) else none
  | 3, [], _ => none
  | 3, a :: r, rd => some (a :: a :: r, rd, true)
  | _, q, rd => some (q, rd, true)

structure St where
  pos : Pos
  q : List Elt
  rd : Nat

def World.step (W : World) (m : Nat) (σ : Nat → Elt) (s : St) : Option St :=
  match aop σ s.pos.cell s.q s.rd with
  | none => none
  | some (q, rd, f) => match W.mv m f s.pos with
    | none => none
    | some p => some ⟨p, q, rd⟩

def World.run (W : World) (m : Nat) (σ : Nat → Elt) : Nat → St → Option St
  | 0, s => some s
  | n+1, s => match W.step m σ s with
    | none => none
    | some s' => W.run m σ n s'

/-- 맨 앞이 자유 글자이고 바로 뒤가 다른 자유 글자이거나, 끝에 자유 글자 셋이 붙었다 -/
def Bad (q : List Elt) : Prop :=
  (∃ i j k t, q = List.replicate (k+1) (.fr i) ++ .fr j :: t ∧ i ≠ j) ∨ ∃ P i j k, q = P ++ [.fr i, .fr j, .fr k] ∧ i ≠ j ∧ j ≠ k

/-- 맨 앞의 원소 a 가 j 벌 있다. `z` 이면 큐 전체가 0 이다. -/
def Lift (z : Bool) (a : Elt) (j : Nat) (l : List Elt) : Prop := ∃ t, l = List.replicate j a ++ t ∧ (z = true → a = .con 0 ∧ t = [])

/-- 큐의 맨 앞이 a 이고, 칸 c 의 명령이 a 의 사본만 건드린다: 버려도 하나는 남고, 빼는 둘은 모두 사본이다 -/
def Calm (z : Bool) (a : Elt) (c : Nat) (l : List Elt) : Prop := ∃ j, Lift z a j l ∧ 1 ≤ j ∧ (c = 0 → 2 ≤ j) ∧ (c = 2 → 3 ≤ j ∨ (z = true ∧ 2 ≤ j))

/-- 무엇을 읽든 영원히 돈다. 더 읽지 않고 돌거나, 맨 앞의 a 를 끝내 보내지 못한다. -/
def World.Ever (W : World) (m : Nat) (s : St) : Prop :=
  (∀ σ n, ∃ s', W.run m σ n s = some s' ∧ s'.rd = s.rd) ∨ ∃ z a, ∀ σ n, ∃ s', W.run m σ n s = some s' ∧ Calm z a s'.pos.cell s'.q

def World.Fin (W : World) (m : Nat) (σ : Nat → Elt) (s : St) : Prop :=
  ∃ n s', W.run m σ n s = some s' ∧ s'.rd ≤ 20 ∧ (W.step m σ s' = none ∨ Bad s'.q ∨ W.Ever m s')

/-- 탐색에 쓰는 입력: 한 자리 수(상수), 줄바꿈, 자유 숫자 셋과 줄바꿈이 되풀이된다 -/
def inp0 (i : Nat) : Elt := if i = 0 then .con 56 else if i % 4 = 1 then .con 10 else .fr i

/-- 쓰는 비행: 정해진 칸에서 떠나는 것과, 밯 이 정해지지 않았을 때 처음의 것 -/
def Used (m e : Nat) : Prop := (e < 5 ∧ m.testBit e = true) ∨ (e = 5 ∧ m.testBit 1 = false)
def cellOf (e : Nat) : Nat := if e = 5 then 1 else e

/-- 칸 e 에서 앞으로 떠나 ㅃ 타 ㅃ 를 지나 정해진 칸 t 로 간다 -/
def World.Dad (W : World) (m e t : Nat) : Prop := ∃ a b c, W.mv m true (.firm e) = some (.on e 3 a) ∧ W.mv m true (.on e 3 a) = some (.on e 2 b) ∧
  W.mv m true (.on e 2 b) = some (.on e 3 c) ∧ W.mv m true (.on e 3 c) = some (.firm t)

/-- 실제 배치에서 온 것이 지키는 관계 -/
structure World.Ok (W : World) (m : Nat) : Prop where
  ok : ∀ e, Used m e → (W.S e).Ok
  base : ∀ e, Used m e → cellOf e ∈ (W.S e).E
  same : ∀ e e', Used m e → Used m e' → ∀ x y, x ≠ y → x ∈ (W.S e).E ++ (W.S e).O → y ∈ (W.S e).E ++ (W.S e).O →
    x ∈ (W.S e').E ++ (W.S e').O → y ∈ (W.S e').E ++ (W.S e').O → W.b e = W.b e'
  dad : ∀ e e' t t', e < 5 → e' < 5 → e ≠ e' → m.testBit e = true → m.testBit e' = true → W.Dad m e t → W.Dad m e' t' → t ≠ e → t' ≠ e' → t = t'

variable {W : World} {m : Nat} {σ : Nat → Elt}

theorem wrun_add : ∀ a b s, W.run m σ (a + b) s = (W.run m σ a s).bind (W.run m σ b) := by
  intro a; induction a with
  | zero => intro b s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b s
    rw [Nat.succ_add]
    show (match W.step m σ s with | none => none | some s' => W.run m σ (a+b) s') = Option.bind (match W.step m σ s with | none => none | some s' => W.run m σ a s') _
    cases W.step m σ s with
    | none => rfl
    | some s' => exact ih b s'

theorem run_mono {n k s} (h : W.run m σ (n + k) s ≠ none) : W.run m σ n s ≠ none := by
  intro e; rw [wrun_add, e] at h; exact h rfl

theorem run_one {s s'} (h : W.step m σ s = some s') : W.run m σ 1 s = some s' := by
  show (match W.step m σ s with | none => none | some s' => W.run m σ 0 s') = _
  rw [h]; rfl

theorem Fin.back {s s'} (h : W.step m σ s = some s') (f : W.Fin m σ s') : W.Fin m σ s := by
  obtain ⟨n, t, h1, h2⟩ := f
  refine ⟨1 + n, t, ?_, h2⟩
  rw [wrun_add, run_one h]; exact h1

/-- **갇힘.** 맨 앞을 j 벌 이상 가진 어떤 큐로도 K 걸음 뒤 같은 자리로 오고 사본이 줄지 않으면 영원히 돈다. -/
theorem ever_of {p : Pos} {z a K j i} (hK : 1 ≤ K) (hij : j ≤ i)
    (h : ∀ σ k l rd, Lift z a (j + k) l → (∃ l' rd', W.run m σ K ⟨p, l, rd⟩ = some ⟨p, l', rd'⟩ ∧ Lift z a (i + k) l') ∧
      ∀ n < K, ∃ s', W.run m σ n ⟨p, l, rd⟩ = some s' ∧ Calm z a s'.pos.cell s'.q)
    {l rd} (hl : Lift z a i l) : W.Ever m ⟨p, l, rd⟩ := by
  refine .inr ⟨z, a, fun σ n => ?_⟩
  have key : ∀ N k l rd, Lift z a (j + k) l → ∀ n < N * K, ∃ s', W.run m σ n ⟨p, l, rd⟩ = some s' ∧ Calm z a s'.pos.cell s'.q := by
    intro N; induction N with
    | zero => intro k l rd _ n hn; rw [Nat.zero_mul] at hn; exact absurd hn (Nat.not_lt_zero _)
    | succ N ih =>
      intro k l rd hl n hn
      obtain ⟨⟨l', rd', h1, h2⟩, h3⟩ := h σ k l rd hl
      by_cases hnK : n < K
      · exact h3 n hnK
      · rw [Nat.succ_mul] at hn
        obtain ⟨s', e1, e2⟩ := ih (i - j + k) l' rd' (by rw [show j + (i - j + k) = i + k by omega]; exact h2) (n - K) (by omega)
        exact ⟨s', by rw [show n = K + (n - K) by omega, wrun_add, h1]; exact e1, e2⟩
  exact key (n+1) (i - j) l rd (by rw [show j + (i - j) = i by omega]; exact hl) n (by
    have := Nat.le_mul_of_pos_right (n+1) hK; omega)

theorem aop_rd {c q rd q' rd' f} (h : aop σ c q rd = some (q', rd', f)) : rd ≤ rd' := by
  unfold aop at h
  split at h <;> (try split at h) <;> cases h <;> omega

theorem aop_same {σ' c q rd q' rd' f} (h : aop σ c q rd = some (q', rd', f)) (e : rd' = rd) : aop σ' c q rd = some (q', rd', f) := by
  unfold aop at h ⊢
  split at h <;> first | exact h | (cases h; omega)

theorem step_eq {s s'} : W.step m σ s = some s' ↔ ∃ f, aop σ s.pos.cell s.q s.rd = some (s'.q, s'.rd, f) ∧ W.mv m f s.pos = some s'.pos := by
  unfold World.step
  constructor
  · intro h
    split at h
    · cases h
    · rename_i q rd f e
      split at h
      · cases h
      · rename_i p e'; cases h; exact ⟨f, e, e'⟩
  · rintro ⟨f, h1, h2⟩
    rw [h1]; simp only; rw [h2]

theorem run_rd : ∀ n s s', W.run m σ n s = some s' → s.rd ≤ s'.rd := by
  intro n; induction n with
  | zero => intro s s' h; cases h; exact Nat.le_refl _
  | succ n ih =>
    intro s s' h
    unfold World.run at h
    split at h
    · cases h
    · rename_i t e
      obtain ⟨f, h1, _⟩ := step_eq.1 e
      exact Nat.le_trans (aop_rd h1) (ih _ _ h)

theorem run_same (σ' : Nat → Elt) : ∀ n s s', W.run m σ n s = some s' → s'.rd = s.rd → W.run m σ' n s = some s' := by
  intro n; induction n with
  | zero => intro s s' h _; exact h
  | succ n ih =>
    intro s s' h hr
    unfold World.run at h ⊢
    split at h
    · cases h
    · rename_i t e
      obtain ⟨f, h1, h2⟩ := step_eq.1 e
      have l1 := aop_rd h1
      have l2 := run_rd _ _ _ h
      rw [step_eq.2 ⟨f, aop_same h1 (by omega), h2⟩]
      exact ih _ _ h (by omega)

/-- 읽지 않고 같은 상태로 돌아왔으면 영원히 돈다 -/
theorem ever_loop {s K} (hK : 1 ≤ K) (h : W.run m σ K s = some s) : W.Ever m s := by
  refine .inl fun σ' n => ?_
  have h := run_same σ' K s s h rfl
  have key : ∀ N, W.run m σ' (N * K) s = some s := by
    intro N; induction N with
    | zero => rw [Nat.zero_mul]; rfl
    | succ N ih => rw [Nat.succ_mul, wrun_add, ih]; exact h
  have e : n * K = n + (n * K - n) := by have := Nat.le_mul_of_pos_right n hK; omega
  have h2 := key n
  rw [e, wrun_add] at h2
  cases h3 : W.run m σ' n s with
  | none => rw [h3] at h2; cases h2
  | some s' =>
    rw [h3] at h2
    exact ⟨s', rfl, Nat.le_antisymm (run_rd _ _ _ h2) (run_rd _ _ _ h3)⟩

end Aheui
