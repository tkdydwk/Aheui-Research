import Flight
import View
/-! # 실제 실행의 길
  `상` 을 지난 뒤에는 큐 하나만 쓴다(`veval … 21`). 빈칸을 지나는 일과, ㅎ 이나 맣 에 닿은 실행이 어떻게 끝나는지를 적어 둔다. -/
namespace Aheui
variable {g : List (List Char)} {w : Int → Int}

/-- 큐와 입력이 무엇이든, k 에서 끝까지 가는 실행은 그대로 k' 를 지난다 -/
def To (w : Int → Int) (g : List (List Char)) (k k' : Ctl) : Prop :=
  ∀ n l i T, veval w g n k 21 l i = some T → ∃ n', n' ≤ n ∧ veval w g n' k' 21 l i = some T

theorem To.rfl' {k} : To w g k k := fun n _ _ _ h => ⟨n, Nat.le_refl _, h⟩
theorem To.trans {k k' k''} (h : To w g k k') (h' : To w g k' k'') : To w g k k'' := fun n l i T e => by
  obtain ⟨a, a1, a2⟩ := h n l i T e
  obtain ⟨b, b1, b2⟩ := h' a l i T a2
  exact ⟨b, Nat.le_trans b1 a1, b2⟩
theorem to_step {k} (h : ∀ l i, vexec w (fetch g k) 21 l i = .ok true [] 21 l i) : To w g k (next g k true) := fun n l i T e => by
  obtain ⟨m, h1, h2⟩ := vstep' e (h l i); exact ⟨m, by omega, h2⟩
theorem land_to {k k'} (h : Land g k k') : To w g k k' := by
  induction h with
  | here _ => exact .rfl'
  | more hb _ ih => exact (to_step fun l i => by rw [blank_fetch hb]; rfl).trans ih

/-- 끝까지 가는 실행은 빈칸을 지나 글자에 닿는다 -/
theorem veval_land {s l i} : ∀ {n k T}, veval w g n k s l i = some T → ∃ k', Land g k k' := by
  intro n; induction n with
  | zero => intro k T h; cases h
  | succ n ih =>
    intro k T h
    by_cases hb : Blank g k
    · obtain ⟨_, h2, _⟩ := veval_ok (f := true) (o := []) (s' := s) (l' := l) (i' := i) (by rw [blank_fetch hb]; rfl) h
      obtain ⟨k', h⟩ := ih h2; exact ⟨k', .more hb h⟩
    · exact ⟨k, .here hb⟩

theorem land_hg {k k'} (h : Land g k k') : Hg g k'.r k'.c := by
  induction h with
  | here h => exact Classical.not_not.1 h
  | more _ _ ih => exact ih

/-- 멈추거나, 큐의 맨 앞을 찍는다 -/
def Ev (l : List Int) (T : List Char) : Prop := T = [] ∨ ∃ a t T', l = a :: t ∧ T = chr a :: T'

/-- k 에서 빈 큐가 아닌 채로 끝까지 가는 실행은 모두 멈추거나 큐의 맨 앞을 찍는다 -/
def Stops (w : Int → Int) (g : List (List Char)) (k : Ctl) : Prop := ∀ n l i T, l ≠ [] → veval w g n k 21 l i = some T → Ev l T
theorem Stops.back {k k'} (h : To w g k k') (hs : Stops w g k') : Stops w g k := fun n l i T hl e => by
  obtain ⟨n', _, e'⟩ := h n l i T e
  exact hs n' l i T hl e'

theorem halt_stops {k} (h : fetch g k = .halt) : Stops w g k := fun n l i T _ e => by
  cases n with
  | zero => cases e
  | succ n => unfold veval at e; rw [h] at e; exact .inl (Option.some.inj e).symm
theorem print_stops {k} (h : fetch g k = .printChr) : Stops w g k := fun n l i T hl e => by
  cases n with
  | zero => cases e
  | succ n =>
    unfold veval at e; rw [h] at e
    cases l with
    | nil => exact absurd rfl hl
    | cons a t =>
      right
      have e : (veval w g n (next g k true) 21 t i).map ([chr a] ++ ·) = some T := e
      cases e2 : veval w g n (next g k true) 21 t i with
      | none => rw [e2] at e; cases e
      | some T' => rw [e2] at e; exact ⟨a, t, T', rfl, (Option.some.inj e).symm⟩

end Aheui
#print axioms Aheui.veval_land
