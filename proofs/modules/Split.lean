/-! # 조각들이 모든 경우를 덮는가
  탐색을 여러 파일로 나눌 때, 조각 하나는 처음 몇 걸음에 갈 쪽의 집합들이다. 어떤 길로 가든 맞는 조각이 하나는 있다는 것을 확인한다.
  `타` 와 `다` 의 탐색이 함께 쓴다. 한 걸음 `step` 과 자리의 번호 `lab` 만 다르다. -/
namespace Aheui

/-- 다음 자리의 번호가 k 일 때 남는 조각들 -/
def tls (k : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | [] :: ps => tls k ps
  | (A :: t) :: ps => if A.testBit k then t :: tls k ps else tls k ps
/-- 번호가 B 보다 작은 어떤 자리들로 가든 조각 하나는 맞는다 -/
def cvr (B : Nat) : Nat → List (List Nat) → Bool
  | 0, _ => false
  | n+1, ps => ps.any List.isEmpty || (List.range B).all fun k => cvr B n (tls k ps)

theorem tls_mem {k t} : ∀ {ps : List (List Nat)}, t ∈ tls k ps → ∃ A, A :: t ∈ ps ∧ A.testBit k = true := by
  intro ps; induction ps with
  | nil => intro h; cases h
  | cons p ps ih =>
    intro h
    have rest : t ∈ tls k ps → ∃ A, A :: t ∈ p :: ps ∧ A.testBit k = true := fun h => by
      obtain ⟨A, h1, h2⟩ := ih h; exact ⟨A, List.mem_cons_of_mem _ h1, h2⟩
    cases p with
    | nil => exact rest h
    | cons A u =>
      unfold tls at h
      split at h
      · rename_i hA
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨A, List.mem_cons_self .., hA⟩
        · exact rest h
      · exact rest h

variable {S : Type} {step : S → Option S} {lab : S → Nat}
/-- s 에서 떠난 길이 조각이 정한 쪽으로 간다 -/
def Hits (step : S → Option S) (lab : S → Nat) : List Nat → S → Prop
  | [], _ => True
  | A :: t, s => ∀ s', step s = some s' → A.testBit (lab s') = true ∧ Hits step lab t s'

theorem cvr_ok {I : S → Prop} {B} (hB : 0 < B) (hI : ∀ s s', I s → step s = some s' → I s' ∧ lab s' < B) : ∀ {n ps s}, I s → cvr B n ps = true → ∃ q ∈ ps, Hits step lab q s := by
  have ne : ∀ {n ps}, cvr B n ps = true → ∃ p, p ∈ ps := by
    intro n; induction n with
    | zero => intro ps h; cases h
    | succ n ih =>
      intro ps h
      unfold cvr at h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨p, h1, _⟩ := List.any_eq_true.1 h; exact ⟨p, h1⟩
      · obtain ⟨t, ht⟩ := ih (List.all_eq_true.1 h 0 (List.mem_range.2 hB))
        obtain ⟨A, h1, _⟩ := tls_mem ht; exact ⟨_, h1⟩
  intro n; induction n with
  | zero => intro ps s _ h; cases h
  | succ n ih =>
    intro ps s hs h
    unfold cvr at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, h1, h2⟩ := List.any_eq_true.1 h
      exact ⟨q, h1, by rw [List.isEmpty_iff.1 h2]; trivial⟩
    · cases e : step s with
      | none =>
        obtain ⟨t, ht⟩ := ne (List.all_eq_true.1 h 0 (List.mem_range.2 hB))
        obtain ⟨A, h1, h2⟩ := tls_mem ht
        exact ⟨_, h1, fun s' hs => by rw [e] at hs; cases hs⟩
      | some s' =>
        obtain ⟨i1, i2⟩ := hI s s' hs e
        obtain ⟨t, ht, hh⟩ := ih i1 (List.all_eq_true.1 h _ (List.mem_range.2 i2))
        obtain ⟨A, h1, h2⟩ := tls_mem ht
        exact ⟨_, h1, fun s'' hs => by rw [e] at hs; cases hs; exact ⟨h2, hh⟩⟩

end Aheui
#print axioms Aheui.cvr_ok
