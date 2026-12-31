import Phase
import Lower64
/-! # 8자 이하에서 `타` 만 쓰면 `ㅃ` 이 두 칸이다
  `no_sub_one` 을 `eight_cases` 와 7자 정리에서 쓰기 좋게 고친 것이다. -/
namespace Aheui
variable {src : List Char}

/-- 명령 o 가 두 칸에 있다. -/
def Twice (src : List Char) (o : Op) : Prop := ∃ p p', p ≠ p' ∧ HasOp (rows src) o p ∧ HasOp (rows src) o p'

/-- **한글 8자 이하의 풀이에서 산술이 `타` 뿐이면 `ㅃ` 이 두 칸 이상이다.** -/
theorem sub_twice (h : Solves wrap64 src) (h8 : hangulCount src ≤ 8) (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) : Twice src .dup := by
  apply Classical.byContradiction; intro hn
  refine Wall.no_sub_one h h8 hok fun k k' hk hk' => Classical.byContradiction fun e => hn ⟨_, _, e, hasop_fetch (by decide) hk, hasop_fetch (by decide) hk'⟩

/-- 서로 다른 명령이 글자 수만큼 있으면 두 칸에 있는 명령은 없다. -/
theorem not_twice {L : List Op} (hL : L.Nodup) (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) (hc : hangulCount src ≤ L.length) {o} (ho : o ∈ L) : ¬ Twice src o :=
  fun ⟨_, _, e, a, b⟩ => e (cell_uniq hL hu hc ho a b)

/-- **`타` 를 쓰는 7자 이하의 풀이는 없다.** -/
theorem no_sub (src : List Char) (h7 : hangulCount src ≤ 7) (hs : Uses src .sub) : ¬ Solves wrap64 src := fun h => by
  obtain ⟨o, ho, h1, h2⟩ := seven_only h h7
  have ho : o = .sub := by
    rcases ho with rfl | rfl
    · rcases h2 _ hs with e | e
      · cases e
      · simp at e
    · rfl
  subst ho
  refine not_twice (L := [Op.sub, .readChr, .halt, .printChr, .br, .dup, .sel 21]) (by decide) (fun o ho => ⟨fun e => by subst e; simp at ho, h1 o (by revert ho; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (e | e | e | e | e | e | e) <;> simp [e])⟩) h7 (o := .dup) (by simp) (sub_twice h (by omega) fun k => ?_)
  rcases fetch_uses src k with e | e
  · exact .inl e
  · rcases h2 _ e with e | e
    · exact .inl e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      unfold Okay
      rcases e with e | e | e | e | e | e | e <;> rw [e] <;> simp [arith]

/-- **한글 7자 이하의 풀이가 있다면 `다` 를 쓴다.** -/
theorem seven_uses_add (src : List Char) (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : Uses src .add := by
  obtain ⟨o, ho, h1, _⟩ := seven_only h h7
  rcases ho with e | e
  · subst e; exact h1 _ (by simp)
  · subst e; exact absurd h (no_sub src h7 (h1 _ (by simp)))

end Aheui
#print axioms Aheui.no_sub
#print axioms Aheui.seven_uses_add
