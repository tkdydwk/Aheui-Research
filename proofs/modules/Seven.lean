import Once
/-! # 7자 풀이의 모양 (64비트) -/
namespace Aheui

/-- 부호 있는 64비트로 감싸기 -/
def wrap64 (v : Int) : Int := (v + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

theorem nice_wrap64 : Nice wrap64 := by
  constructor
  · intro v h1 h2; unfold wrap64; omega
  · intro v h; unfold wrap64; omega

variable {w : Int → Int} {src : List Char}

/-- **7자 풀이의 모양.** 한글 7자 이하의 풀이가 `상`(큐)을 쓴다면, 그 7자는 정확히
  ㅎ, 맣, 밯, ㅊ, ㅃ, 상 과 산술 하나이고, 그 산술은 다·타 가운데 하나다. -/
theorem seven_shape (W : Nice w) (h : Solves w src) (h7 : hangulCount src ≤ 7) (hq : Uses src (.sel 21)) :
    ∃ o, (o = .add ∨ o = .sub) ∧
      (∀ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o], Uses src x) ∧
      (∀ x, Uses src x → x = .nop ∨ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o]) := by
  have hR : Uses src .readChr := by
    apply Classical.byContradiction
    intro hr
    obtain ⟨a, b, ma, mb, hu⟩ := need_makers W h hr
    have hs : ∀ x, Maker x → .sel 21 ≠ x := by
      rintro x (hx | ⟨n, e⟩) e'
      · subst e'; simp [arith] at hx
      · rw [← e'] at e; cases e
    have := (hu.cons (x := .sel 21) (by simp [hs a ma, hs b mb]) (by decide) hq).count
    simp at this; omega
  obtain ⟨o, ho, hu⟩ := need_arith h
  have no := arith_ne ho
  have ns : o ≠ .sel 21 := by intro e; subst e; simp [arith] at ho
  have all : Has src [.halt, .printChr, .readChr, .br, .dup, .sel 21, o] := by
    refine ⟨by simp [no.2.1.symm, no.2.2.1.symm, no.2.2.2.2.1.symm, no.2.2.2.2.2.1.symm, no.2.2.2.2.2.2.1.symm, ns.symm], fun x hx => ?_⟩
    have h4 := (need_four h).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx h4
    rcases hx with e | e | e | e | e | e | e
    · exact h4 x (by simp [e])
    · exact h4 x (by simp [e])
    · exact e ▸ ⟨by decide, hR⟩
    · exact h4 x (by simp [e])
    · exact h4 x (by simp [e])
    · exact e ▸ ⟨by decide, hq⟩
    · exact e ▸ ⟨no.1, hu⟩
  have cover : ∀ x, Uses src x → x = .nop ∨ x ∈ [Op.halt, .printChr, .readChr, .br, .dup, .sel 21, o] := by
    intro x hx
    apply Classical.byContradiction
    intro hc
    have := (all.cons (fun e => hc (.inr e)) (fun e => hc (.inl e)) hx).count
    simp at this; omega
  have ok : ∀ A : List Op, o ∈ A → ∀ k, Okay A (fetch (rows src) k) := by
    intro A hA k
    unfold Okay
    rcases fetch_uses src k with e | e
    · exact .inl e
    · rcases cover _ e with e | e
      · exact .inl e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
        rcases e with e | e | e | e | e | e | e <;> rw [e] <;> simp [hA, ho]
  refine ⟨o, ?_, fun x hx => (all.2 x hx).2, cover⟩
  simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e <;> subst e
  · simp
  · exact absurd h (no_mul W.small W.four src fun k => .inl (ok _ (by simp) k))
  · simp
  all_goals exact absurd h (no_shrink W.small src fun k => .inl (ok _ (by simp) k))

end Aheui
#print axioms Aheui.need_two_makers
#print axioms Aheui.seven_shape
