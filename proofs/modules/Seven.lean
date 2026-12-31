import Once
import Twos
/-! # 7자 풀이의 모양 (64비트) -/
namespace Aheui

/-- 부호 있는 64비트로 감싸기 -/
def wrap64 (v : Int) : Int := (v + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

theorem nice_wrap64 : Nice wrap64 := by
  constructor
  · intro v h1 h2; unfold wrap64; omega
  · intro v h; unfold wrap64; omega

/-- 64비트로 줄여도 그대로이다. -/
theorem Vq.wrap {a b} (h : Vq a b) : Vq (wrap64 a) (wrap64 b) := by
  have wr : ∀ v, ∃ t : Int, wrap64 v = v + 2 ^ 64 * t := fun v => ⟨-((v + 9223372036854775808) / 18446744073709551616), by unfold wrap64; omega⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨i, p, q, rfl, rfl⟩
  · exact .inl ⟨by decide, by decide⟩
  · by_cases hi : 64 ≤ i
    · have z : ∀ x : Int, wrap64 (2 ^ i * x) = 0 := fun x => by
        obtain ⟨j, rfl⟩ : ∃ j, i = 64 + j := ⟨i - 64, by omega⟩
        rw [Int.pow_add, Int.mul_assoc]
        generalize 2 ^ j * x = y
        unfold wrap64; omega
      exact .inl ⟨z _, z _⟩
    · have key : ∀ x : Int, ∃ y, wrap64 (2 ^ i * (2 * x + 1)) = 2 ^ i * (2 * y + 1) := fun x => by
        obtain ⟨t, e⟩ := wr (2 ^ i * (2 * x + 1))
        obtain ⟨j, hj⟩ : ∃ j, 64 = i + (j + 1) := ⟨63 - i, by omega⟩
        refine ⟨x + 2 ^ j * t, ?_⟩
        rw [e, hj, Int.pow_add, Int.pow_succ, Int.mul_assoc, ← Int.mul_add]
        congr 1
        rw [Int.mul_comm (2 ^ j) 2, Int.mul_assoc]; omega
      obtain ⟨y, h1⟩ := key p; obtain ⟨z, h2⟩ := key q
      exact .inr ⟨i, y, z, h1, h2⟩

variable {w : Int → Int} {src : List Char}

/-- **7자 풀이의 모양.** 한글 7자 이하의 풀이가 `상`(큐)을 쓴다면, 그 7자는 정확히
  ㅎ, 맣, 밯, ㅊ, ㅃ, 상 과 산술 하나이고, 그 산술은 다·타 가운데 하나다. -/
theorem seven_shape (W : Nice w) (V : ∀ {a b}, Vq a b → Vq (w a) (w b)) (h : Solves w src) (h7 : hangulCount src ≤ 7) (hq : Uses src (.sel 21)) :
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
  · exact absurd h (no_mul_any V fun k => by
      have := ok [.mul] (by simp) k; unfold Okay at this; unfold Omu
      rcases this with e | e | e | e | e | e | e | e | ⟨e, _⟩ | e <;> first | (rw [e]; simp; done) | (rw [List.mem_singleton.1 e]; simp))
  · simp
  all_goals exact absurd h (no_shrink W.small src fun k => .inl (ok _ (by simp) k))

end Aheui
#print axioms Aheui.need_two_makers
#print axioms Aheui.seven_shape
