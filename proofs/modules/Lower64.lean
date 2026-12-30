import StackH
/-! # 64비트에서의 하한: 모든 풀이 7자, `밯` 없이 8자, `밯` 없이 `망` 을 쓰면 9자 -/
namespace Aheui
variable {src : List Char}

/-- 저장 공간을 고르거나 옮기는 명령 -/
def Mover (o : Op) : Prop := (∃ j, o = .sel j) ∨ ∃ j, o = .mov j

theorem mover_ne {o : Op} (h : Mover o) : o ≠ .nop ∧ o ≠ .halt ∧ o ≠ .printChr ∧ o ≠ .printNum ∧ o ≠ .readNum ∧ o ≠ .readChr ∧ o ≠ .br ∧ o ≠ .dup ∧ ¬ Maker o := by
  rcases h with ⟨j, e⟩ | ⟨j, e⟩ <;> subst e <;> simp [Maker, arith]

/-- 정리 S 의 다른 꼴: `상` 이 없으면 서로 다른 `ㅅ`·`ㅆ` 명령이 두 가지 이상 있다. -/
theorem two_movers (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hq : ¬ Uses src (.sel 21)) :
    ∃ x y, x ≠ y ∧ Mover x ∧ Mover y ∧ Uses src x ∧ Uses src y := by
  apply Classical.byContradiction
  intro hn
  have uni : ∀ x y, Mover x → Mover y → Uses src x → Uses src y → x = y := by
    intro x y hx hy ux uy
    apply Classical.byContradiction
    intro hne; exact hn ⟨x, y, hne, hx, hy, ux, uy⟩
  by_cases hs : ∃ j, Uses src (.sel j)
  · obtain ⟨j, hj⟩ := hs
    refine theorem_S (t := j) (fun e => hq (e ▸ hj)) (fun k => ?_) hc h
    rcases fetch_uses src k with e | e
    · rw [e]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [hi] at e
        have := uni _ _ (.inl ⟨i, rfl⟩) (.inl ⟨j, rfl⟩) e hj
        simpa using this
      · rw [hi] at e
        have := uni _ _ (.inr ⟨i, rfl⟩) (.inl ⟨j, rfl⟩) e hj
        cases this
  · refine theorem_S (t := 0) (by decide) (fun k => ?_) hc h
    rcases fetch_uses src k with e | e
    · rw [e]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · exact ⟨fun i hi => absurd ⟨i, hi ▸ e⟩ hs, fun _ _ => rfl⟩

/-- 그러므로 `ㅅ`·`ㅆ` 이 적어도 하나는 있다. -/
theorem need_mover (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) : ∃ x, Mover x ∧ Uses src x := by
  by_cases hq : Uses src (.sel 21)
  · exact ⟨_, .inl ⟨21, rfl⟩, hq⟩
  · obtain ⟨x, _, _, hx, _, ux, _⟩ := two_movers h hc hq
    exact ⟨x, hx, ux⟩

/-- 꼭 필요한 명령 여섯 가지 -/
theorem need_six (h : Solves wrap64 src) : ∃ r o, (r = .readNum ∨ r = .readChr) ∧ o ∈ arith ∧
    [r, o, .halt, .printChr, .br, .dup].Nodup ∧ ∀ x ∈ [r, o, .halt, .printChr, .br, .dup], x ≠ .nop ∧ Uses src x := by
  obtain ⟨o, ho, hu⟩ := need_arith h
  have n := arith_ne ho
  have mk : ∀ r : Op, (r = .readNum ∨ r = .readChr) → Uses src r → ∃ r o, (r = .readNum ∨ r = .readChr) ∧ o ∈ arith ∧
    [r, o, .halt, .printChr, .br, .dup].Nodup ∧ ∀ x ∈ [r, o, .halt, .printChr, .br, .dup], x ≠ .nop ∧ Uses src x := by
    intro r hr hru
    refine ⟨r, o, hr, ho, ?_, ?_⟩
    · have : r ≠ o := by rcases hr with e | e <;> subst e <;> intro e' <;> simp_all
      rcases hr with e | e <;> subst e <;> simp_all
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with e | e | e | e | e | e <;> subst e
      · exact ⟨by rcases hr with e | e <;> subst e <;> decide, hru⟩
      · exact ⟨n.1, hu⟩
      · exact ⟨by decide, need_halt h⟩
      · exact ⟨by decide, need_printChr h⟩
      · exact ⟨by decide, need_br h⟩
      · exact ⟨by decide, need_dup h⟩
  rcases need_read h with e | e
  · exact mk _ (.inl rfl) e
  · exact mk _ (.inr rfl) e

theorem not_mem_six {r o x : Op} (hr : r = .readNum ∨ r = .readChr) (ho : o ∈ arith) (hx : Mover x) :
    x ∉ [r, o, .halt, .printChr, .br, .dup] := by
  have n := mover_ne hx
  have h1 : x ≠ r := by rcases hr with e | e <;> subst e; exact n.2.2.2.2.1; exact n.2.2.2.2.2.1
  have h2 : x ≠ o := fun e => n.2.2.2.2.2.2.2.2 (.inl (e ▸ ho))
  simp [h1, h2, n.2.1, n.2.2.1, n.2.2.2.2.2.2.1, n.2.2.2.2.2.2.2.1]

/-- **64비트 하한 1.** 모든 풀이에는 한글이 7자 이상 있다. -/
theorem lower7_64 (h : Solves wrap64 src) : 7 ≤ hangulCount src := by
  by_cases hc : hangulCount src ≤ 2^20
  · obtain ⟨r, o, hr, ho, nd, hu⟩ := need_six h
    obtain ⟨x, hx, ux⟩ := need_mover h hc
    refine count_ops src (x :: [r, o, .halt, .printChr, .br, .dup]) (List.nodup_cons.2 ⟨not_mem_six hr ho hx, nd⟩) ?_
    intro y hy
    rcases List.mem_cons.1 hy with e | e
    · exact e ▸ ⟨(mover_ne hx).1, ux⟩
    · exact hu y e
  · have : (7 : Nat) ≤ 2^20 := by decide
    omega

theorem makers_list (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) (hc : hangulCount src ≤ 2^20) :
    ∃ x a b, Mover x ∧ [x, a, b, .readNum, .halt, .printChr, .br, .dup].Nodup ∧ Maker a ∧ Maker b ∧
      ∀ y ∈ [x, a, b, .readNum, .halt, .printChr, .br, .dup], y ≠ .nop ∧ Uses src y := by
  obtain ⟨x, hx, ux⟩ := need_mover h hc
  obtain ⟨a, b, hab, ma, mb, ua, ub⟩ := need_two_makers_w nice_wrap64 h hr
  have hN : Uses src .readNum := (need_read h).resolve_right hr
  have na := maker_ne ma
  have nb := maker_ne mb
  have nx := mover_ne hx
  have xa : x ≠ a := fun e => nx.2.2.2.2.2.2.2.2 (e ▸ ma)
  have xb : x ≠ b := fun e => nx.2.2.2.2.2.2.2.2 (e ▸ mb)
  refine ⟨x, a, b, hx, by simp [hab, na, nb, nx, xa, xb], ma, mb, ?_⟩
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with e | e | e | e | e | e | e | e <;> subst e
  · exact ⟨nx.1, ux⟩
  · exact ⟨na.1, ua⟩
  · exact ⟨nb.1, ub⟩
  · exact ⟨by decide, hN⟩
  · exact ⟨by decide, need_halt h⟩
  · exact ⟨by decide, need_printChr h⟩
  · exact ⟨by decide, need_br h⟩
  · exact ⟨by decide, need_dup h⟩

/-- **64비트 하한 2.** `밯` 을 쓰지 않는 풀이에는 한글이 8자 이상 있다. -/
theorem lower8_64 (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) : 8 ≤ hangulCount src := by
  by_cases hc : hangulCount src ≤ 2^20
  · obtain ⟨x, a, b, _, nd, _, _, hu⟩ := makers_list h hr hc
    exact count_ops src _ nd hu
  · have : (8 : Nat) ≤ 2^20 := by decide
    omega

/-- **64비트 하한 3.** `밯` 을 쓰지 않고 `망` 을 쓰는 풀이에는 한글이 9자 이상 있다. -/
theorem lower9_64 (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) (hp : Uses src .printNum) : 9 ≤ hangulCount src := by
  by_cases hc : hangulCount src ≤ 2^20
  · obtain ⟨x, a, b, hx, nd, ma, mb, hu⟩ := makers_list h hr hc
    have na := maker_ne ma
    have nb := maker_ne mb
    have nx := mover_ne hx
    refine count_ops src (.printNum :: [x, a, b, .readNum, .halt, .printChr, .br, .dup]) (List.nodup_cons.2 ⟨?_, nd⟩) ?_
    · simp [na.2.2.2.2.2.2.2.symm, nb.2.2.2.2.2.2.2.symm, nx.2.2.2.1.symm]
    · intro y hy
      rcases List.mem_cons.1 hy with e | e
      · exact e ▸ ⟨by decide, hp⟩
      · exact hu y e
  · have : (9 : Nat) ≤ 2^20 := by decide
    omega

/-- **7자 풀이의 모양.** 64비트에서 한글이 7자인 풀이는 ㅎ 맣 밯 ㅊ ㅃ 상 과 다·타 가운데 하나를 꼭 한 번씩 쓴다. -/
theorem seven_only (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) :
    ∃ o, (o = .add ∨ o = .sub) ∧
      (∀ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o], Uses src x) ∧
      (∀ x, Uses src x → x = .nop ∨ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o]) := by
  by_cases hq : Uses src (.sel 21)
  · exact seven_shape nice_wrap64 h h7 hq
  · exfalso
    have hc : hangulCount src ≤ 2^20 := Nat.le_trans h7 (by decide)
    obtain ⟨r, o, hr, ho, nd, hu⟩ := need_six h
    obtain ⟨x, y, hxy, hx, hy, ux, uy⟩ := two_movers h hc hq
    have := count_ops src (x :: y :: [r, o, .halt, .printChr, .br, .dup])
      (List.nodup_cons.2 ⟨by simp only [List.mem_cons]; exact fun h => h.elim hxy (fun h => not_mem_six hr ho hx (by simpa using h)),
        List.nodup_cons.2 ⟨not_mem_six hr ho hy, nd⟩⟩) (by
      intro z hz
      rcases List.mem_cons.1 hz with e | e
      · exact e ▸ ⟨(mover_ne hx).1, ux⟩
      · rcases List.mem_cons.1 e with e | e
        · exact e ▸ ⟨(mover_ne hy).1, uy⟩
        · exact hu z e)
    simp at this; omega

end Aheui
#print axioms Aheui.lower7_64
#print axioms Aheui.lower8_64
#print axioms Aheui.lower9_64
#print axioms Aheui.seven_only
