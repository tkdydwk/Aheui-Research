import Div
/-! # 7자 풀이의 모양 (64비트) -/
namespace Aheui

/-- 산술 결과를 정규화하는 함수가 작은 수를 그대로 두고 4의 배수를 4의 배수로 보낸다. 무한 정밀도와 64비트가 모두 그렇다. -/
structure Nice (w : Int → Int) : Prop where
  small : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v
  four : ∀ v, (4 : Int) ∣ v → 4 ∣ w v

/-- 부호 있는 64비트로 감싸기 -/
def wrap64 (v : Int) : Int := (v + 9223372036854775808) % 18446744073709551616 - 9223372036854775808

theorem nice_id : Nice id := ⟨fun _ _ _ => rfl, fun _ h => h⟩
theorem nice_wrap64 : Nice wrap64 := by
  constructor
  · intro v h1 h2; unfold wrap64; omega
  · intro v h; unfold wrap64; omega

variable {w : Int → Int} {src : List Char}

/-- `방` 으로만 읽을 때, 값의 집합 P 가 닫혀 있고 10 이 없으면 모순 (입력을 고를 수 있다) -/
theorem closed_absurd_w (h : Solves w src) (hr : ¬ Uses src .readChr) (P : Int → Prop) (xs : List Int) (R : List (List Char))
    (hv : Valid xs) (h1 : 2 ≤ nl (text (sort xs))) (h0 : inputText xs ∈ R)
    (hR : ∀ i v r, i ∈ R → parseNum i = some (v, r) → P v ∧ r ∈ R)
    (p0 : P 0) (p10 : ¬ P 10)
    (hbin : ∀ o f, Uses src o → binFun w o = some f → ∀ b a v, P b → P a → f b a = some v → P v)
    (hpush : ∀ n, Uses src (.push n) → P (n : Int)) : False := by
  obtain ⟨n, out, he, ha⟩ := h _ hv
  have h0' : nl out = 0 := by
    refine eval_inv (P := P) (J := fun i => i ∈ R) (fun k => ?_) n _ _ _ ?_ he
    · have hu := fetch_uses src k
      refine ⟨?_, ?_, fun _ => hR, fun e => absurd e (fetch_ne (by decide) hr k), ?_⟩
      · intro f hf
        rcases hu with e | e
        · rw [e] at hf; cases hf
        · exact hbin _ f e hf
      · intro n e
        rcases hu with e' | e'
        · rw [e'] at e; cases e
        · exact hpush n (e ▸ e')
      · intro _ v hv
        exact chr_nl fun e => p10 (e ▸ hv)
    · exact ⟨fun _ _ hv => (by cases hv), p0, h0⟩
  have := nl_accept ha
  omega

def R4 : List (List Char) :=
  [inputText [8,12,16,20], text [8,12,16,20], text [12,16,20], text [16,20], text [20], []]

theorem r4_ok (P : Int → Prop) (p4 : P 4) (p8 : P 8) (p12 : P 12) (p16 : P 16) (p20 : P 20) :
    ∀ i v r, i ∈ R4 → parseNum i = some (v, r) → P v ∧ r ∈ R4 := by
  intro i v r hi hp
  have e0 : parseNum (inputText [8,12,16,20]) = some (4, text [8,12,16,20]) := by decide
  have e1 : parseNum (text [8,12,16,20]) = some (8, text [12,16,20]) := by decide
  have e2 : parseNum (text [12,16,20]) = some (12, text [16,20]) := by decide
  have e3 : parseNum (text [16,20]) = some (16, text [20]) := by decide
  have e4 : parseNum (text [20]) = some (20, []) := by decide
  have e5 : parseNum [] = none := by decide
  simp only [R4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with e | e | e | e | e | e <;> subst e
  · rw [e0] at hp; cases hp; exact ⟨p4, by simp [R4]⟩
  · rw [e1] at hp; cases hp; exact ⟨p8, by simp [R4]⟩
  · rw [e2] at hp; cases hp; exact ⟨p12, by simp [R4]⟩
  · rw [e3] at hp; cases hp; exact ⟨p16, by simp [R4]⟩
  · rw [e4] at hp; cases hp; exact ⟨p20, by simp [R4]⟩
  · rw [e5] at hp; cases hp

def T3 : List Int := [0, 1, 3, 9, 27, 81]

/-- 정리 2 의 64비트판: `밯` 이 없으면 값을 만드는 명령이 두 가지 필요하다. -/
theorem need_two_makers_w (W : Nice w) (h : Solves w src) (hr : ¬ Uses src .readChr) :
    ∃ a b, a ≠ b ∧ Maker a ∧ Maker b ∧ Uses src a ∧ Uses src b := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨o, ho, hu⟩ := need_arith h
  have only : ∀ x, Maker x → Uses src x → x = o := by
    intro x hx hxu
    apply Classical.byContradiction
    intro hne
    exact hn ⟨x, o, hne, hx, .inl ho, hxu, hu⟩
  have nopush : ∀ n, ¬ Uses src (.push n) := by
    intro n e
    have := only _ (.inr ⟨n, rfl⟩) e
    rw [← this] at ho; simp [arith] at ho
  have onlyb : ∀ x f, Uses src x → binFun w x = some f → x = o :=
    fun x f hx hf => only x (.inl (binFun_arith hf)) hx
  have v4 : Valid [8,12,16,20] := by unfold Valid; decide
  have dvd (hf3 : ∀ f, binFun w o = some f → ∀ b a v : Int, 4 ∣ b → 4 ∣ a → f b a = some v → 4 ∣ v) : False := by
    refine closed_absurd_w h hr (fun v => 4 ∣ v) _ R4 v4 (by decide) (by simp [R4])
      (r4_ok _ (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf; exact hf3 f (onlyb x f hx hf ▸ hf)
  simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e <;> subst e
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact W.four _ (Int.dvd_add h1 h2)
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact W.four _ (Int.dvd_mul_of_dvd_left h1)
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact W.four _ (Int.dvd_sub h1 h2)
  · refine closed_absurd_w h hr (fun v => v ∈ T3) [9,27,81] Rests valid3s (by decide) (by simp [Rests])
      (rests_ok _ (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf
    have := onlyb x f hx hf; subst this
    intro b a v h1 h2 h3; cases hf
    have t : ∀ b ∈ T3, ∀ a ∈ T3, a ≠ 0 → b.fdiv a ∈ T3 := by decide
    have t2 : ∀ x ∈ T3, -1000 ≤ x ∧ x ≤ 1000 := by decide
    simp only at h3
    split at h3
    · cases h3
    · rename_i h0
      have m := t b h1 a h2 h0
      rw [W.small _ (t2 _ m).1 (t2 _ m).2] at h3; cases h3; exact m
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf
    simp only at h3
    split at h3
    · cases h3
    · cases h3
      refine W.four _ ?_
      rw [Int.fmod_def]
      exact Int.dvd_sub h1 (Int.dvd_mul_of_dvd_left h2)
  · refine closed_absurd_w h hr (fun v => v ≠ 10) _ R4 v4 (by decide) (by simp [R4])
      (r4_ok _ (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf
    have := onlyb x f hx hf; subst this
    intro b a v h1 h2 h3; cases hf
    simp only at h3
    cases h3; split <;> decide

/-- **7자 풀이의 모양.** 한글 7자 이하의 풀이가 `상`(큐)을 쓴다면, 그 7자는 정확히
  ㅎ, 맣, 밯, ㅊ, ㅃ, 상 과 산술 하나이고, 그 산술은 다·타 가운데 하나다. -/
theorem seven_shape (W : Nice w) (h : Solves w src) (h7 : hangulCount src ≤ 7) (hq : Uses src (.sel 21)) :
    ∃ o, (o = .add ∨ o = .sub) ∧
      (∀ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o], Uses src x) ∧
      (∀ x, Uses src x → x = .nop ∨ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o]) := by
  have hH := need_halt h
  have hP := need_printChr h
  have hB := need_br h
  have hD := need_dup h
  have hR : Uses src .readChr := by
    apply Classical.byContradiction
    intro hr
    have hN : Uses src .readNum := (need_read h).resolve_right hr
    obtain ⟨a, b, hab, ma, mb, ua, ub⟩ := need_two_makers_w W h hr
    have hs : ∀ x, Maker x → x ≠ .sel 21 := by
      rintro x (hx | ⟨n, e⟩) e'
      · subst e'; simp [arith] at hx
      · rw [e'] at e; cases e
    have na := maker_ne ma
    have nb := maker_ne mb
    have := count_ops src [a, b, .sel 21, .readNum, .halt, .printChr, .br, .dup]
      (by simp [hab, na, nb, hs a ma, hs b mb]) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with e | e | e | e | e | e | e | e <;> subst e
        · exact ⟨na.1, ua⟩
        · exact ⟨nb.1, ub⟩
        · exact ⟨by decide, hq⟩
        · exact ⟨by decide, hN⟩
        · exact ⟨by decide, hH⟩
        · exact ⟨by decide, hP⟩
        · exact ⟨by decide, hB⟩
        · exact ⟨by decide, hD⟩)
    simp at this; omega
  obtain ⟨o, ho, hu⟩ := need_arith h
  have no := arith_ne ho
  have ns : o ≠ .sel 21 := by intro e; subst e; simp [arith] at ho
  have all : ∀ x ∈ [Op.halt, .printChr, .readChr, .br, .dup, .sel 21, o], x ≠ .nop ∧ Uses src x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with e | e | e | e | e | e | e <;> subst e
    · exact ⟨by decide, hH⟩
    · exact ⟨by decide, hP⟩
    · exact ⟨by decide, hR⟩
    · exact ⟨by decide, hB⟩
    · exact ⟨by decide, hD⟩
    · exact ⟨by decide, hq⟩
    · exact ⟨no.1, hu⟩
  have nd : [Op.halt, .printChr, .readChr, .br, .dup, .sel 21, o].Nodup := by
    simp [no.2.1.symm, no.2.2.1.symm, no.2.2.2.2.1.symm, no.2.2.2.2.2.1.symm, no.2.2.2.2.2.2.1.symm, ns.symm]
  have cover : ∀ x, Uses src x → x = .nop ∨ x ∈ [Op.halt, .printChr, .readChr, .br, .dup, .sel 21, o] := by
    intro x hx
    apply Classical.byContradiction
    intro hc
    have hc1 : x ≠ .nop := fun e => hc (.inl e)
    have hc2 := fun e => hc (.inr e)
    have := count_ops src (x :: [Op.halt, .printChr, .readChr, .br, .dup, .sel 21, o]) (List.nodup_cons.2 ⟨hc2, nd⟩) (by
      intro y hy
      rcases List.mem_cons.1 hy with e | e
      · exact e ▸ ⟨hc1, hx⟩
      · exact all y e)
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
  refine ⟨o, ?_, fun x hx => (all x hx).2, cover⟩
  simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e <;> subst e
  · simp
  · exact absurd h (no_mul W.small W.four src (ok _ (by simp)))
  · simp
  · exact absurd h (no_div W.small src (ok _ (by simp)))
  · exact absurd h (no_modcmp W.small src (ok _ (by simp)))
  · exact absurd h (no_modcmp W.small src (ok _ (by simp)))

theorem seven_shape_64 (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (hq : Uses src (.sel 21)) :
    ∃ o, (o = .add ∨ o = .sub) ∧
      (∀ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o], Uses src x) ∧
      (∀ x, Uses src x → x = .nop ∨ x ∈ [.halt, .printChr, .readChr, .br, .dup, .sel 21, o]) :=
  seven_shape nice_wrap64 h h7 hq

end Aheui
#print axioms Aheui.need_two_makers_w
#print axioms Aheui.seven_shape_64
