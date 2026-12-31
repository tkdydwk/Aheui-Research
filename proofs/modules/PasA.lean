import Quot
import TabP
/-! # 통로의 표
  통로는 마지막에 넣은 값을 따로 기억하고, `ㅃ` 은 그 값을 넣는다. 그래서 시각은 마지막으로 넣은 글자의 번호이다. 다른 것은 `Quot.lean` 의 표와 같다. -/
namespace Aheui.Quot

/-- 두 실행에서 자리가 바뀐 두 숫자 -/
def Ra (a b : Nat) (z : Int × Int) : Prop := z = ((a : Int), (b : Int)) ∨ z = (-(a : Int), -(b : Int))
instance {a b z} : Decidable (Ra a b z) := by unfold Ra; infer_instance
/-- 두 실행에서 같고 a 도 b 도 아닌 값 -/
def Eg (a b : Nat) (z : Int × Int) : Prop := z.1 = z.2 ∧ z.1.natAbs ≤ 57 ∧ z.1.natAbs ≠ a ∧ z.1.natAbs ≠ b
instance {a b z} : Decidable (Eg a b z) := by unfold Eg; infer_instance
def Da (a b : Nat) (z : Int × Int) : Prop := z.1.natAbs ≤ 49 ∧ z.2.natAbs ≤ 49 ∨ Ra a b z ∨ Eg a b z
instance {a b z} : Decidable (Da a b z) := by unfold Da; infer_instance

def chP (a b l0 : Nat) (cs : List (Nat × Int)) (tb : List (Ky × List Ky)) : Bool := tb.all fun e => decide (l0 ≤ e.1.1) && (decide (l0 < e.1.1) || has e.2 (l0, a, b)) &&
  (cs.all fun c => decide (c.1 < e.1.1) || has e.2 (c.1, c.2, c.2)) &&
  e.2.all fun w => decide (w.2.1 = 0 ↔ w.2.2 = 0) && decide (Da a b w.2) && decide (w.1 ≤ 2 → 0 ≤ w.2.1 ∧ w.2.1 ≤ 50) && (tb.any fun e' => ke e'.1 w) &&
    tb.all fun e' => !ke e'.1 w || e'.2.all fun u => decide (u.2.1 = 0) || has e.2 (u.1, w.2.1.fdiv u.2.1, w.2.2.fdiv u.2.2)
def cA : List (Nat × Int) := [(2, 10), (4, 10), (5, 54), (6, 10), (7, 48), (8, 10), (9, -1)]
def cB : List (Nat × Int) := [(4, 10), (6, 10), (7, 48), (8, 10), (9, -1)]
theorem tA_ok : chP 50 52 1 cA tA = true := by decide +kernel
theorem tB_ok : chP 52 54 3 cB tB = true := by decide +kernel
theorem rA : tA.any (fun e => ke e.1 (1, 50, 52)) = true := by decide +kernel
theorem rB : tB.any (fun e => ke e.1 (3, 52, 54)) = true := by decide +kernel

/-- 표의 성질 -/
structure Tb (a b l0 : Nat) (cs : List (Nat × Int)) (K : Ky → Prop) (R : Ky → Ky → Prop) : Prop where
  low : ∀ {v}, K v → l0 ≤ v.1
  rt : ∀ {v}, K v → v.1 = l0 → R v (l0, a, b)
  ch : ∀ {v c}, K v → c ∈ cs → v.1 ≤ c.1 → R v (c.1, c.2, c.2)
  zero : ∀ {v u}, R v u → (u.2.1 = 0 ↔ u.2.2 = 0)
  dig : ∀ {v u}, R v u → Da a b u.2
  pos : ∀ {v u}, R v u → u.1 ≤ 2 → 0 ≤ u.2.1 ∧ u.2.1 ≤ 50
  key : ∀ {v u}, R v u → K u
  comb : ∀ {v w u}, R v w → R w u → u.2.1 ≠ 0 → R v (u.1, w.2.1.fdiv u.2.1, w.2.2.fdiv u.2.2)
  root : K (l0, a, b)
def Kt (tb : List (Ky × List Ky)) (v : Ky) : Prop := ∃ l, (v, l) ∈ tb
def Rn (tb : List (Ky × List Ky)) (v u : Ky) : Prop := ∃ l, (v, l) ∈ tb ∧ u ∈ l

theorem tb_of {a b l0 cs tb} (h : chP a b l0 cs tb = true) (hr : tb.any (fun e => ke e.1 (l0, a, b)) = true) : Tb a b l0 cs (Kt tb) (Rn tb) := by
  have key : ∀ {v l}, (v, l) ∈ tb → (l0 ≤ v.1 ∧ (v.1 = l0 → (l0, (a : Int), (b : Int)) ∈ l) ∧ ∀ c ∈ cs, v.1 ≤ c.1 → (c.1, c.2, c.2) ∈ l) ∧
      ∀ w ∈ l, (w.2.1 = 0 ↔ w.2.2 = 0) ∧ Da a b w.2 ∧ (w.1 ≤ 2 → 0 ≤ w.2.1 ∧ w.2.1 ≤ 50) ∧ Kt tb w ∧ ∀ u, Rn tb w u → u.2.1 ≠ 0 → (u.1, w.2.1.fdiv u.2.1, w.2.2.fdiv u.2.2) ∈ l := fun {v l} hv => by
    have := List.all_eq_true.1 h _ hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, has_iff, List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a8⟩ := this
    refine ⟨⟨a1, fun q => a2.resolve_left (by omega), fun c hc q => (a3 c hc).resolve_left (by omega)⟩, fun w hw => ?_⟩
    obtain ⟨⟨⟨⟨b1, b2⟩, b0⟩, ⟨e, b3, b3'⟩⟩, b4⟩ := a8 w hw
    refine ⟨b1, b2, b0, ⟨e.2, by rw [← ke_iff.1 b3']; exact b3⟩, fun u ⟨l', c1, c2⟩ h0 => ?_⟩
    rcases b4 _ c1 with q | q
    · rw [ke_iff.2 rfl] at q; cases q
    · exact (q u c2).resolve_left h0
  exact {
    low := fun ⟨l, h⟩ => (key h).1.1
    rt := fun ⟨l, h⟩ e => ⟨l, h, (key h).1.2.1 e⟩
    ch := fun ⟨l, h⟩ hc e => ⟨l, h, (key h).1.2.2 _ hc e⟩
    zero := fun ⟨l, h, h'⟩ => ((key h).2 _ h').1
    dig := fun ⟨l, h, h'⟩ => ((key h).2 _ h').2.1
    pos := fun ⟨l, h, h'⟩ => ((key h).2 _ h').2.2.1
    key := fun ⟨l, h, h'⟩ => ((key h).2 _ h').2.2.2.1
    comb := fun ⟨l, h, h'⟩ hu h0 => ⟨l, h, ((key h).2 _ h').2.2.2.2 _ hu h0⟩
    root := by obtain ⟨e, a, b⟩ := List.any_eq_true.1 hr; exact ⟨e.2, by rw [← ke_iff.1 b]; exact a⟩ }
theorem TA : Tb 50 52 1 cA (Kt tA) (Rn tA) := tb_of tA_ok rA
theorem TB : Tb 52 54 3 cB (Kt tB) (Rn tB) := tb_of tB_ok rB
end Aheui.Quot
#print axioms Aheui.Quot.TB
