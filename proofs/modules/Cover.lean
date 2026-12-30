import Reduce
/-! # 표의 모든 되풀이에 없앨 까닭이 있다 -/
namespace Aheui
noncomputable section

/-- 표의 첫 줄이 그 되풀이의 것인가 -/
def fst2 {α : Type} (u w : Nat) : List (Nat × Nat × α) → Bool
  | (u', w', _) :: _ => Nat.beq w' w && Nat.beq u' u
  | [] => false
/-- 정렬된 목록 l 의 되풀이마다 A 나 B 에 줄이 있거나 f 가 참이다. A 와 B 도 같은 순서로 정렬되어 있다. -/
def cov (f : Nat → Nat → Bool) : List (Nat × Nat) → List Row1 → List Row2 → Bool
  | [], _, _ => true
  | (u, w) :: l, A, B =>
    if fst2 u w A then cov f l A.tail B
    else if fst2 u w B then cov f l A B.tail
    else f u w && cov f l A B
theorem cov_ok {f : Nat → Nat → Bool} {P1 : Row1 → Prop} {P2 : Row2 → Prop} : ∀ {l A B}, cov f l A B = true → (∀ r ∈ A, P1 r) → (∀ r ∈ B, P2 r) → ∀ u w, (u, w) ∈ l → (∃ cr, P1 (u, w, cr)) ∨ (∃ cr, P2 (u, w, cr)) ∨ f u w = true := by
  intro l; induction l with
  | nil => intro A B _ _ _ u w h; cases h
  | cons x l ih =>
    intro A B h hA hB u w hm
    obtain ⟨u0, w0⟩ := x
    unfold cov at h
    split at h
    · rename_i h1
      cases A with
      | nil => cases h1
      | cons r A =>
        obtain ⟨u', w', cr⟩ := r
        have h1 : (Nat.beq w' w0 && Nat.beq u' u0) = true := h1
        simp only [Bool.and_eq_true] at h1
        rcases List.mem_cons.1 hm with e | hm
        · cases e
          have := hA _ (List.mem_cons_self ..)
          rw [Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2] at this
          exact .inl ⟨cr, this⟩
        · exact ih h (fun r hr => hA r (List.mem_cons_of_mem _ hr)) hB u w hm
    · split at h
      · rename_i h1
        cases B with
        | nil => cases h1
        | cons r B =>
          obtain ⟨u', w', cr⟩ := r
          have h1 : (Nat.beq w' w0 && Nat.beq u' u0) = true := h1
          simp only [Bool.and_eq_true] at h1
          rcases List.mem_cons.1 hm with e | hm
          · cases e
            have := hB _ (List.mem_cons_self ..)
            rw [Nat.eq_of_beq_eq_true h1.1, Nat.eq_of_beq_eq_true h1.2] at this
            exact .inr (.inl ⟨cr, this⟩)
          · exact ih h hA (fun r hr => hB r (List.mem_cons_of_mem _ hr)) u w hm
      · rw [Bool.and_eq_true] at h
        rcases List.mem_cons.1 hm with e | hm
        · cases e; exact .inr (.inr h.1)
        · exact ih h.2 hA hB u w hm

/-- 증명서가 없는 되풀이: 입력의 수를 세거나, 0 이 나온 뒤를 살핀 것 -/
def fW (L : List (List Nat)) (ps : List (Nat × Nat)) (c : List Nat) (tz : Tz) (u w : Nat) : Bool :=
  ((ps.any fun r => Nat.beq r.1 u && Nat.beq r.2 w) && rnH (dcd u ++ (dcd w).drop (dcd u).length) [] (c ++ L.getD 0 []) && [113, 114, 115, 116].all fun n => pok n (u, w)) || !(tz.look u w fun _ _ => false)
theorem fW_ok {L ps c tz u w} (hc : c ≠ []) (h : fW L ps c tz u w = true) : Why L ps c tz u w := by
  unfold fW at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨⟨r, h1, h2, h3⟩, h4⟩, h5⟩ | h
  · refine .inr (.inr (.inl ⟨hc, ?_, h4, fun n a b => List.all_eq_true.1 h5 n ?_⟩))
    · rw [← Nat.eq_of_beq_eq_true h2, ← Nat.eq_of_beq_eq_true h3]; exact h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · exact .inr (.inr (.inr ⟨hc, not_t h⟩))

theorem why_of {L ps c tz} {t : Tr} {A : List Row1} {B : List Row2} (f : Nat → Nat → Bool) (h : cov f t.list A B = true) (hA : A.all (Row1.ok L c) = true) (hB : B.all (Row2.ok L c) = true) (hf : ∀ u w, f u w = true → Why L ps c tz u w) :
    ∀ u w, (u, w) ∈ t.list → Why L ps c tz u w := fun u w hm => by
  rcases cov_ok h (List.all_eq_true.1 hA) (List.all_eq_true.1 hB) u w hm with ⟨cr, h⟩ | ⟨cr, h⟩ | h
  · exact .inl ⟨cr, h⟩
  · exact .inr (.inl ⟨cr, h⟩)
  · exact hf u w h

/-- 줄의 표가 빠짐없다는 것을 400개씩 나누어 확인한 것에서 -/
theorem tab_of {T : List (List Nat)} {T0 N H : List Nat} (h1 : ∀ r, r < 20 → ∀ y, y < 5 → nth 0 (nth [] T r) y = T0.getD (5 * r + y) 0) (hlen : rails.length ≤ 12800)
    (h2 : ∀ k, k < 32 → allOk T0 N H ((rails.drop (400 * k)).take 400) (64 + 400 * k) = true) : TabOk T N H := by
  refine ⟨T0, h1, fun J hJ => ?_⟩
  obtain ⟨j, hj, hj2⟩ := List.getElem_of_mem hJ
  have := allOk_get (j := j % 400) (J := J) (h2 (j / 400) (by omega)) (by
    rw [List.getElem?_take, if_pos (Nat.mod_lt _ (by decide)), List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem hj, hj2])
  exact ⟨64 + 400 * (j / 400) + j % 400, by omega, this⟩

end
end Aheui
#print axioms Aheui.why_of
#print axioms Aheui.tab_of
