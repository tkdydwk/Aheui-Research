import Rail
import Table
/-! # 줄의 모양을 모두 늘어놓기
  다섯 칸 가운데 몇 개가 놓인 줄은 순서, 홀짝, 넘을 때의 홀짝으로 12,660가지뿐이다(홀짝을 한꺼번에 뒤집은 것은 같은 것으로 본다).
  탐색은 줄마다 가능한 모양의 집합을 비트로 들고 다닌다. 모양 i 는 64 + i 번째 비트이다.
  표(`tT`, `tN`, `tH`)는 프로그램이 만들지만 믿지 않아도 된다. 빠진 비트가 없다는 것을 커널이 확인한다(`rails_ok`). -/
namespace Aheui

theorem arrs_mem : ∀ (n : Nat) (av m : List Nat), m.Nodup → (∀ x ∈ m, x ∈ av) → av.length ≤ n → m ∈ arrs n av := by
  intro n; induction n with
  | zero =>
    intro av m _ hm h
    cases m with
    | nil => exact List.mem_singleton.2 rfl
    | cons x m => have := List.length_pos_of_mem (hm x (List.mem_cons_self ..)); omega
  | succ n ih =>
    intro av m nd hm hl
    unfold arrs
    cases m with
    | nil => exact List.mem_cons_self ..
    | cons x m =>
      have nd := List.nodup_cons.1 nd
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hm x (List.mem_cons_self ..), List.mem_map.2 ⟨m, ih _ m nd.2 (fun y hy => ?_) (by rw [List.length_erase_of_mem (hm x (List.mem_cons_self ..))]; omega), rfl⟩⟩)
      exact (List.mem_erase_of_ne (fun e : y = x => nd.1 (by rw [← e]; exact hy))).2 (hm y (List.mem_cons_of_mem _ hy))
theorem pars_mem : ∀ (p : List Bool), p ∈ pars p.length := by
  intro p; induction p with
  | nil => exact List.mem_singleton.2 rfl
  | cons b p ih => exact List.mem_flatMap.2 ⟨p, ih, by cases b <;> simp⟩

/-- 홀짝을 모두 뒤집는다 -/
def Rail.neg (J : Rail) : Rail := ⟨J.l.map fun a => (a.1, !a.2), !J.lo, !J.hi⟩
theorem neg_names (J : Rail) : J.neg.l.map Prod.fst = J.l.map Prod.fst := by unfold Rail.neg; simp [Function.comp_def]
theorem neg_nxt (J : Rail) (s f x) (hx : x ∈ J.l.map Prod.fst) : J.neg.nxt s f x = J.nxt s f x := by
  have hp : parOf x J.neg.l = !(parOf x J.l) := by
    show parOf x (J.l.map fun a => (a.1, !a.2)) = _
    revert hx; generalize J.l = l; intro hx
    induction l with
    | nil => cases hx
    | cons a t ih =>
      simp only [List.map_cons, parOf]
      split
      · rfl
      · rename_i h
        rcases List.mem_cons.1 hx with e | e
        · exact absurd e.symm h
        · exact ih e
  have b1 : ∀ a b : Bool, ((!a) == (!b)) = (a == b) := by decide
  have : J.neg.shape s x = J.shape s x := by
    unfold Rail.shape
    rw [hp]
    cases s with
    | false => simp only [Bool.false_eq_true, if_false, neg_names]
    | true =>
      simp only [if_true]
      unfold Rail.neg
      simp only [List.filter_map, List.map_map, b1, Function.comp_def]
  unfold Rail.nxt; rw [this]

theorem zip_split (l : List (Nat × Bool)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with | nil => rfl | cons a l ih => simp [ih]

/-- **빠지는 줄은 없다.** -/
theorem rails_mem {J : Rail} (h : J.Ok) (h0 : J.l ≠ []) : ∃ J' ∈ rails, J'.l.map Prod.fst = J.l.map Prod.fst ∧ ∀ s f x, x ∈ J.l.map Prod.fst → J'.nxt s f x = J.nxt s f x := by
  have key : ∀ J : Rail, J.Ok → (∃ x t, J.l = (x, false) :: t) → J ∈ rails := by
    rintro ⟨l, lo, hi⟩ h ⟨x, t, e⟩
    simp only at e; subst e
    refine List.mem_flatMap.2 ⟨((x, false) :: t).map Prod.fst, arrs_mem 5 _ _ h.nd (fun y hy => ?_) (Nat.le_refl 5), ?_⟩
    · have := h.lt y hy; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · show _ ∈ (pars (t.map Prod.fst).length).flatMap _
      refine List.mem_flatMap.2 ⟨t.map Prod.snd, by have := pars_mem (t.map Prod.snd); simpa using this, ?_⟩
      have := zip_split ((x, false) :: t)
      simp only [List.map_cons] at this ⊢
      rw [this]
      cases lo <;> cases hi <;> simp
  obtain ⟨l, lo, hi⟩ := J
  cases l with
  | nil => exact absurd rfl h0
  | cons a t =>
    obtain ⟨x, b⟩ := a
    cases b with
    | false => exact ⟨_, key _ h ⟨x, t, rfl⟩, rfl, fun _ _ _ _ => rfl⟩
    | true =>
      refine ⟨Rail.neg ⟨(x, true) :: t, lo, hi⟩, key _ ⟨by rw [neg_names]; exact h.nd, by rw [neg_names]; exact h.lt⟩ ⟨x, _, rfl⟩, neg_names _, fun s f y hy => neg_nxt _ s f y hy⟩

/-! ### 표 -/

end Aheui
#print axioms Aheui.rails_mem
