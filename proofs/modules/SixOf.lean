import Six
import EightTa
/-! # `타` 에 `ㅃ` 이 두 칸인 8자 코드에서 온 배치
  나머지 여섯 명령이 한 칸씩이고 `ㅃ` 이 p, p' 두 칸이면 여덟 글자가 모두 정해진다. 그래서 여섯 칸의 배치(`Six.Tile`)가 있다. -/
namespace Aheui.Six
variable {src : List Char}

def ops : List Op := [.sub, .sel 21, .readChr, .halt, .printChr, .br]
theorem ops_ne : ∀ o ∈ ops, o ≠ .nop ∧ o ≠ .dup := by decide
theorem ops_rest : ∀ o ∈ ops, nmO .sub o = none → o = .halt ∨ o = .printChr := by decide

/-- 한글이 있는 칸은 ㅃ 두 칸과, 나머지 명령마다 한 칸씩뿐이다. -/
theorem cells8 (h8 : hangulCount src ≤ 8) (hu : ∀ o ∈ ops, Uses src o) {p p'} (e : p ≠ p') (a : HasOp (rows src) .dup p) (b : HasOp (rows src) .dup p') :
    ∃ f : Op → Nat × Nat, (∀ o ∈ ops, HasOp (rows src) o (f o)) ∧
      ∀ q ch, cellAt (rows src) q.1 q.2 = some ch → isHangul ch = true → q = p ∨ q = p' ∨ ∃ o ∈ ops, q = f o := by
  classical
  obtain ⟨P, hP, hin⟩ := positions src
  have n0 := ops_ne
  let f : Op → Nat × Nat := fun x => if h : ∃ p, HasOp (rows src) x p then h.choose else (0, 0)
  have hf : ∀ x ∈ ops, HasOp (rows src) x (f x) := by
    intro x hx
    have h := hasop_of_uses (n0 x hx).1 (hu x hx)
    simp only [f, dif_pos h]; exact h.choose_spec
  have same : ∀ {o o' r}, HasOp (rows src) o r → HasOp (rows src) o' r → o = o' := by
    rintro o o' r ⟨ch, a, b⟩ ⟨ch', a', b'⟩
    rw [a] at a'; cases a'; exact b.symm.trans b'
  refine ⟨f, hf, fun q ch h hh => Classical.byContradiction fun hn => ?_⟩
  simp only [not_or, not_exists, not_and] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  have nd : (q :: p :: p' :: ops.map f).Nodup := by
    have dn : ∀ {r}, HasOp (rows src) .dup r → r ∉ ops.map f := fun {r} hr hm => by
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact (n0 x hx).2 (same (hf x hx) (e ▸ hr))
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨dn b, ?_⟩⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨n1, n2, fun hm => by obtain ⟨x, hx, e⟩ := List.mem_map.1 hm; exact n3 x hx e.symm⟩
    · simp only [List.mem_cons, not_or]; exact ⟨e, dn a⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (show ops.Pairwise (· ≠ ·) by decide).imp_of_mem fun {x y} hx hy hxy e => hxy ?_
      exact same (hf x hx) (e ▸ hf y hy)
  have inP : ∀ {o r}, HasOp (rows src) o r → o ≠ .nop → r ∈ P := fun h hn => by
    obtain ⟨ch, a, b⟩ := h; exact hin _ _ ch a (isHangul_of_op (by rw [b]; exact hn))
  have := (Card.list P).len _ nd (by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact hin _ _ ch h hh
    · exact inP a (by decide)
    · exact inP b (by decide)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact inP (hf y hy) (n0 y hy).1)
  simp [ops] at this; omega

/-- **이 꼴의 8자 코드에서 온 여섯 칸의 배치.** -/
theorem tile_of (h8 : hangulCount src ≤ 8) (hu : ∀ o ∈ ops, Uses src o) {p p'} (e : p ≠ p') (a : HasOp (rows src) .dup p) (b : HasOp (rows src) .dup p') :
    Nonempty (Tile p' (rows src)) := by
  classical
  obtain ⟨f, hf, all⟩ := cells8 h8 hu e a b
  have same : ∀ {o o' r}, HasOp (rows src) o r → HasOp (rows src) o' r → o = o' := by
    rintro o o' r ⟨ch, a, b⟩ ⟨ch', a', b'⟩
    rw [a] at a'; cases a'; exact b.symm.trans b'
  have cel : ∀ {r c x}, Aheui.nmAt .sub (rows src) r c = some x → HasOp (rows src) (Aheui.opB .sub x) (r, c) := fun {r c x} h => by
    unfold Aheui.nmAt at h
    cases e : cellAt (rows src) r c with
    | none => rw [e] at h; cases h
    | some ch => rw [e] at h; exact ⟨ch, e, (nm_op h).2⟩
  have hgl : ∀ {o r}, HasOp (rows src) o r → o ≠ .nop → ∀ ch, cellAt (rows src) r.1 r.2 = some ch → isHangul ch = true := by
    rintro o r ⟨c, h1, h2⟩ hn ch h; rw [h1] at h; cases h; exact isHangul_of_op (by rw [h2]; exact hn)
  -- 명령마다 칸이 하나
  have uniq : ∀ {o q}, o ∈ ops → HasOp (rows src) o q → q = f o := fun {o q} ho h => by
    have n0 := ops_ne o ho
    obtain ⟨ch, h1, h2⟩ := id h
    rcases all q ch h1 (hgl h n0.1 ch h1) with rfl | rfl | ⟨o', ho', rfl⟩
    · exact absurd (same h a) n0.2
    · exact absurd (same h b) n0.2
    · rw [same h (hf o' ho')]
  have dups : ∀ {q}, HasOp (rows src) .dup q → q = p ∨ q = p' := fun {q} h => by
    obtain ⟨ch, h1, h2⟩ := id h
    rcases all q ch h1 (hgl h (by decide) ch h1) with h3 | h3 | ⟨o', ho', rfl⟩
    · exact .inl h3
    · exact .inr h3
    · exact absurd (same h (hf o' ho')).symm (ops_ne o' ho').2
  -- 번호마다 칸
  let cl : Nat → Nat × Nat := fun x => if x = 3 then p else if x = 5 then p' else f (opB x)
  have mem : ∀ x < 6, x ≠ 3 → x ≠ 5 → opB x ∈ ops := by decide
  have hcl : ∀ x < 6, HasOp (rows src) (opB x) (cl x) := fun x hx => by
    simp only [cl]; split
    · rename_i h; subst h; exact a
    · split
      · rename_i h; subst h; exact b
      · exact hf _ (mem x hx (by assumption) (by assumption))
  have opE : ∀ x < 5, Aheui.opB .sub x = opB x := by decide
  have name : ∀ {r c x}, nmAt p' (rows src) r c = some x → (r, c) = cl x := fun {r c x} h => by
    rcases nm_split h with ⟨h1, h2⟩ | ⟨h1, rfl, h2⟩
    · have h5 := Aheui.nm_lt h1
      have h3 := cel h1
      rw [opE x h5] at h3
      by_cases e3 : x = 3
      · subst e3
        rcases dups h3 with h4 | h4
        · simpa [cl] using h4
        · exact absurd h4 (h2 rfl)
      · have : cl x = f (opB x) := by simp only [cl]; rw [if_neg e3, if_neg (by omega)]
        rw [this]; exact uniq (mem x (by omega) e3 (by omega)) h3
    · simpa [cl] using h2
  have h3 : ∀ x, ∃ v : Char × Bool × Dir × Nat × (Bool → Bool), x < 6 → cellAt (rows src) (cl x).1 (cl x).2 = some v.1 ∧ opOf v.1 = opB x ∧
      (v.2.1 = true → Firm v.1 v.2.2.1 v.2.2.2.1) ∧ (v.2.1 = false → Slide v.1 v.2.2.2.2) := fun x => by
    by_cases hx : x < 6
    · obtain ⟨ch, e1, e2⟩ := hcl x hx
      rcases vowel ch with ⟨d, s, h⟩ | ⟨b, h⟩
      · exact ⟨(ch, true, d, s, fun _ => false), fun _ => ⟨e1, e2, fun _ => h, (fun h => by cases h)⟩⟩
      · exact ⟨(ch, false, .up, 0, b), fun _ => ⟨e1, e2, (fun h => by cases h), fun _ => h⟩⟩
    · exact ⟨('a', false, .up, 0, fun _ => false), fun h => absurd h hx⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice h3
  have nmo : ∀ x < 6, nmO .sub (opB x) = some (if x = 5 then 3 else x) := by decide
  refine ⟨⟨fun x => (cl x).1, fun x => (cl x).2, fun x => (v x).1, fun x => (v x).2.2.1, fun x => (v x).2.2.2.1, fun x => (v x).2.2.2.2, fun x => (v x).2.1,
    fun r c r' c' x h h' => ?_, fun x hx => (hv x hx).1, fun x hx => ?_, fun x hx => (hv x hx).2.2.1, fun x hx => (hv x hx).2.2.2, fun r c ch h hh hn => ?_⟩⟩
  · simpa using (name h).trans (name h').symm
  · have h1 : Aheui.nmAt .sub (rows src) (cl x).1 (cl x).2 = some (if x = 5 then 3 else x) := by
      unfold Aheui.nmAt; rw [(hv x hx).1]; simp only; rw [(hv x hx).2.1]; exact nmo x hx
    unfold nmAt; rw [h1]
    by_cases e5 : x = 5
    · subst e5; simp [cl]
    · by_cases e3 : x = 3
      · subst e3; simp [cl, e]
      · rw [if_neg e5]; split
        · rename_i h; cases h; exact absurd rfl e3
        · rfl
  · rw [nm_none] at hn
    have hn : nmO .sub (opOf ch) = none := by unfold Aheui.nmAt at hn; rw [h] at hn; exact hn
    have fin : ∀ {o r}, HasOp (rows src) o r → (r.1 = r.1) → ∀ c, cellAt (rows src) r.1 r.2 = some c → opOf c = o := by
      rintro o r ⟨c, h1, h2⟩ _ c' h; rw [h1] at h; cases h; exact h2
    rcases all (r, c) ch h hh with h4 | h4 | ⟨o, ho, h4⟩
    · rw [fin (h4 ▸ a) rfl ch h] at hn; cases hn
    · rw [fin (h4 ▸ b) rfl ch h] at hn; cases hn
    · rw [fin (h4 ▸ hf o ho) rfl ch h] at hn ⊢
      exact ops_rest o ho hn

end Aheui.Six
#print axioms Aheui.Six.tile_of
