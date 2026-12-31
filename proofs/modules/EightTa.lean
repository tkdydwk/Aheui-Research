import Phase
import Lower64
/-! # 8자 이하에서 `타` 만 쓰면 `ㅃ` 이 두 칸이다
  `no_sub_one` 을 `eight_cases` 와 7자 정리에서 쓰기 좋게 고친 것이다. -/
namespace Aheui
variable {src : List Char}

/-- 명령 o 가 두 칸에 있다. -/
def Twice (src : List Char) (o : Op) : Prop := ∃ p p', p ≠ p' ∧ HasOp (rows src) o p ∧ HasOp (rows src) o p'

/-- 저장하는 `ㅆ` 을 `마` 로 바꾸어도 `ㅃ` 의 칸은 그대로이다. -/
theorem twice_tr {j} (h : Twice (src.map (Trash.tr j)) .dup) : Twice src .dup := by
  have key : ∀ {p}, HasOp (rows (src.map (Trash.tr j))) .dup p → HasOp (rows src) .dup p := by
    rintro p ⟨ch, a, b⟩
    rw [Trash.rows_map fun c => Trash.tr_nl j c, Trash.cell_map] at a
    obtain ⟨c, h1, rfl⟩ := Option.map_eq_some_iff.1 a
    rw [Trash.tr_op] at b; split at b
    · cases b
    · exact ⟨c, h1, b⟩
  obtain ⟨p, p', e, a, b⟩ := h; exact ⟨p, p', e, key a, key b⟩

/-- **한글 8자 이하의 풀이에서 산술이 `타` 뿐이면 `ㅃ` 이 두 칸 이상이다.** 기본 스택으로 옮기는 `ㅆ` 과 망 이 있어도 된다. -/
theorem sub_twice (h : Solves wrap64 src) (h8 : hangulCount src ≤ 8) (hok : ∀ k, Okn [.sub] (fetch (rows src) k)) : Twice src .dup := by
  apply twice_tr (j := 0)
  apply Classical.byContradiction; intro hn
  refine Wall.no_sub_one ⟨src, h, rfl⟩ (by rw [Trash.count_tr]; exact h8) (fun k => ?_) fun k k' hk hk' => Classical.byContradiction fun e => hn ⟨_, _, e, hasop_fetch (by decide) hk, hasop_fetch (by decide) hk'⟩
  rw [Trash.fetch_tr]; split
  · exact .inl (.inr (.inr (.inr (.inl rfl))))
  · rename_i hm; exact (hok k).imp (·.no hm) id

/-- 나머지 여섯 명령을 모두 쓰는 8자에서 `ㅃ` 은 두 칸을 넘지 않는다. -/
theorem dup_two {p p' q} (h8 : hangulCount src ≤ 8) (hu : ∀ o ∈ [Op.sub, .sel 21, .readChr, .halt, .printChr, .br], Uses src o)
    (e : p ≠ p') (a : HasOp (rows src) .dup p) (b : HasOp (rows src) .dup p') (c : HasOp (rows src) .dup q) : q = p ∨ q = p' := by
  apply Classical.byContradiction; intro hn; rw [not_or] at hn
  obtain ⟨P, hP, hin⟩ := positions src
  have ne' : ∀ {o o' r r'}, HasOp (rows src) o r → HasOp (rows src) o' r' → o ≠ o' → r ≠ r' := by
    rintro o o' r r' ⟨ch, a, b⟩ ⟨ch', a', b'⟩ hn rfl
    rw [a] at a'; cases a'; exact hn (b.symm.trans b')
  obtain ⟨x1, h1⟩ := hasop_of_uses (by decide) (hu .sub (by simp))
  obtain ⟨x2, h2⟩ := hasop_of_uses (by decide) (hu (.sel 21) (by simp))
  obtain ⟨x3, h3⟩ := hasop_of_uses (by decide) (hu .readChr (by simp))
  obtain ⟨x4, h4⟩ := hasop_of_uses (by decide) (hu .halt (by simp))
  obtain ⟨x5, h5⟩ := hasop_of_uses (by decide) (hu .printChr (by simp))
  obtain ⟨x6, h6⟩ := hasop_of_uses (by decide) (hu .br (by simp))
  have := (Card.list P).len _ (show [q, p, p', x1, x2, x3, x4, x5, x6].Nodup by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hn.1, hn.2, ?_⟩, ⟨e, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (repeat' constructor) <;> (apply ne' <;> first | assumption | decide)) (by
    have o : ∀ {o a}, HasOp (rows src) o a → o ≠ .nop → a ∈ P := fun h hn => by obtain ⟨ch, a, b⟩ := h; exact hin _ _ ch a (isHangul_of_op (by rw [b]; exact hn))
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (refine o (by assumption) (by decide)))
  simp at this; omega

/-- 명령 o 가운데 모음에 방향이 없는 것이 있다. -/
def Slides (src : List Char) (o : Op) : Prop := ∃ p ch w, HasOp (rows src) o p ∧ cellAt (rows src) p.1 p.2 = some ch ∧ Slide ch w
/-- **그 두 칸 가운데 하나는 모음에 방향이 없다.** -/
theorem sub_slide (h : Solves wrap64 src) (h8 : hangulCount src ≤ 8) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) (hu : ∀ o ∈ [Op.sub, .sel 21, .readChr, .halt, .printChr, .br], Uses src o) :
    Slides src .dup := by
  apply Classical.byContradiction; intro hn
  obtain ⟨p, p', e, a, b⟩ := sub_twice h h8 fun k => .inl (hok k).up
  have firm : ∀ {p}, HasOp (rows src) .dup p → ∃ x, ∀ k, (k.r, k.c) = p → next (rows src) k true = x := by
    rintro p ⟨ch, h1, h2⟩
    rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨w, hS⟩
    · refine ⟨leave (rows src) p.1 p.2 d s, fun k hk => ?_⟩
      subst hk
      rw [next_leave (k := k) h1, hF]; rfl
    · exact absurd ⟨p, ch, w, ⟨ch, h1, h2⟩, h1, hS⟩ hn
  obtain ⟨x, hx⟩ := firm a; obtain ⟨y, hy⟩ := firm b
  refine Wall.no_two (a := x) (b' := y) (Wall.Solves.m h fun k => .inl (hok k)) (by omega) (fun k => .inl (hok k)) fun k _ hk _ => ?_
  rcases dup_two h8 hu e a b (hasop_fetch (by decide) hk) with q | q
  · exact .inl (hx k q)
  · exact .inr (hy k q)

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
  refine not_twice (L := [Op.sub, .readChr, .halt, .printChr, .br, .dup, .sel 21]) (by decide) (fun o ho => ⟨fun e => by subst e; simp at ho, h1 o (by revert ho; simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (e | e | e | e | e | e | e) <;> simp [e])⟩) h7 (o := .dup) (by simp) (sub_twice h (by omega) fun k => .inl ?_)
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
