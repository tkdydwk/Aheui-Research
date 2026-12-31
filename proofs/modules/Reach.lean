import Late
import Line
/-! # 갈 수 있는 자리와 한 칸 걸음 되돌리기
  여러 증명이 함께 쓰는 기본 사실이다. `Reach` 는 시작점에서 갈 수 있는 자리이고, `Echo.back` 은 한 칸 걸음을 되돌릴 수 있다는 것이다. -/
namespace Aheui
variable {g : List (List Char)}

/-- 명령 o 를 지나며 f 로 나갈 수 있다. 끝난 뒤에는 못 가고, 빈칸, `밯`, `상` 에서는 뒤집히지 않는다. -/
def Pass (o : Op) (f : Bool) : Prop := o ≠ .halt ∧ (f = false → o ≠ .nop ∧ o ≠ .readChr ∧ o ≠ .sel 21)
theorem pass_of {o s l i f out s' l' i'} (e : vexec wrap64 o s l i = .ok f out s' l' i') : Pass o f := by
  refine ⟨fun h => ?_, fun hf => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩ <;> subst h
  · cases e
  · subst hf; cases e
  · subst hf; cases i <;> cases e
  · subst hf; cases e

/-- 시작점에서 갈 수 있는 자리 -/
inductive Reach (g : List (List Char)) : Ctl → Prop where
  | st : Reach g start
  | go {k f} : Reach g k → Pass (fetch g k) f → Reach g (next g k f)

theorem st_21 {A o l i f out s l' i'} (ho : Okay A o) (e : vexec wrap64 o 21 l i = .ok f out s l' i') : s = 21 := by
  rcases ho with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · rw [h] at e; cases e; rfl
  · rw [h] at e; cases e
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases i <;> cases e <;> rfl
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases e; rfl
  · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
    rw [vexec_bin hp] at e; unfold vbin at e
    split at e
    · split at e <;> cases e; rfl
    · cases e; rfl
  · rw [h] at e; cases l <;> cases e <;> rfl

namespace Echo
/-! ### 한 칸 걸음은 되돌릴 수 있다 -/

theorem rev_vert (d : Dir) : d.rev.vert = d.vert := by cases d <;> rfl
theorem rev_fw (d : Dir) : d.rev.fw = !d.fw := by cases d <;> rfl
theorem rev_rev (d : Dir) : d.rev.rev = d := by cases d <;> rfl
theorem rev_or {d e : Dir} (h : d.vert = e.vert) : d = e ∨ d = e.rev := by cases d <;> cases e <;> simp [Dir.vert, Dir.rev] at h ⊢

theorem land_hg {x y} (h : Land g x y) : Hg g y.r y.c := by
  induction h with
  | here h => exact Classical.not_not.1 h
  | more _ _ ih => exact ih

theorem back {r c d y y'} (hX : Hg g r c) (h : Land g (leave g r c d 1) y) (h' : Land g (leave g y.r y.c d.rev 1) y') : y' = ⟨r, c, d.rev, 1⟩ := by
  obtain ⟨a1, a2, a3, a4⟩ := land_hit h
  obtain ⟨b1, b2, b3, b4⟩ := land_hit h'
  have hy := land_hg h; have hy' := land_hg h'
  obtain ⟨yr, yc, yd, ys⟩ := y; obtain ⟨zr, zc, zd, zs⟩ := y'
  simp only at a1 a2 b1 b2; subst a1; subst a2; subst b1; subst b2
  simp only [Ctl.oth, Ctl.pos, rev_vert, rev_fw] at a3 a4 b3 b4 hy hy' ⊢
  have main : ∀ {L : Ln} {C : Nat → Prop} {p q q'}, L.In C → C p → C q' → Hit L C 1 yd.fw p q → Hit L C 1 (!yd.fw) q q' → q' = p := by
    intro L C p q q' hL hp hq' h1 h2
    have hq := h1.cell
    cases hf : yd.fw <;> rw [hf] at h1 h2
    · have A := hit_lst hL (.inl rfl) h1; have B := hit_fst hL (.inl rfl) h2
      simp only [Fst, Lst, Nat.mod_one, ne_eq, not_true_eq_false, true_and, forall_const, imp_false, Nat.not_lt] at A B
      rcases A with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases B with ⟨a', b'⟩ | ⟨a', b'⟩
      · have := b' p hp a; have := b q' hq'; omega
      · have := a' p hp; omega
      · have := b q' hq'; omega
      · have := a q' hq'; have := b' p hp; omega
    · have A := hit_fst hL (.inl rfl) h1; have B := hit_lst hL (.inl rfl) h2
      simp only [Fst, Lst, Nat.mod_one, ne_eq, not_true_eq_false, true_and, forall_const, imp_false, Nat.not_lt] at A B
      rcases A with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases B with ⟨a', b'⟩ | ⟨a', b'⟩
      · have := b' p hp a; have := b q' hq'; omega
      · have := a' p hp; omega
      · have := b q' hq'; omega
      · have := a q' hq'; have := b' p hp; omega
  cases hv : yd.vert <;> simp only [hv, Bool.false_eq_true, if_false, if_true] at a3 a4 b3 b4 ⊢
  · subst a3; subst b3
    rw [main (line_in g false _) (show Hg g _ _ from hX) (show Hg g _ _ from hy') a4 b4]
  · subst a3; subst b3
    rw [main (line_in g true _) (show Hg g _ _ from hX) (show Hg g _ _ from hy') a4 b4]

theorem hg_of {k o} (h : fetch g k = o) (ho : o ≠ .nop) : ∃ ch, cellAt g k.r k.c = some ch ∧ isHangul ch = true := by
  apply Classical.byContradiction; intro hno
  exact ho (h.symm.trans (blank_fetch hno))

end Echo
end Aheui
