import Aheui
namespace Aheui
example (d s) : turnV 0 d s = (.right, 1) := by rfl
example (d s) : turnV 0 d s = (.right, 1) := by simp [turnV]
example (d s) : turnV 17 d s = (.down, 2) := by simp [turnV]
def setV (v : Nat) : Option (Dir × Nat) :=
    match v with
    | 0 => some (.right, 1) | 2 => some (.right, 2)
    | 4 => some (.left, 1)  | 6 => some (.left, 2)
    | 8 => some (.up, 1)    | 12 => some (.up, 2)
    | 13 => some (.down, 1) | 17 => some (.down, 2)
    | _ => none

theorem turnV_of_set {v : Nat} {x : Dir × Nat} (h : setV v = some x) (d : Dir) (s : Nat) :
    turnV v d s = x := by
  unfold setV at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · exact absurd h (by simp)
end Aheui
