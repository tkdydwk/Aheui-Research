import Basic
/-! # 두 낱말 정리: 방향이 있는 `ㅊ` 하나로는 첫 출력 전에 갈림길이 없다
  `ㅊ` 이 한 칸뿐이고 그 모음에 방향이 있으면, `ㅊ` 을 지난 뒤의 자리는 0 일 때와 아닐 때의 두 가지뿐이다.
  둘 가운데 하나는 다시 `ㅊ` 을 만나지 않고 출력에 닿아야 한다. 그러므로 첫 출력 전에는 마지막 한 번을 빼고 늘 나머지 하나로 나간다.
  산술, 글자 수, 저장 공간, 넘침에 아무 조건이 없다. -/
namespace Aheui

/-- 중성 번호가 방향이 정해진 모음 ㅏㅑㅓㅕㅗㅛㅜㅠ 이다. -/
def dirV (v : Nat) : Bool := [0, 2, 4, 6, 8, 12, 13, 17].contains v

/-- `ㅊ` 은 한 칸에만 있고, 그 모음에 방향이 있다. -/
def OneDir (g : List (List Char)) : Prop := ∃ r c, ∀ r' c' ch, cellAt g r' c' = some ch → opOf ch = .br →
  r' = r ∧ c' = c ∧ dirV ((ch.toNat - 0xAC00) / 28 % 21) = true

/-- `ㅊ` 에서 나간 자리는 어떻게 들어왔는지와 상관없다. -/
def Exit1 (g : List (List Char)) : Prop := ∀ k k' f, fetch g k = .br → fetch g k' = .br → next g k f = next g k' f

theorem turnV_dir {v} (h : dirV v = true) (d d' s s') : turnV v d s = turnV v d' s' := by
  simp only [dirV, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem OneDir.exit {g} (h : OneDir g) : Exit1 g := by
  obtain ⟨r, c, h⟩ := h
  have key : ∀ k, fetch g k = .br → ∃ ch, cellAt g r c = some ch ∧ k.r = r ∧ k.c = c ∧ isHangul ch = true ∧ dirV ((ch.toNat - 0xAC00) / 28 % 21) = true := by
    intro k hk
    unfold fetch at hk
    cases e : cellAt g k.r k.c with
    | none => rw [e] at hk; cases hk
    | some ch =>
      rw [e] at hk
      obtain ⟨h1, h2, h3⟩ := h _ _ _ e hk
      exact ⟨ch, by rw [← h1, ← h2]; exact e, h1, h2, isHangul_of_op (by rw [show opOf ch = .br from hk]; decide), h3⟩
  intro k k' f hk hk'
  obtain ⟨ch, a1, a2, a3, a4, a5⟩ := key k hk
  obtain ⟨ch', b1, b2, b3, _, _⟩ := key k' hk'
  rw [a1] at b1; cases b1
  simp only [next, a2, a3, b2, b3, a1, turn, a4, if_true, turnV_dir a5 k.d k'.d k.s k'.s]

/-- 앞으로만 가는 걸음을 m 번 -/
def goN (g : List (List Char)) : Nat → Ctl → Ctl
  | 0, k => k
  | m+1, k => next g (goN g m k) true

/-- k 에서 앞으로만 가면 `ㅊ` 을 만나기 전에 `P` 인 자리에 닿는다. -/
def Hits1 (g : List (List Char)) (P : Ctl → Prop) (k : Ctl) : Prop := ∃ m, P (goN g m k) ∧ ∀ j, j < m → fetch g (goN g j k) ≠ .br ∧ ¬ P (goN g j k)

/-- 때 t0 부터 T 까지의 움직임. `ㅊ` 에서만 뒤로 갈 수 있고, `P` 인 자리는 T 에서 처음 만난다. -/
structure Walk1 (g : List (List Char)) (P : Ctl → Prop) (c : Nat → Ctl) (d : Nat → Bool) (t0 T : Nat) : Prop where
  step : ∀ t, t0 ≤ t → t < T → c (t+1) = next g (c t) (d t)
  fwd : ∀ t, t0 ≤ t → t < T → fetch g (c t) ≠ .br → d t = true
  pre : ∀ t, t0 ≤ t → t < T → ¬ P (c t)
  hit : P (c T)

variable {g : List (List Char)} {P : Ctl → Prop} {c : Nat → Ctl} {d : Nat → Bool} {t0 T : Nat}

theorem Walk1.go (W : Walk1 g P c d t0 T) {t} (h0 : t0 ≤ t) : ∀ j, t + j ≤ T → (∀ i, i < j → fetch g (c (t+i)) ≠ .br) → c (t+j) = goN g j (c t) := by
  intro j; induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro h1 h2
    have := W.step (t+j) (by omega) (by omega)
    rw [W.fwd (t+j) (by omega) (by omega) (h2 j (by omega)), ih (by omega) (fun i hi => h2 i (by omega))] at this
    exact this

/-- 다시 `ㅊ` 을 만난다면, 나간 길은 곧장 `P` 에 닿는 길이 아니다. -/
theorem Walk1.not_hits (W : Walk1 g P c d t0 T) {t t'} (h0 : t0 ≤ t) (h1 : t < t') (h2 : t' < T) (h3 : fetch g (c t') = .br) : ¬ Hits1 g P (c (t+1)) := by
  rintro ⟨m, hm, hj⟩
  have key : ∀ j, j ≤ m → t + 1 + j ≤ T → c (t+1+j) = Aheui.goN g j (c (t+1)) := by
    intro j; induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro a b
      have e := ih (by omega) (by omega)
      have := W.step (t+1+j) (by omega) (by omega)
      rw [W.fwd (t+1+j) (by omega) (by omega) (by rw [e]; exact (hj j (by omega)).1), e] at this
      exact this
  by_cases h : t' < t + 1 + m
  · have e := key (t' - t - 1) (by omega) (by omega)
    rw [show t + 1 + (t' - t - 1) = t' by omega] at e
    exact (hj (t' - t - 1) (by omega)).1 (by rw [← e]; exact h3)
  · exact W.pre (t+1+m) (by omega) (by omega) (by rw [key m (Nat.le_refl _) (by omega)]; exact hm)

/-- 마지막 `ㅊ` 에서 나간 길은 곧장 `P` 에 닿는다. -/
theorem Walk1.hits (W : Walk1 g P c d t0 T) {t} (h0 : t0 ≤ t) (h1 : t < T) (h2 : ∀ i, t < i → i < T → fetch g (c i) ≠ .br) : Hits1 g P (c (t+1)) := by
  have key : ∀ j, t + 1 + j ≤ T → c (t+1+j) = Aheui.goN g j (c (t+1)) := fun j hj => W.go (by omega) j hj (fun i hi => h2 _ (by omega) (by omega))
  refine ⟨T - t - 1, ?_, fun j hj => ?_⟩
  · rw [← key _ (by omega), show t + 1 + (T - t - 1) = T by omega]; exact W.hit
  · rw [← key j (by omega)]; exact ⟨h2 _ (by omega) (by omega), W.pre _ (by omega) (by omega)⟩

theorem last_of {Q : Nat → Prop} : ∀ {T t}, t < T → Q t → ∃ u, t ≤ u ∧ u < T ∧ Q u ∧ ∀ i, u < i → i < T → ¬ Q i := by
  intro T; induction T with
  | zero => intro t h; omega
  | succ T ih =>
    intro t h hq
    by_cases hT : Q T
    · exact ⟨T, by omega, by omega, hT, fun i a b => by omega⟩
    · obtain ⟨u, a1, a2, a3, a4⟩ := ih (t := t) (by have : t ≠ T := fun e => hT (e ▸ hq); omega) hq
      exact ⟨u, a1, by omega, a3, fun i b1 b2 => by
        by_cases e : i = T
        · subst e; exact hT
        · exact a4 i b1 (by omega)⟩

/-- **두 낱말 정리.** 코드만으로 정해지는 b 가 있어서, `P` 인 자리를 처음 만날 때까지 `ㅊ` 은 마지막 한 번을 빼고 늘 b 쪽으로 나간다. -/
theorem fork_one (hE : Exit1 g) (P : Ctl → Prop) : ∃ b : Bool, ∀ c d t0 T, Walk1 g P c d t0 T →
    ∀ t t', t0 ≤ t → t < t' → t' < T → fetch g (c t) = .br → fetch g (c t') = .br → d t = b := by
  classical
  by_cases h : ∃ k, fetch g k = .br ∧ Hits1 g P (next g k false)
  · obtain ⟨k, hk, hh⟩ := h
    refine ⟨true, fun c d t0 T W t t' a1 a2 a3 a4 a5 => ?_⟩
    cases e : d t with
    | true => rfl
    | false =>
      refine absurd ?_ (W.not_hits a1 a2 a3 a5)
      rw [W.step t a1 (by omega), e, hE _ _ false a4 hk]; exact hh
  · refine ⟨false, fun c d t0 T W t t' a1 a2 a3 a4 a5 => ?_⟩
    cases e : d t with
    | false => rfl
    | true =>
      obtain ⟨u, b1, b2, b3, b4⟩ := last_of (Q := fun i => fetch g (c i) = .br) a3 a5
      have h1 := W.hits (by omega) b2 b4
      rw [W.step u (by omega) b2] at h1
      cases e2 : d u with
      | false => rw [e2] at h1; exact absurd ⟨_, b3, h1⟩ h
      | true =>
        rw [e2, hE _ _ true b3 a4, ← e, ← W.step t a1 (by omega)] at h1
        exact absurd h1 (W.not_hits a1 a2 a3 a5)

/-- `ㅊ` 에서 늘 b 쪽으로 나가는 걸음. 값과 상관없이 자리만으로 정해진다. -/
def nxb (g : List (List Char)) (b : Bool) (k : Ctl) : Ctl := next g k (if fetch g k = .br then b else true)
def itb (g : List (List Char)) (b : Bool) : Nat → Ctl → Ctl
  | 0, k => k
  | m+1, k => nxb g b (itb g b m k)

/-- 그래서 마지막 `ㅊ` 까지의 움직임은 한 가지 걸음의 되풀이이다. -/
theorem Walk1.iter (W : Walk1 g P c d t0 T) {b : Bool} (h : ∀ t t', t0 ≤ t → t < t' → t' < T → fetch g (c t) = .br → fetch g (c t') = .br → d t = b)
    {u} (hu : u < T) (hb : fetch g (c u) = .br) {t} (h0 : t0 ≤ t) : ∀ m, t + m ≤ u → c (t+m) = itb g b m (c t) := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have e := ih (by omega)
    show c (t+m+1) = nxb g b (itb g b m (c t))
    rw [← e, W.step (t+m) (by omega) (by omega)]
    unfold nxb
    by_cases hf : fetch g (c (t+m)) = .br
    · rw [if_pos hf, h (t+m) u (by omega) (by omega) hu hf hb]
    · rw [if_neg hf, W.fwd (t+m) (by omega) (by omega) hf]

end Aheui
#print axioms Aheui.fork_one
#print axioms Aheui.Walk1.iter
