import K1
/-!
  # 결정 나무 전체를 원시 코드로
-/
namespace Aheui

/-! ## 줄을 이어 붙인 문자열 -/

def joinRows : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: l' :: ls => l ++ '\n' :: joinRows (l' :: ls)

theorem rows_plain : ∀ (l : List Char), '\n' ∉ l → rows l = [l] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro h
    have h1 : c ≠ '\n' := fun e => h (by simp [e])
    have h2 := ih (fun e => h (List.mem_cons_of_mem _ e))
    simp only [rows, if_neg h1, h2]

theorem rows_app : ∀ (l : List Char) (r : List Char), '\n' ∉ l → rows (l ++ '\n' :: r) = l :: rows r := by
  intro l r
  induction l with
  | nil => intro _; simp [rows]
  | cons c cs ih =>
    intro h
    have h1 : c ≠ '\n' := fun e => h (by simp [e])
    have h2 := ih (fun e => h (List.mem_cons_of_mem _ e))
    simp only [List.cons_append, rows, if_neg h1, h2]

theorem rows_join : ∀ (ls : List (List Char)), ls ≠ [] → (∀ l ∈ ls, '\n' ∉ l) → rows (joinRows ls) = ls := by
  intro ls
  induction ls with
  | nil => intro h; exact absurd rfl h
  | cons l ls ih =>
    intro _ h
    cases ls with
    | nil => exact rows_plain l (h l List.mem_cons_self)
    | cons l' ls =>
      simp only [joinRows]
      rw [rows_app _ _ (h l List.mem_cons_self), ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mem_join {c : Char} : ∀ {ls : List (List Char)}, c ∈ joinRows ls → c = '\n' ∨ ∃ l ∈ ls, c ∈ l := by
  intro ls
  induction ls with
  | nil => intro h; cases h
  | cons l ls ih =>
    cases ls with
    | nil => intro h; exact .inr ⟨l, List.mem_cons_self, h⟩
    | cons l' ls =>
      intro h
      simp only [joinRows] at h
      rcases List.mem_append.1 h with h | h
      · exact .inr ⟨l, List.mem_cons_self, h⟩
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · rcases ih h with h | ⟨x, h1, h2⟩
          · exact .inl h
          · exact .inr ⟨x, List.mem_cons_of_mem _ h1, h2⟩

def gridOf (f : Nat → Nat → Char) (h w : Nat) : List (List Char) :=
  (List.range h).map (fun r => (List.range w).map (f r))

theorem cell_gridOf {f h w r c} (hr : r < h) (hc : c < w) : cellAt (gridOf f h w) r c = some (f r c) := by
  unfold cellAt gridOf
  simp [hr, hc]

theorem mem_gridOf {f : Nat → Nat → Char} {h w l c} (hl : l ∈ gridOf f h w) (hc : c ∈ l) :
    ∃ r k, r < h ∧ k < w ∧ c = f r k := by
  unfold gridOf at hl
  obtain ⟨r, hr, e⟩ := List.mem_map.1 hl
  subst e
  obtain ⟨k, hk, e⟩ := List.mem_map.1 hc
  exact ⟨r, k, List.mem_range.1 hr, List.mem_range.1 hk, e.symm⟩

/-! ## 나무의 코드. 맨 윗줄에서 들어갈 열까지 간다. `x` 는 실행되지 않는 자리의 글자. -/

def progF (T : Tree) (x : Char) (r c : Nat) : Char :=
  match r with
  | 0 => if c = 0 then '아' else if c = (lay T).e + 1 then '우' else if c = (lay T).w + 1 then x else ' '
  | r+1 => if c = 0 then ' ' else if c ≤ (lay T).w then (lay T).f r (c-1) else ' '

def prog (T : Tree) (x : Char) : List Char :=
  joinRows (gridOf (progF T x) ((lay T).h + 1) ((lay T).w + 2))

/-- 나무 T 가 쓰는 명령은 모두 L 에 있다. -/
def Tree.Uses (L : List Op) : Tree → Prop
  | .halt => True
  | .op o t => o ∈ L ∧ t.Uses L
  | .br t1 t0 => t1.Uses L ∧ t0.Uses L

theorem lay_ops {L : List Op} (hb : .br ∈ L) (hh : .halt ∈ L) : ∀ (T : Tree), T.Simple → T.Uses L → ∀ r c,
    opOf ((lay T).f r c) = .nop ∨ opOf ((lay T).f r c) ∈ L := by
  intro T
  have ocha : opOf '차' = .br := by decide +kernel
  induction T with
  | halt => intro _ _ r c; right; simp only [lay, h_op]; exact hh
  | op o t ih =>
    intro hs hu r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · right; rw [(chOf_ok hs.1).1]; exact hu.1
      · left; exact blank_op
    | succ r => exact ih hs.2 hu.2 r c
  | br t1 t0 h1 h0 =>
    intro hs hu r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · right; rw [ocha]; exact hb
      · split
        · left; exact u_op
        · left; exact blank_op
    | succ r =>
      simp only [lay]
      split
      · split
        · exact h0 hs.2 hu.2 r c
        · left; exact blank_op
      · split
        · left; exact blank_op
        · split
          · exact h1 hs.1 hu.1 r _
          · left; exact blank_op

def UsesOnly (src : List Char) (L : List Op) : Prop := ∀ o, Uses src o → o = .nop ∨ o ∈ L

theorem a_op : opOf '아' = .nop := by decide +kernel
theorem nl_op : opOf '\n' = .nop := by decide +kernel

theorem progF_ops {L : List Op} (hb : .br ∈ L) (hh : .halt ∈ L) {T : Tree} (hs : T.Simple) (hu : T.Uses L)
    {x : Char} (hx : opOf x = .nop ∨ opOf x ∈ L) (r c : Nat) :
    opOf (progF T x r c) = .nop ∨ opOf (progF T x r c) ∈ L := by
  cases r with
  | zero =>
    simp only [progF]
    split
    · left; exact a_op
    · split
      · left; exact u_op
      · split
        · exact hx
        · left; exact blank_op
  | succ r =>
    simp only [progF]
    split
    · left; exact blank_op
    · split
      · exact lay_ops hb hh T hs hu r _
      · left; exact blank_op

theorem prog_only {L : List Op} (hb : .br ∈ L) (hh : .halt ∈ L) {T : Tree} (hs : T.Simple) (hu : T.Uses L)
    {x : Char} (hx : opOf x = .nop ∨ opOf x ∈ L) : UsesOnly (prog T x) L := by
  intro o ⟨c, hc, e⟩
  subst e
  rcases mem_join hc with h | ⟨l, h1, h2⟩
  · subst h; exact .inl nl_op
  · obtain ⟨r, k, _, _, e⟩ := mem_gridOf h1 h2
    subst e
    exact progF_ops hb hh hs hu hx r k

/-- 배치에 줄바꿈 문자는 없다. -/
theorem lay_nonl : ∀ (T : Tree) r c, (lay T).f r c ≠ '\n' := by
  intro T
  induction T with
  | halt => intro r c; simp only [lay]; decide
  | op o t ih =>
    intro r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · unfold chOf; split <;> decide
      · decide
    | succ r => exact ih r c
  | br t1 t0 h1 h0 =>
    intro r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · decide
      · split
        · decide
        · decide
    | succ r =>
      simp only [lay]
      split
      · split
        · exact h0 r c
        · decide
      · split
        · decide
        · split
          · exact h1 r _
          · decide

theorem rows_prog (T : Tree) {x : Char} (hx : x ≠ '\n') :
    rows (prog T x) = gridOf (progF T x) ((lay T).h + 1) ((lay T).w + 2) := by
  refine rows_join _ ?_ ?_
  · intro e
    have := congrArg List.length e
    simp [gridOf] at this
  · intro l hl hc
    obtain ⟨r, k, _, _, e⟩ := mem_gridOf hl hc
    cases r with
    | zero =>
      simp only [progF] at e
      split at e
      · exact absurd e (by decide)
      · split at e
        · exact absurd e (by decide)
        · split at e
          · exact hx e.symm
          · exact absurd e (by decide)
    | succ r =>
      simp only [progF] at e
      split at e
      · exact absurd e (by decide)
      · split at e
        · exact lay_nonl T _ _ e.symm
        · exact absurd e (by decide)

/-- 나무가 out 을 출력하고 끝나면, 그 코드도 out 을 출력하고 끝난다. -/
theorem prog_run {w} {T : Tree} (hs : T.Simple) {x : Char} (hx : x ≠ '\n') {m out} (h : T.run w m = some out) :
    ∃ n, eval w (rows (prog T x)) n start m = some out := by
  obtain ⟨he, hh⟩ := lay_e T
  rw [rows_prog T hx]
  generalize hg : gridOf (progF T x) ((lay T).h + 1) ((lay T).w + 2) = g
  have cell : ∀ r c, r < (lay T).h + 1 → c < (lay T).w + 2 → cellAt g r c = some (progF T x r c) := by
    intro r c h1 h2; rw [← hg]; exact cell_gridOf h1 h2
  have hE : Emb g 1 1 (lay T) := by
    intro r c h1 h2
    have := cell (1 + r) (1 + c) (by omega) (by omega)
    rw [this, show 1 + r = r + 1 from by omega]
    simp only [progF]
    rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c from by omega]
  obtain ⟨n, hn⟩ := lay_run T hs m out h g 1 1 hE
  have c0 : cellAt g 0 0 = some '아' := by rw [cell 0 0 (by omega) (by omega)]; rfl
  have cU : cellAt g 0 (1 + (lay T).e) = some '우' := by
    rw [cell 0 _ (by omega) (by omega)]; simp only [progF]
    rw [if_neg (by omega), if_pos (by omega)]
  have cB : ∀ i, i < (lay T).e → cellAt g 0 (1 + i) = some ' ' := by
    intro i hi
    rw [cell 0 _ (by omega) (by omega)]; simp only [progF]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨k, hk⟩ := walk_right (w := w) (m := m) (lay T).e 1 '우' cB cU
  have ta : ∀ d s, turn '아' d s = (.right, 1) := by
    intro d s; unfold turn
    rw [if_pos (by decide +kernel), show ('아'.toNat - 0xAC00) / 28 % 21 = 0 from by decide +kernel]; rfl
  have c1 : ∃ y, cellAt g 0 (0+1) = some y := ⟨_, cell 0 1 (by omega) (by omega)⟩
  obtain ⟨y, c1⟩ := c1
  have hdn := hE 0 (lay T).e hh he
  refine ⟨(k + (n+1)) + 1, ?_⟩
  show eval w g _ ⟨0, 0, .down, 1⟩ m = _
  rw [eval_nop (k + (n+1)) m c0 a_op (ta _ _) (r' := 0) (c' := 1) (adv_right c1), hk (n+1),
      eval_nop n m cU u_op (u_turn _ _) (r' := 1) (c' := 1 + (lay T).e) (adv_down hdn)]
  exact hn

end Aheui
