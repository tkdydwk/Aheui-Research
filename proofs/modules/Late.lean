import Lower64
/-! # 스택으로 읽다가 `상` 을 지나 큐로
  `상` 을 만나기 전에는 기본 스택만 쓰므로 정리 S 의 세기가 통한다. 여기서는 실행을 `상` 에서 둘로 가르는 도구와, 글자가 놓인 칸을 다루는 도구를 모은다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

/-- 입력 I0 을 넣고 돌려, 입력이 남아 있는 동안의 걸음만으로 다다르는 상태 -/
inductive Rch (g : List (List Char)) (I0 : List Char) : Ctl → Nat → List Int → List Char → Prop where
  | st : Rch g I0 start 0 [] I0
  | go {k s l i f out s' l' i'} : Rch g I0 k s l i → i ≠ [] → vexec wrap64 (fetch g k) s l i = .ok f out s' l' i' → Rch g I0 (next g k f) s' l' i'
theorem next_s12 {k f} (h1 : 1 ≤ k.s) (h2 : k.s ≤ 2) : 1 ≤ (next g k f).s ∧ (next g k f).s ≤ 2 := by
  have key : ∀ v d s, 1 ≤ s → s ≤ 2 → 1 ≤ (turnV v d s).2 ∧ (turnV v d s).2 ≤ 2 := by
    intro v d s a b; unfold turnV; split <;> simp <;> omega
  simp only [next]
  cases cellAt g k.r k.c with
  | none => exact ⟨h1, h2⟩
  | some c => simp only [turn]; split
              · exact key _ _ _ h1 h2
              · exact ⟨h1, h2⟩
/-- 읽지 않는 명령은 남은 입력과 상관없다. -/
theorem ex_inp {A o s l i f out s' l' i'} (ho : Okay A o) (hr : o ≠ .readChr) (h : vexec wrap64 o s l i = .ok f out s' l' i') :
    i' = i ∧ ∀ j, vexec wrap64 o s l j = .ok f out s' l' j := by
  rcases ho with e | e | e | e | e | e | e | e | ⟨_, eA⟩
  · subst e; cases h; exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases h
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · exact absurd e hr
  · subst e; cases l <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩
  · subst e; cases h; exact ⟨rfl, fun _ => rfl⟩
  · exact (vexec_arith eA h).2
theorem run_step {n k s l i T f out s' l' i'} (h : veval wrap64 g n k s l i = some T) (e : vexec wrap64 (fetch g k) s l i = .ok f out s' l' i') :
    ∃ m T', veval wrap64 g m (next g k f) s' l' i' = some T' ∧ T = out ++ T' := by
  cases n with
  | zero => simp [veval] at h
  | succ n =>
    simp only [veval, e] at h
    cases e3 : veval wrap64 g n (next g k f) s' l' i' with
    | none => rw [e3] at h; cases h
    | some T3 => rw [e3] at h; simp at h; exact ⟨n, T3, e3, h.symm⟩
theorem ok_step {g n k s l i f out s' l' i' T} (h : veval wrap64 g n (next g k f) s' l' i' = some T) (e : vexec wrap64 (fetch g k) s l i = .ok f out s' l' i') :
    veval wrap64 g (n+1) k s l i = some (out ++ T) := by simp only [veval, e, h]; rfl
theorem suf_ex {A o s l i f out s' l' i'} (ho : Okay A o) (e : vexec wrap64 o s l i = .ok f out s' l' i') : i' <:+ i := by
  by_cases h : o = .readChr
  · subst h; cases i with
    | nil => cases e; exact List.suffix_refl _
    | cons c i => cases e; exact List.suffix_cons _ _
  · rw [(ex_inp ho h e).1]; exact List.suffix_refl _

theorem vstep' {n k s l i T f s' l' i'} (h : veval wrap64 g n k s l i = some T) (e : vexec wrap64 (fetch g k) s l i = .ok f [] s' l' i') :
    ∃ m, m + 1 ≤ n ∧ veval wrap64 g m (next g k f) s' l' i' = some T := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [veval, e] at h
    cases e1 : veval wrap64 g n (next g k f) s' l' i' with
    | none => rw [e1] at h; cases h
    | some T' => rw [e1] at h; exact ⟨n, Nat.le_refl _, by rw [e1]; exact h⟩

/-! ### `상` 에서 가르기 -/

/-- `상` 뒤의 출력: 위치와 남은 입력만으로 정해진다. -/
def Tail (g : List (List Char)) (fin T : List Char) : Prop :=
  T = [] ∨ ∃ k i m, i <:+ fin ∧ AK g k ∧ veval wrap64 g m k 21 [] i = some T
/-- g' 은 g 의 `상` 을 `ㅎ` 으로 바꾼 코드이다. -/
structure Cut (g g' : List (List Char)) : Prop where
  sel : ∀ k, fetch g k = .sel 21 → fetch g' k = .halt
  same : ∀ k, fetch g k ≠ .sel 21 → fetch g' k = fetch g k ∧ ∀ f, next g' k f = next g k f
theorem sel_step {k l i} (e : fetch g k = .sel 21) : vexec wrap64 (fetch g k) 0 l i = .ok true [] 21 [] i := by rw [e]; rfl
theorem stay {A o l i f out s' l' i'} (ho : Okay A o) (hn : o ≠ .sel 21) (e : vexec wrap64 o 0 l i = .ok f out s' l' i') : s' = 0 := by
  rcases ho with h | h | h | h | h | h | h | h | ⟨_, h⟩
  · subst h; cases e; rfl
  · subst h; cases e
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases i <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · exact absurd h hn
  · exact (vexec_arith h e).1
theorem splitB {g' A} (hc : Cut g g') (hok : ∀ k, Okay A (fetch g k)) : ∀ n k l i T, k.s ≤ 2 → veval wrap64 g n k 0 l i = some T →
    ∃ o T' m, veval wrap64 g' m k 0 l i = some o ∧ T = o ++ T' ∧ Tail g i T' := by
  intro n; induction n with
  | zero => intro k l i T _ h; simp [veval] at h
  | succ n ih =>
    intro k l i T hk h
    by_cases hs : fetch g k = .sel 21
    · obtain ⟨m, T1, h1, h2⟩ := run_step h (sel_step hs)
      refine ⟨[], T, 1, by simp [veval, hc.sel k hs, vexec], rfl, .inr ⟨_, i, m, List.suffix_refl _, ⟨k, true, ⟨by rw [hs]; decide, hk⟩, rfl⟩, by rw [h1, h2]; rfl⟩⟩
    · obtain ⟨c1, c2⟩ := hc.same k hs
      cases e : vexec wrap64 (fetch g k) 0 l i with
      | halt => simp only [veval, e] at h; cases h; exact ⟨[], [], 1, by simp [veval, c1, e], rfl, .inl rfl⟩
      | stuck => simp [veval, e] at h
      | ok f out s' l' i' =>
        have := stay (hok k) hs e; subst this
        obtain ⟨m, T1, h1, h2⟩ := run_step h e
        have h3 : ∃ o T' m, veval wrap64 g' m (next g k f) 0 l' i' = some o ∧ T1 = o ++ T' ∧ Tail g i' T' := by
          simp only [veval, e] at h
          cases e1 : veval wrap64 g n (next g k f) 0 l' i' with
          | none => rw [e1] at h; cases h
          | some T2 => have := veval_det _ _ _ _ _ _ _ _ e1 h1; subst this; exact ih _ _ _ _ (next_s hk) e1
        obtain ⟨o, T', m', a1, a2, a3⟩ := h3
        refine ⟨out ++ o, T', m'+1, ok_step (by rw [c2]; exact a1) (by rw [c1]; exact e), by rw [h2, a2, List.append_assoc], ?_⟩
        rcases a3 with a3 | ⟨k', i2, m2, b1, b2, b3⟩
        · exact .inl a3
        · exact .inr ⟨k', i2, m2, b1.trans (suf_ex (hok k) e), b2, b3⟩
/-- 입력 x 를 읽는 동안 `상` 을 만나거나, 그렇지 않으면 `상` 에서 멈추는 코드로 볼 수 있다. -/
theorem splitS {g' A} (hc : Cut g g') (hok : ∀ k, Okay A (fetch g k)) (fin : List Char) {I0 : List Char} : ∀ n k l x T, Rch g I0 k 0 l (x ++ fin) → 1 ≤ k.s → k.s ≤ 2 →
    veval wrap64 g n k 0 l (x ++ fin) = some T →
    (∃ o k' x', x' ≠ [] ∧ x' <:+ x ∧ (∀ z n T, veval wrap64 g n k 0 l (x ++ z) = some T → ∃ m T', veval wrap64 g m k' 21 [] (x' ++ z) = some T' ∧ T = o ++ T') ∧
      1 ≤ k'.s ∧ k'.s ≤ 2 ∧ Rch g I0 k' 21 [] (x' ++ fin)) ∨
    (∃ o T' m, veval wrap64 g' m k 0 l (x ++ fin) = some o ∧ T = o ++ T' ∧ Tail g fin T') := by
  intro n; induction n with
  | zero => intro k l x T _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro k l x T hR k1 k2 h
    by_cases hx : x = []
    · subst hx; right; exact splitB hc hok _ _ _ _ _ k2 h
    by_cases hs : fetch g k = .sel 21
    · left
      have hn := next_s12 (g := g) (f := true) k1 k2
      exact ⟨[], next g k true, x, hx, List.suffix_refl _, fun z n T h => run_step h (sel_step hs), hn.1, hn.2, hR.go (by simp [hx]) (sel_step hs)⟩
    · obtain ⟨c1, c2⟩ := hc.same k hs
      cases e : vexec wrap64 (fetch g k) 0 l (x ++ fin) with
      | halt => simp only [veval, e] at h; cases h; exact .inr ⟨[], [], 1, by simp [veval, c1, e], rfl, .inl rfl⟩
      | stuck => simp [veval, e] at h
      | ok f out s' l' i' =>
        have := stay (hok k) hs e; subst this
        have hn := next_s12 (g := g) (f := f) k1 k2
        have h3 : ∃ x', x' <:+ x ∧ i' = x' ++ fin ∧ ∀ z, vexec wrap64 (fetch g k) 0 l (x ++ z) = .ok f out 0 l' (x' ++ z) := by
          by_cases hr : fetch g k = .readChr
          · cases x with
            | nil => exact absurd rfl hx
            | cons c x' =>
              refine ⟨x', List.suffix_cons _ _, ?_, ?_⟩
              · rw [hr] at e; cases e; rfl
              · intro z; rw [hr] at e ⊢; cases e; rfl
          · obtain ⟨a, b⟩ := ex_inp (hok k) hr e
            exact ⟨x, List.suffix_refl _, a, fun z => b _⟩
        obtain ⟨x', hx', ei, e'⟩ := h3
        subst ei
        have h4 : ∃ T1, veval wrap64 g n (next g k f) 0 l' (x' ++ fin) = some T1 ∧ T = out ++ T1 := by
          simp only [veval, e] at h
          cases e1 : veval wrap64 g n (next g k f) 0 l' (x' ++ fin) with
          | none => rw [e1] at h; cases h
          | some T1 => rw [e1] at h; simp at h; exact ⟨T1, rfl, h.symm⟩
        obtain ⟨T1, a1, a2⟩ := h4
        rcases ih _ _ _ _ (hR.go (by simp [hx]) e) hn.1 hn.2 a1 with ⟨o, k', x2, d1, d2, d3, d5⟩ | ⟨o, T', m, d1, d2, d3⟩
        · left
          refine ⟨out ++ o, k', x2, d1, d2.trans hx', fun z n T h => ?_, d5⟩
          obtain ⟨m, T1, b1, b2⟩ := run_step h (e' z)
          obtain ⟨m2, T2, b3, b4⟩ := d3 z m T1 b1
          exact ⟨m2, T2, b3, by rw [b2, b4, List.append_assoc]⟩
        · right
          exact ⟨out ++ o, T', m+1, ok_step (by rw [c2]; exact d1) (by rw [c1]; exact e), by rw [a2, d2, List.append_assoc], d3⟩

def ob (b : Bool) : List Char := if b then [] else ['-']
theorem len_inp (x : Nat) : (inputText (ba x ++ [1000])).length = 4059 := by
  have h : ba x = bl 225 0 x ++ bl 225 225 (x / 6^225) := bl_app 225 225 0 x
  rw [inp1, h, text_app]
  have h1 : (text (bl 225 0 x)).length = 2250 := len_tA x
  have h2 : (text (bl 225 225 (x / 6^225))).length = 1800 := by
    rw [domB.text_len _ (fun v hv => mB (by omega) (by omega) hv), bl_len]
  simp only [List.length_append, h1, h2]; decide

/-! ### 글자가 놓인 칸 -/

theorem cell_of : ∀ (src : List Char) (c : Char), c ∈ src → c ≠ '\n' → ∃ r j, cellAt (rows src) r j = some c := by
  intro src; induction src with
  | nil => intro c h; cases h
  | cons a cs ih =>
    intro c h hn
    by_cases ha : a = '\n'
    · rcases List.mem_cons.1 h with e | e
      · exact absurd (e.trans ha) hn
      · obtain ⟨r, j, h1⟩ := ih c e hn
        exact ⟨r+1, j, by unfold rows; rw [if_pos ha]; simpa [cellAt] using h1⟩
    · cases e : rows cs with
      | nil =>
        have : c = a := by
          rcases List.mem_cons.1 h with h | h
          · exact h
          · obtain ⟨r, j, h1⟩ := ih c h hn; rw [e] at h1; simp [cellAt] at h1
        exact ⟨0, 0, by unfold rows; rw [if_neg ha, e, this]; simp [cellAt]⟩
      | cons l ls =>
        rcases List.mem_cons.1 h with h | h
        · exact ⟨0, 0, by unfold rows; rw [if_neg ha, e, h]; simp [cellAt]⟩
        · obtain ⟨r, j, h1⟩ := ih c h hn
          rw [e] at h1
          cases r with
          | zero => exact ⟨0, j+1, by unfold rows; rw [if_neg ha, e]; simpa [cellAt] using h1⟩
          | succ r => exact ⟨r+1, j, by unfold rows; rw [if_neg ha, e]; simpa [cellAt] using h1⟩
def HasOp (g : List (List Char)) (o : Op) (p : Nat × Nat) : Prop := ∃ ch, cellAt g p.1 p.2 = some ch ∧ opOf ch = o
theorem hasop_of_uses {o : Op} (h0 : o ≠ .nop) (h : Uses src o) : ∃ p, HasOp (rows src) o p := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨r, j, h3⟩ := cell_of src c h1 (by intro e; subst e; exact h0 (h2 ▸ by decide))
  exact ⟨(r, j), c, h3, h2⟩
theorem hasop_fetch {g : List (List Char)} {k o} (h0 : o ≠ .nop) (h : fetch g k = o) : HasOp g o (k.r, k.c) := by
  unfold fetch at h
  cases e : cellAt g k.r k.c with
  | none => rw [e] at h; exact absurd h.symm h0
  | some ch => rw [e] at h; exact ⟨ch, e, h⟩
/-- 서로 다른 명령 L 가 글자 수만큼 있으면 명령마다 칸이 하나뿐이다. -/
theorem cell_uniq {L : List Op} (hL : L.Nodup) (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) (hc : hangulCount src ≤ L.length)
    {o p p'} (ho : o ∈ L) (h1 : HasOp (rows src) o p) (h2 : HasOp (rows src) o p') : p = p' := by
  classical
  apply Classical.byContradiction
  intro hne
  obtain ⟨P, hP, hin⟩ := positions src
  let f : Op → Nat × Nat := fun x => if h : ∃ p, HasOp (rows src) x p then h.choose else (0, 0)
  have hf : ∀ x ∈ L, HasOp (rows src) x (f x) := by
    intro x hx
    have h := hasop_of_uses (hu x hx).1 (hu x hx).2
    simp only [f, dif_pos h]; exact h.choose_spec
  have un : ∀ {x y q}, HasOp (rows src) x q → HasOp (rows src) y q → x = y := by
    rintro x y q ⟨c, a, b⟩ ⟨c', a', b'⟩; rw [a] at a'; cases a'; rw [← b, ← b']
  have hex : ∃ q, HasOp (rows src) o q ∧ q ≠ f o := by
    by_cases h : p = f o
    · exact ⟨p', h2, fun e => hne (h.trans e.symm)⟩
    · exact ⟨p, h1, h⟩
  obtain ⟨q, hq, hqn⟩ := hex
  have inP : ∀ {x r}, x ≠ .nop → HasOp (rows src) x r → r ∈ P := by
    rintro x ⟨r, c⟩ hx ⟨ch, a, b⟩
    refine hin r c ch a ?_
    apply Classical.byContradiction
    intro hh; apply hx; rw [← b]; simp only [Bool.not_eq_true] at hh; simp [opOf, hh]
  have nd : (q :: L.map f).Nodup := by
    refine List.nodup_cons.2 ⟨?_, ?_⟩
    · intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      have := un (hf x hx) (e ▸ hq)
      subst this; exact hqn e.symm
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.1 hL).imp_of_mem ?_
      intro a b ha hb hab e
      exact hab (un (hf a ha) (e ▸ hf b hb))
  have := (Card.list P).len _ nd (by
    intro x hx
    rcases List.mem_cons.1 hx with e | e
    · subst e; exact inP (hu o ho).1 hq
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
      subst e; exact inP (hu y hy).1 (hf y hy))
  simp at this; omega

/-- 서로 다른 명령 L 가 글자 수만큼 있으면 ㅇ 같은 쓸모없는 글자는 없다 -/
theorem no_spare {L : List Op} (hL : L.Nodup) (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) (hc : hangulCount src ≤ L.length)
    {r c ch} (h : cellAt (rows src) r c = some ch) (hh : isHangul ch = true) : opOf ch ≠ .nop := by
  classical
  intro e
  obtain ⟨P, hP, hin⟩ := positions src
  let f : Op → Nat × Nat := fun x => if h : ∃ p, HasOp (rows src) x p then h.choose else (0, 0)
  have hf : ∀ x ∈ L, HasOp (rows src) x (f x) := by
    intro x hx
    have h := hasop_of_uses (hu x hx).1 (hu x hx).2
    simp only [f, dif_pos h]; exact h.choose_spec
  have un : ∀ {x y q}, HasOp (rows src) x q → HasOp (rows src) y q → x = y := by
    rintro x y q ⟨c, a, b⟩ ⟨c', a', b'⟩; rw [a] at a'; cases a'; rw [← b, ← b']
  have nd : ((r, c) :: L.map f).Nodup := by
    refine List.nodup_cons.2 ⟨fun hm => ?_, ?_⟩
    · obtain ⟨x, hx, e2⟩ := List.mem_map.1 hm
      exact (hu x hx).1 (un (hf x hx) (e2 ▸ ⟨ch, h, e⟩))
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.1 hL).imp_of_mem ?_
      intro a b ha hb hab e
      exact hab (un (hf a ha) (e ▸ hf b hb))
  have := (Card.list P).len _ nd (by
    intro x hx
    rcases List.mem_cons.1 hx with e | e
    · subst e; exact hin r c ch h hh
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
      subst e
      obtain ⟨ch', a, b⟩ := hf y hy
      refine hin _ _ ch' a ?_
      apply Classical.byContradiction
      intro hh'; apply (hu y hy).1; rw [← b]; simp only [Bool.not_eq_true] at hh'; simp [opOf, hh'])
  simp at this; omega

end Aheui
