import C7
/-!
  # 같은 흐름도를 구현하는 코드의 길이 하한 (3) — 원시 코드에서 유한 탐색으로
-/
namespace Aheui
open Nd

/-! ## 걸음은 언제나 1 또는 2 -/

def Ok2 (s : Nat) : Prop := s = 1 ∨ s = 2

theorem turnV_ok2 (v : Nat) (d : Dir) {s : Nat} (h : Ok2 s) : Ok2 (turnV v d s).2 := by
  unfold turnV; split <;> first | exact .inl rfl | exact .inr rfl | exact h

theorem turn_ok2 (ch : Char) (d : Dir) {s : Nat} (h : Ok2 s) : Ok2 (turn ch d s).2 := by
  unfold turn; split
  · exact turnV_ok2 _ d h
  · exact h

/-- 제어 상태 k 에서 성공했을 때의 방향과 걸음 -/
def outDir (g : List (List Char)) (k : Ctl) : Dir × Nat :=
  match cellAt g k.r k.c with
  | none => (k.d, k.s)
  | some ch => turn ch k.d k.s

theorem outDir_ok2 (g k) (h : Ok2 k.s) : Ok2 (outDir g k).2 := by
  unfold outDir; split
  · exact h
  · exact turn_ok2 _ _ h

theorem next_eq (g : List (List Char)) (k : Ctl) (f : Bool) :
    next g k f = ⟨(advance g k.r k.c (if f then (outDir g k).1 else (outDir g k).1.rev) (outDir g k).2).1,
      (advance g k.r k.c (if f then (outDir g k).1 else (outDir g k).1.rev) (outDir g k).2).2,
      if f then (outDir g k).1 else (outDir g k).1.rev, (outDir g k).2⟩ := by
  unfold next outDir
  cases cellAt g k.r k.c <;> rfl

theorem lands_ok2 {g k k'} (h : Lands g k k') : Ok2 k.s → Ok2 k'.s := by
  induction h with
  | here _ => exact id
  | pass _ _ ih => intro h; exact ih (by rw [next_eq]; exact outDir_ok2 _ _ h)

/-! ## 줄 길이로 본 이동과의 일치 -/

theorem findIdx_len (g : List (List Char)) (c : Nat) :
    (g.map List.length).findIdx (fun l => decide (c < l)) = g.findIdx (fun l => decide (c < l.length)) := by
  induction g with
  | nil => rfl
  | cons l g ih => simp only [List.map_cons, List.findIdx_cons, ih]

theorem getD_len (g : List (List Char)) (r : Nat) : (g.map List.length).getD r 0 = (g.getD r []).length := by
  induction g generalizing r with
  | nil => simp
  | cons l g ih => cases r with
    | zero => rfl
    | succ r => simpa using ih r

theorem adv_len (g : List (List Char)) (r c : Nat) (d : Dir) (s : Nat) :
    advance g r c d s = advL (g.map List.length) r c d s := by
  cases d with
  | right => simp only [advance, advL, List.foldl_map]
  | left => simp only [advance, advL, getD_len]
  | down => simp only [advance, advL, List.length_map, findIdx_len]
  | up => simp only [advance, advL, List.length_map, ← List.map_reverse, findIdx_len]

theorem cell_none {g : List (List Char)} {r c : Nat} (h : cellAt g r c = none) : ¬ c < (g.map List.length).getD r 0 := by
  rw [getD_len]
  unfold cellAt at h
  cases hg : g[r]? with
  | none => simp [List.getD, hg]
  | some l => rw [hg] at h; have h' : l[c]? = none := h; simpa [List.getD, hg] using h'

theorem cell_some {g : List (List Char)} {r c : Nat} {ch} (h : cellAt g r c = some ch) : c < (g.map List.length).getD r 0 := by
  rw [getD_len]
  unfold cellAt at h
  cases hg : g[r]? with
  | none => rw [hg] at h; cases h
  | some l =>
    rw [hg] at h
    have h' : l[c]? = some ch := h
    simpa [List.getD, hg] using (List.getElem?_eq_some_iff.1 h').1

/-- 빈 자리만 지나면 이동표대로, ㅇ 을 지나면 그 자리는 `E` 이다. -/
theorem lands_landL {g : List (List Char)} {E : Option (Nat × Nat)}
    (hE : ∀ r c ch, cellAt g r c = some ch → opOf ch = .nop → E = some (r, c)) {k k'} (h : Lands g k k') :
    ∀ F q, landL (g.map List.length) k.d k.s F (k.r, k.c) = some q → E = some q ∨ q = (k'.r, k'.c) := by
  induction h with
  | @here k hf =>
    intro F q hq
    cases F with
    | zero => cases hq
    | succ F =>
      unfold landL at hq
      split at hq
      · injection hq with hq; exact .inr hq.symm
      · rename_i hc
        exfalso; apply hf
        unfold fetch
        cases hx : cellAt g k.r k.c with
        | none => rfl
        | some ch => exact absurd (cell_some hx) hc
  | @pass k k' hf _ ih =>
    intro F q hq
    cases F with
    | zero => cases hq
    | succ F =>
      unfold landL at hq
      split at hq
      · rename_i hc
        injection hq with hq
        cases hx : cellAt g k.r k.c with
        | none => exact absurd hc (cell_none hx)
        | some ch =>
          left; rw [← hq]
          exact hE _ _ ch hx (by simpa only [fetch, hx] using hf)
      · rename_i hc
        have hx : cellAt g k.r k.c = none := by
          cases hx : cellAt g k.r k.c with
          | none => rfl
          | some ch => exact absurd (cell_some hx) hc
        have e : outDir g k = (k.d, k.s) := by simp only [outDir, hx]
        rw [next_eq, e] at ih
        refine ih F q ?_
        simp only [if_true, adv_len]
        exact hq

theorem mem_dirs (d : Dir) {s : Nat} (h : Ok2 s) : codeOf d s < 8 ∧ dirOf (codeOf d s) = (d, s) := by
  rcases h with e | e <;> subst e <;> cases d <;> decide

theorem flip_code (d : Dir) {s : Nat} (h : Ok2 s) : flip4 (codeOf d s) = codeOf d.rev s := by
  rcases h with e | e <;> subst e <;> cases d <;> decide

/-- 첫 글자가 ㅇ 이면, 거기서 어떤 방향으로 나가 첫 명령에 닿는다. -/
theorem start_exit {g : List (List Char)} {e : Nat × Nat}
    (hE : ∀ r c ch, cellAt g r c = some ch → opOf ch = .nop → (r, c) = e) {k k'} (h : Lands g k k') : Ok2 k.s →
    (∀ F q, landL (g.map List.length) k.d k.s F (k.r, k.c) = some q → q = (k'.r, k'.c)) ∨
    ∃ d s, Ok2 s ∧ ∀ F q, landL (g.map List.length) d s F (advL (g.map List.length) e.1 e.2 d s) = some q →
      q = (k'.r, k'.c) := by
  induction h with
  | @here k hf =>
    intro _
    left
    intro F q hq
    cases F with
    | zero => cases hq
    | succ F =>
      unfold landL at hq
      split at hq
      · injection hq with hq; exact hq.symm
      · rename_i hc
        exfalso; apply hf
        unfold fetch
        cases hx : cellAt g k.r k.c with
        | none => rfl
        | some ch => exact absurd (cell_some hx) hc
  | @pass k k' hf _ ih =>
    intro hs
    have hs' := outDir_ok2 g k hs
    rw [next_eq] at ih
    rcases ih hs' with ih | ih
    · simp only [if_true, adv_len] at ih
      cases hx : cellAt g k.r k.c with
      | none =>
        left
        intro F q hq
        cases F with
        | zero => cases hq
        | succ F =>
          unfold landL at hq
          rw [if_neg (cell_none hx)] at hq
          have e : outDir g k = (k.d, k.s) := by simp only [outDir, hx]
          rw [e] at ih
          exact ih F q hq
      | some ch =>
        right
        have he : (k.r, k.c) = e := hE _ _ ch hx (by simpa only [fetch, hx] using hf)
        refine ⟨(outDir g k).1, (outDir g k).2, hs', ?_⟩
        rw [← he]
        exact ih
    · exact .inr ih

/-! ## 모든 노드가 어딘가에 놓인다 -/

theorem hosted {src R} (h : Implements src R) {k0} (h1 : R k0 n0) (h2 : Ok2 k0.s) : ∀ p, ∃ k, R k p ∧ Ok2 k.s := by
  have step : ∀ p f, live p f = true → (∃ k, R k p ∧ Ok2 k.s) → ∃ k, R k (nxt p f) ∧ Ok2 k.s := by
    intro p f hl ⟨k, a, b⟩
    obtain ⟨k', c, d⟩ := (h.2 k p a).2 f hl
    exact ⟨k', d, lands_ok2 c (by rw [next_eq]; exact outDir_ok2 _ _ b)⟩
  have a0 : ∃ k, R k n0 ∧ Ok2 k.s := ⟨k0, h1, h2⟩
  have a1 := step n0 true rfl a0
  have a2 := step n0 false rfl a0
  have a3 := step n1 true rfl a1
  have a5 := step n3 true rfl a3
  have a6 := step n3 false rfl a3
  have a9 := step n5 true rfl a5
  have a10 := step n6 true rfl a6
  have a4 := step n2 true rfl a2
  have a7 := step n4 true rfl a4
  have a8 := step n4 false rfl a4
  have a11 := step n8 true rfl a8
  have a12 := step n8 false rfl a8
  have a13 := step n9 true rfl a9
  have a14 := step n9 false rfl a9
  have a15 := step n13 true rfl a13
  have a18 := step n15 false rfl a15
  have a17 := step n18 true rfl a18
  have a20 := step n18 false rfl a18
  have a19 := step n17 true rfl a17
  have a16 := step n17 false rfl a17
  have a21 := step n19 true rfl a19
  have a22 := step n21 true rfl a21
  intro p
  match p with
  | n0 => exact a0
  | n1 => exact a1
  | n2 => exact a2
  | n3 => exact a3
  | n4 => exact a4
  | n5 => exact a5
  | n6 => exact a6
  | n7 => exact a7
  | n8 => exact a8
  | n9 => exact a9
  | n10 => exact a10
  | n11 => exact a11
  | n12 => exact a12
  | n13 => exact a13
  | n14 => exact a14
  | n15 => exact a15
  | n16 => exact a16
  | n17 => exact a17
  | n18 => exact a18
  | n19 => exact a19
  | n20 => exact a20
  | n21 => exact a21
  | n22 => exact a22

/-! ## 배치 -/

/-- 노드마다 글자 하나를 정한 배치. `E` 는 남는 글자(있다면 하나). -/
structure Layout (g : List (List Char)) (E : Option (Nat × Nat)) (K : Nd → Ctl) : Prop where
  ok : ∀ p, Ok2 (K p).s
  inj : ∀ p q, (K p).r = (K q).r → (K p).c = (K q).c → p = q
  chr : ∀ p, ∃ ch, cellAt g (K p).r (K p).c = some ch
  nopE : ∀ r c ch, cellAt g r c = some ch → opOf ch = .nop → E = some (r, c)
  notE : ∀ p, E ≠ some ((K p).r, (K p).c)
  go : ∀ p f, live p f = true → ∃ k', Lands g (next g (K p) f) k' ∧
    (E = some (k'.r, k'.c) ∨ (k'.r, k'.c) = ((K (nxt p f)).r, (K (nxt p f)).c))
  st : Lands g start (K n0)

def eIx (a : Nat) : Option (Nat × Nat) → Nat
  | some q => ixOf a q
  | none => 30

theorem layout_sol {g E K} (L : Layout g E K) {ls : List Nat} (hls : g.map List.length = ls) {a n T : Nat}
    (hix : ∀ r c, c < ls.getD r 0 → ixOf a (r, c) < n ∧ cellOf a (ixOf a (r, c)) = (r, c))
    (hT : specT ls a n T = true) :
    SolN T (eIx a E) n (fun i => ixOf a ((K (Nd.of i)).r, (K (Nd.of i)).c))
      (fun i => codeOf (outDir g (K (Nd.of i))).1 (outDir g (K (Nd.of i))).2) ordN := by
  have hlt : ∀ p, (K p).c < ls.getD (K p).r 0 := by
    intro p; obtain ⟨ch, h⟩ := L.chr p; rw [← hls]; exact cell_some h
  have hdir : ∀ p, Ok2 (outDir g (K p)).2 := fun p => outDir_ok2 _ _ (L.ok p)
  have spec : ∀ p (d : Dir) (s : Nat), Ok2 s →
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d s) = 31 ∨
      ∃ q, landL ls d s 40 (advL ls (K p).r (K p).c d s) = some q ∧
        look T (ixOf a ((K p).r, (K p).c)) (codeOf d s) = ixOf a q := by
    intro p d s hs
    obtain ⟨h1, h2⟩ := hix _ _ (hlt p)
    obtain ⟨h3, h4⟩ := mem_dirs d hs
    have := allN_true (allN_true hT _ h1) _ h3
    rw [h2, h4] at this
    simp only at this
    split at this
    · rename_i q hq; exact .inr ⟨q, hq, Nat.eq_of_beq_eq_true this⟩
    · exact .inl (Nat.eq_of_beq_eq_true this)
  have main : ∀ p f, live p f = true →
      let d := if f then (outDir g (K p)).1 else (outDir g (K p)).1.rev
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d (outDir g (K p)).2) = eIx a E ∨
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d (outDir g (K p)).2) = 31 ∨
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d (outDir g (K p)).2) = ixOf a ((K (nxt p f)).r, (K (nxt p f)).c) := by
    intro p f hl d
    rcases spec p d _ (hdir p) with h | ⟨q, h1, h2⟩
    · exact .inr (.inl h)
    · obtain ⟨k', h3, h4⟩ := L.go p f hl
      have h5 := lands_landL L.nopE h3 40 q
      rw [next_eq] at h5
      simp only [adv_len, hls] at h5
      have eE : ∀ z, E = some z → eIx a E = ixOf a z := by intro z e; rw [e]; rfl
      rcases h5 h1 with h | h
      · left; rw [h2, eE _ h]
      · rcases h4 with h4 | h4
        · left; rw [h2, eE _ h4, h]
        · right; right; rw [h2, h, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _; exact (hix _ _ (hlt _)).1
  · intro p q hp hq e
    have h1 := (hix _ _ (hlt (Nd.of p))).2
    have h2 := (hix _ _ (hlt (Nd.of q))).2
    simp only at e
    rw [e, h2] at h1
    have h3 := L.inj _ _ (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm
    rw [← ix_of p hp, ← ix_of q hq, h3]
  · intro p _; exact (mem_dirs _ (hdir _)).1
  · intro x hx; exact (ordN_ok x hx).1
  · intro x hx s hs
    obtain ⟨_, h, _⟩ := ordN_ok x hx
    rcases h with h | ⟨h1, h2⟩
    · rw [h] at hs; cases hs
    · have h3 : Nd.of s = nxt (Nd.of x.1) true := by
        have : s = (nxt (Nd.of x.1) true).ix := by omega
        rw [this, of_ix]
      have := main (Nd.of x.1) true h1
      simp only [if_true] at this
      rw [h3]; exact this
  · intro x hx s hs
    obtain ⟨_, _, h⟩ := ordN_ok x hx
    rcases h with h | ⟨h1, h2⟩
    · rw [h] at hs; cases hs
    · have h3 : Nd.of s = nxt (Nd.of x.1) false := by
        have : s = (nxt (Nd.of x.1) false).ix := by omega
        rw [this, of_ix]
      have := main (Nd.of x.1) false h1
      simp only [Bool.false_eq_true, if_false] at this
      rw [h3, flip_code _ (hdir _)]; exact this

/-- 배치가 있으면 유한 탐색이 그것을 찾는다. -/
theorem layout_go {g E K} (L : Layout g E K) {ls : List Nat} (hls : g.map List.length = ls) {a n T : Nat} (hn : n ≤ 24)
    (hix : ∀ r c, c < ls.getD r 0 → ixOf a (r, c) < n ∧ cellOf a (ixOf a (r, c)) = (r, c))
    (hEr : ∀ e, E = some e → e.2 < ls.getD e.1 0) (hT : specT ls a n T = true) :
    goN T (eIx a E) n ordN ((ixOf a ((K n0).r, (K n0).c) + 1) * 32 ^ 0)
      (2 ^ ixOf a ((K n0).r, (K n0).c) + 2 ^ eIx a E) = true := by
  have hlt : ∀ p, (K p).c < ls.getD (K p).r 0 := by
    intro p; obtain ⟨ch, h⟩ := L.chr p; rw [← hls]; exact cell_some h
  have hS := layout_sol L hls hix hT
  have hE : ∀ p, p < 23 → (fun i => ixOf a ((K (Nd.of i)).r, (K (Nd.of i)).c)) p ≠ eIx a E := by
    intro p _ e
    have h1 := hix _ _ (hlt (Nd.of p))
    cases hx : E with
    | none => rw [hx] at e; simp only [eIx] at e; omega
    | some z =>
      rw [hx] at e; simp only [eIx] at e
      have h2 := (hix z.1 z.2 (hEr z hx)).2
      have h3 := h1.2
      rw [e] at h3
      have h4 : z = ((K (Nd.of p)).r, (K (Nd.of p)).c) := h2.symm.trans h3
      exact L.notE (Nd.of p) (by rw [hx, h4])
  exact goN_ok (by omega) hE ordN hS _ _ (agree_start (P := fun i => ixOf a ((K (Nd.of i)).r, (K (Nd.of i)).c))
    (by have := (hix _ _ (hlt n0)).1; show ixOf a ((K n0).r, (K n0).c) < 31; omega) (hE 0 (by omega)))

end Aheui
