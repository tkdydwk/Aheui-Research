import C8
/-!
  # 같은 흐름도를 구현하는 코드의 길이 하한 (4) — 글자 수 세기와 결론
-/
namespace Aheui
open Nd

/-! ## 글자 수 -/

theorem rows_len : ∀ (src : List Char), ((rows src).map List.length).sum + (rows src).length = src.length + 1 ∧ rows src ≠ [] := by
  intro src
  induction src with
  | nil => exact ⟨rfl, by simp [rows]⟩
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hc : c = '\n'
    · have e : rows (c :: cs) = [] :: rows cs := by simp only [rows, if_pos hc]
      rw [e]
      refine ⟨?_, by simp⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]; omega
    · cases hr : rows cs with
      | nil => exact absurd hr h2
      | cons l ls =>
        have e : rows (c :: cs) = (c :: l) :: ls := by simp only [rows, if_neg hc, hr]
        rw [e]
        rw [hr] at h1
        refine ⟨?_, by simp⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢; omega

/-- 글자가 있는 자리의 목록 -/
def cellsF : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | r, l :: ls => (List.range l).map (fun c => (r, c)) ++ cellsF (r+1) ls

theorem cellsF_len : ∀ ls r, (cellsF r ls).length = ls.sum := by
  intro ls
  induction ls with
  | nil => intro r; rfl
  | cons l ls ih => intro r; simp [cellsF, ih]

theorem mem_cellsF : ∀ ls r i c, c < ls.getD i 0 → (r + i, c) ∈ cellsF r ls := by
  intro ls
  induction ls with
  | nil => intro r i c h; simp at h
  | cons l ls ih =>
    intro r i c h
    simp only [cellsF]
    cases i with
    | zero =>
      refine List.mem_append.2 (.inl (List.mem_map.2 ⟨c, List.mem_range.2 (by simpa using h), rfl⟩))
    | succ i =>
      refine List.mem_append.2 (.inr ?_)
      have := ih (r+1) i c (by simpa using h)
      rwa [show r + 1 + i = r + (i+1) from by omega] at this

/-- 서로 다른 P 개를 뺀 나머지는 많아야 |C| - |P| 개다. -/
theorem rest_count : ∀ (P C : List (Nat × Nat)), P.Nodup → (∀ x ∈ P, x ∈ C) →
    C.countP (fun z => decide (z ∉ P)) + P.length ≤ C.length := by
  intro P
  induction P with
  | nil => intro C _ _; simp
  | cons a P ih =>
    intro C hn hs
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have ha : a ∈ C := hs a List.mem_cons_self
    have h3 := ih (C.erase a) h2 (by
      intro x hx
      have : x ≠ a := fun e => h1 (e ▸ hx)
      exact (List.mem_erase_of_ne this).2 (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at h3
    have hpos : 0 < C.length := List.length_pos_of_mem ha
    have h4 : C.countP (fun z => decide (z ∉ a :: P)) = (C.erase a).countP (fun z => decide (z ∉ a :: P)) := by
      rw [(List.perm_cons_erase ha).countP_eq, List.countP_cons_of_neg (by simp)]
    have h5 : (C.erase a).countP (fun z => decide (z ∉ a :: P)) ≤ (C.erase a).countP (fun z => decide (z ∉ P)) := by
      refine List.countP_mono_left (fun x _ hx => ?_)
      have hx := of_decide_eq_true hx
      exact decide_eq_true (fun h => hx (List.mem_cons_of_mem _ h))
    simp only [List.length_cons]; omega

theorem rest_len (P C : List (Nat × Nat)) (h1 : P.Nodup) (h2 : ∀ x ∈ P, x ∈ C) :
    (C.filter (fun z => decide (z ∉ P))).length + P.length ≤ C.length := by
  rw [← List.countP_eq_length_filter]; exact rest_count P C h1 h2

theorem all_nodup : Nd.all.Nodup := by decide

/-! ## 결론 -/

/-- 흐름도를 구현하고 글자를 겸용하지 않는 코드가 24자 이하라면 배치가 나온다. -/
theorem make_layout {src R} (h : Implements src R) (hs : NoShare R) (hlen : src.length ≤ 24) :
    ∃ E K, Layout (rows src) E K ∧ (∀ e, E = some e → e.2 < ((rows src).map List.length).getD e.1 0) ∧
      23 ≤ ((rows src).map List.length).sum ∧ (((rows src).map List.length).sum = 23 → E = none) := by
  obtain ⟨k0, hk0, hr0⟩ := h.1
  have s0 : Ok2 k0.s := lands_ok2 hk0 (.inl rfl)
  have ex := hosted h hr0 s0
  -- n0 은 실제 출발점이 닿는 자리로 정한다
  have ⟨K, hK0, hK⟩ : ∃ K : Nd → Ctl, K n0 = k0 ∧ ∀ p, R (K p) p ∧ Ok2 (K p).s := by
    refine ⟨fun p => if p = n0 then k0 else Classical.choose (ex p), if_pos rfl, fun p => ?_⟩
    by_cases e : p = n0
    · subst e; simp only [if_true]; exact ⟨hr0, s0⟩
    · simp only [if_neg e]; exact Classical.choose_spec (ex p)
  have char : ∀ k p, R k p → ∃ ch, cellAt (rows src) k.r k.c = some ch ∧ opOf ch ≠ .nop := by
    intro k p hk
    have hf := (h.2 k p hk).1
    unfold fetch at hf
    cases hx : cellAt (rows src) k.r k.c with
    | none => rw [hx] at hf; exact absurd hf.symm (ops_ne_nop p)
    | some ch => rw [hx] at hf; exact ⟨ch, rfl, by rw [show opOf ch = ops p from hf]; exact ops_ne_nop p⟩
  have hinj : ∀ p q, ((K p).r, (K p).c) = ((K q).r, (K q).c) → p = q := by
    intro p q e; exact hs _ _ _ _ (hK p).1 (hK q).1 (congrArg Prod.fst e) (congrArg Prod.snd e)
  let ls := (rows src).map List.length
  let P := Nd.all.map (fun p => ((K p).r, (K p).c))
  let C := cellsF 0 ls
  have inC : ∀ r c, c < ls.getD r 0 → (r, c) ∈ C := by
    intro r c hc; have := mem_cellsF ls 0 r c hc; rwa [Nat.zero_add] at this
  have hPn : P.Nodup := List.pairwise_map.2 (all_nodup.imp (fun hne e => hne (hinj _ _ e)))
  have hPC : ∀ x ∈ P, x ∈ C := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ch, h1, _⟩ := char _ _ (hK p).1
    exact inC _ _ (cell_some h1)
  have hcount := rest_len P C hPn hPC
  have hPl : P.length = 23 := by simp only [P, List.length_map]; rfl
  have hCl : C.length = ls.sum := cellsF_len ls 0
  obtain ⟨hr1, hr2⟩ := rows_len src
  have hpos : 0 < (rows src).length := List.length_pos_iff.2 hr2
  have hsum : ls.sum + (rows src).length = src.length + 1 := hr1
  generalize hRest : C.filter (fun z => decide (z ∉ P)) = Rest at hcount
  have hone : ∀ z ∈ Rest, Rest.head? = some z := by
    intro z hz
    match Rest, hz, hcount with
    | [y], hz, _ => simp only [List.mem_singleton] at hz; subst hz; rfl
    | y :: y' :: t, _, hc => simp only [List.length_cons] at hc; omega
  have inRest : ∀ z, z ∈ C → z ∉ P → Rest.head? = some z := by
    intro z h1 h2; exact hone z (by rw [← hRest]; exact List.mem_filter.2 ⟨h1, by simpa using h2⟩)
  have ofRest : ∀ z, Rest.head? = some z → z ∈ C ∧ z ∉ P := by
    intro z hz
    have : z ∈ Rest := List.mem_of_mem_head? (by simpa using hz)
    rw [← hRest] at this
    have := List.mem_filter.1 this
    exact ⟨this.1, by simpa using this.2⟩
  have memC : ∀ (ls : List Nat) r0 z, z ∈ cellsF r0 ls → r0 ≤ z.1 ∧ z.2 < ls.getD (z.1 - r0) 0 := by
    intro ls
    induction ls with
    | nil => intro r0 z hz; cases hz
    | cons l ls ih =>
      intro r0 z hz
      simp only [cellsF] at hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
        refine ⟨Nat.le_refl _, ?_⟩
        simpa using List.mem_range.1 hc
      · obtain ⟨h1, h2⟩ := ih _ _ hz
        refine ⟨by omega, ?_⟩
        rw [show z.1 - r0 = (z.1 - (r0+1)) + 1 from by omega]
        simpa using h2
  refine ⟨Rest.head?, K, ⟨fun p => (hK p).2, fun p q h1 h2 => hinj p q (by rw [h1, h2]), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p; obtain ⟨ch, h1, _⟩ := char _ _ (hK p).1; exact ⟨ch, h1⟩
  · intro r c ch h1 h2
    refine inRest _ (inC _ _ (cell_some h1)) ?_
    intro hx
    obtain ⟨p, _, e⟩ := List.mem_map.1 hx
    obtain ⟨ch', h3, h4⟩ := char _ _ (hK p).1
    have e1 : (K p).r = r := congrArg Prod.fst e
    have e2 : (K p).c = c := congrArg Prod.snd e
    rw [e1, e2, h1] at h3
    injection h3 with h3
    exact h4 (h3 ▸ h2)
  · intro p e
    exact (ofRest _ e).2 (List.mem_map.2 ⟨p, Nd.mem_all p, rfl⟩)
  · intro p f hl
    obtain ⟨k', h1, h2⟩ := (h.2 _ p (hK p).1).2 f hl
    refine ⟨k', h1, ?_⟩
    obtain ⟨ch, h3, _⟩ := char _ _ h2
    by_cases hx : (k'.r, k'.c) ∈ P
    · right
      obtain ⟨q, _, e⟩ := List.mem_map.1 hx
      have : q = nxt p f := hs _ _ _ _ (hK q).1 h2 (congrArg Prod.fst e) (congrArg Prod.snd e)
      rw [← this]; exact e.symm
    · exact .inl (inRest _ (inC _ _ (cell_some h3)) hx)
  · rw [hK0]; exact hk0
  · intro e he
    have := (memC _ _ _ (ofRest _ he).1).2
    rwa [Nat.sub_zero] at this
  · show 23 ≤ ls.sum; omega
  · intro e
    have : Rest.length = 0 := by have : ls.sum = 23 := e; omega
    rw [List.length_eq_zero_iff.1 this]; rfl

/-! 커널이 큰 수를 하나씩 세지 않도록 인자를 미리 계산해 둔다. -/

theorem pick (T E n : Nat) {E' A A' U U' : Nat} (h1 : E = E') (h2 : A = A') (h3 : U = U') :
    goN T E n ordN A U = goN T E' n ordN A' U' := by rw [h1, h2, h3]

theorem arg23 : goN tab23 (eIx 23 none) 23 ordN ((ixOf 23 (0, 0) + 1) * 32 ^ 0) (2 ^ ixOf 23 (0, 0) + 2 ^ eIx 23 none)
    = goN tab23 30 23 ordN 1 1073741825 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24n : goN tab24 (eIx 24 none) 24 ordN ((ixOf 24 (0, 0) + 1) * 32 ^ 0) (2 ^ ixOf 24 (0, 0) + 2 ^ eIx 24 none)
    = goN tab24 30 24 ordN 1 1073741825 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24a : goN tab24 (eIx 24 (some (0, 0))) 24 ordN ((ixOf 24 (0, 1) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 1) + 2 ^ eIx 24 (some (0, 0))) = goN tab24 0 24 ordN 2 3 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24b : goN tab24 (eIx 24 (some (0, 0))) 24 ordN ((ixOf 24 (0, 2) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 2) + 2 ^ eIx 24 (some (0, 0))) = goN tab24 0 24 ordN 3 5 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24c : goN tab24 (eIx 24 (some (0, 0))) 24 ordN ((ixOf 24 (0, 23) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 23) + 2 ^ eIx 24 (some (0, 0))) = goN tab24 0 24 ordN 24 8388609 :=
  pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24 (c : Nat) : goN tab24 (eIx 24 (some (0, c+1))) 24 ordN ((ixOf 24 (0, 0) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 0) + 2 ^ eIx 24 (some (0, c+1))) = goN tab24 (c+1) 24 ordN 1 (1 + 2 ^ (c+1)) :=
  pick _ _ _ (by simp [eIx, ixOf]) (by decide) (by simp [eIx, ixOf])
theorem hole24 (c : Nat) (h : c < 23) : goN tab24 (c+1) 24 ordN 1 (1 + 2 ^ (c+1)) = false := by
  have := allN_true none24 c h
  have e : Nat.add 1 (Nat.pow 2 (c+1)) = 1 + 2 ^ (c+1) := rfl
  rw [e] at this
  simpa using this
theorem arg2 (a : Nat) : goN (tab2.getD a 0) (eIx a none) 23 ordN ((0 + 1) * 32 ^ 0) (2 ^ 0 + 2 ^ eIx a none)
    = goN (tab2.getD a 0) 30 23 ordN 1 1073741825 := pick _ _ _ rfl (by decide) (by
      have : eIx a none = 30 := rfl
      rw [this])
theorem hole2 (a : Nat) (h : a < 24) : goN (tab2.getD a 0) 30 23 ordN 1 1073741825 = false := by
  have := allN_true none2 a h
  simpa using this

/-- **정리 (길이의 하한).** `code23` 과 같은 흐름도를 구현하고 한 글자가 두 노드를 겸하지 않는 모든 원시 코드는
  줄바꿈까지 세어 25자 이상이다. 격자 모양, 방향, 복제, 길 안내용 글자는 무엇이든 좋다. -/
theorem flow_lower {src R} (h : Implements src R) (hs : NoShare R) : 25 ≤ src.length := by
  by_cases hlen : 25 ≤ src.length
  · exact hlen
  exfalso
  obtain ⟨E, K, L, hE, h23, hE0⟩ := make_layout h hs (by omega)
  obtain ⟨h1, h2⟩ := rows_len src
  generalize hls : (rows src).map List.length = ls at *
  have hll : ls.length = (rows src).length := by rw [← hls, List.length_map]
  -- 출발점이 놓이는 글자
  have hst := lands_landL L.nopE L.st
  rw [hls] at hst
  match ls, hls, hll with
  | [], _, hll => exact h2 (List.length_eq_zero_iff.1 hll.symm)
  | [n], hls, hll =>
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at *
    have hix : ∀ r c, c < [n].getD r 0 → ixOf n (r, c) < n ∧ cellOf n (ixOf n (r, c)) = (r, c) := by
      intro r c hc
      cases r with
      | zero => have : c < n := by simpa using hc
                simp [ixOf, cellOf, this]
      | succ r => simp at hc
    have hn : n = 23 ∨ n = 24 := by omega
    rcases hn with hn | hn
    · subst hn
      have e0 := hE0 (by omega)
      subst e0
      have h0 := (hst 1 (0, 0) rfl).resolve_left (by simp)
      have go := layout_go L hls (n := 23) (by omega) hix hE spec23
      have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
      rw [e1, arg23, none23] at go
      cases go
    · subst hn
      have go := layout_go L hls (n := 24) (by omega) hix hE spec24
      cases hEc : E with
      | none =>
        subst hEc
        have h0 := (hst 1 (0, 0) rfl).resolve_left (by simp)
        have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
        rw [e1, arg24n, none24n] at go
        cases go
      | some e =>
        obtain ⟨r, c⟩ := e
        have hc := hE _ hEc
        have hr : r = 0 := by
          cases r with
          | zero => rfl
          | succ r => simp at hc
        subst hr
        have hc : c < 24 := by simpa using hc
        cases c with
        | succ c =>
          have h0 := (hst 1 (0, 0) rfl).resolve_left (by rw [hEc]; simp)
          have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
          rw [e1, hEc, arg24 c, hole24 c (by omega)] at go
          cases go
        | zero =>
          -- 첫 글자가 남는 글자
          have hx := start_exit (e := (0, 0)) (fun r c ch a b => by
            have := L.nopE r c ch a b; rw [hEc] at this; injection this with this; exact this.symm) L.st (.inl rfl)
          rw [hls] at hx
          have hne : ((K n0).r, (K n0).c) ≠ (0, 0) := fun e => L.notE n0 (by rw [hEc, e])
          rcases hx with hx | ⟨d, s, hs2, hx⟩
          · exact hne (hx 1 (0, 0) rfl).symm
          · rw [hEc] at go
            have cs : (d = .right ∧ s = 1) ∨ (d = .right ∧ s = 2) ∨ d = .left ∨ d = .down ∨ d = .up := by
              rcases hs2 with e | e <;> subst e <;> cases d <;> simp
            rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl | rfl
            · have e1 : ((K n0).r, (K n0).c) = (0, 1) := (hx 40 (0, 1) (by decide)).symm
              rw [e1, arg24a, none24s1] at go; cases go
            · have e1 : ((K n0).r, (K n0).c) = (0, 2) := (hx 40 (0, 2) (by decide)).symm
              rw [e1, arg24b, none24s2] at go; cases go
            · have e1 : ((K n0).r, (K n0).c) = (0, 23) := by
                rcases hs2 with e | e <;> subst e <;> exact (hx 40 (0, 23) (by decide)).symm
              rw [e1, arg24c, none24s3] at go; cases go
            · rcases hs2 with e | e <;> subst e <;> exact hne (hx 40 (0, 0) (by decide)).symm
            · rcases hs2 with e | e <;> subst e <;> exact hne (hx 40 (0, 0) (by decide)).symm
  | [a, b], hls, hll =>
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at *
    have hb : b = 23 - a := by omega
    subst hb
    have e0 := hE0 (by omega)
    subst e0
    have hix : ∀ r c, c < [a, 23 - a].getD r 0 → ixOf a (r, c) < 23 ∧ cellOf a (ixOf a (r, c)) = (r, c) := by
      intro r c hc
      match r with
      | 0 => have : c < a := by simpa using hc
             simp only [ixOf, cellOf, if_true, if_pos this, and_true]; omega
      | 1 => have : c < 23 - a := by simpa using hc
             simp only [ixOf, cellOf]
             rw [if_neg (by omega), if_neg (by omega)]
             exact ⟨by omega, by rw [show a + c - a = c from by omega]⟩
      | r+2 => simp at hc
    have go := layout_go L hls (n := 23) (by omega) hix hE (allN_true spec2 a (by omega))
    have e1 : ixOf a ((K n0).r, (K n0).c) = 0 := by
      cases a with
      | zero =>
        have h0 := (hst 2 (1, 0) rfl).resolve_left (by simp)
        have e1 : ((K n0).r, (K n0).c) = (1, 0) := h0.symm
        rw [e1]; rfl
      | succ a =>
        have h0 := (hst 1 (0, 0) (by simp [landL, start])).resolve_left (by simp)
        have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
        rw [e1]; rfl
    rw [e1, arg2 a, hole2 a (by omega)] at go
    cases go
  | a :: b :: c :: t, _, hll =>
    simp only [List.sum_cons, List.length_cons] at *; omega

/-- **정리 (하한과 실례가 만난다).** 이 모임에서 가장 짧은 코드의 길이는 정확히 25자(한글 23자 + 줄바꿈 2개)이고,
  `code23` 이 그 길이를 이룬다. 모임에 속한 코드는 모두 BOJ 2750 을 푼다. -/
theorem flow_exact {w} (hw : Small w) :
    (Solves w code23 ∧ Implements code23 role23 ∧ NoShare role23 ∧ code23.length = 25) ∧
    ∀ src R, Implements src R → NoShare R → Solves w src ∧ 25 ≤ src.length :=
  ⟨⟨code23_solves hw, code23_implements, code23_noshare, rfl⟩,
   fun _ _ h hs => ⟨implements_solves hw h, flow_lower h hs⟩⟩

end Aheui

#print axioms Aheui.flow_exact
