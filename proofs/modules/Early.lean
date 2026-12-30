import Late
/-! # `상` 을 일찍 만나는 입력

산술의 종류, 넘침, 걸음 수와 상관없다. `상` 을 만나기 전에는 스택 하나만 쓰므로, `상` 을 `ㅎ` 으로 바꾼 코드에 정리 S 의 세기를 쓴다.
마지막 53자를 읽기 전에 `상` 을 만나지 않는 입력은 몇 가지 안 되고, 따라서 모든 풀이는 어떤 입력에서 `상` 을 일찍 만난다(`early_sel`). -/
namespace Aheui

/-! ### `상` 을 `ㅎ` 으로 바꾸기 -/

def ph (c : Char) : Char := if opOf c = .sel 21 then '하' else c

theorem ph_nl (c : Char) : ph c = '\n' ↔ c = '\n' := by
  unfold ph; split
  · rename_i h
    constructor
    · intro h; exact absurd h (by decide)
    · intro e; subst e; exact absurd h (by decide)
  · exact Iff.rfl

theorem rows_ph : ∀ src : List Char, rows (src.map ph) = (rows src).map (List.map ph) := by
  intro src; induction src with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, rows, ph_nl]
    split
    · rw [ih]; rfl
    · rw [ih]; cases rows cs <;> rfl

theorem hc_ph (src : List Char) : hangulCount (src.map ph) = hangulCount src := by
  have key : ∀ c, isHangul (ph c) = isHangul c := by
    intro c; unfold ph; split
    · rename_i h
      cases hh : isHangul c with
      | true => decide
      | false => simp [opOf, hh] at h
    · rfl
  unfold hangulCount
  induction src with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.filter_cons, key]; split <;> simp [ih]

theorem cell_ph (g : List (List Char)) (r c) : cellAt (g.map (List.map ph)) r c = (cellAt g r c).map ph := by
  unfold cellAt
  rw [List.getElem?_map]
  cases g[r]? <;> simp

theorem adv_ph (g : List (List Char)) (r c d s) : advance (g.map (List.map ph)) r c d s = advance g r c d s := by
  have h1 : ∀ m, (g.map (List.map ph)).foldl (fun m l => max m l.length) m = g.foldl (fun m l => max m l.length) m := by
    intro m; rw [List.foldl_map]; simp
  have h2 : ((g.map (List.map ph)).getD r []).length = (g.getD r []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases g[r]? <;> simp
  have h3 : ∀ g : List (List Char), (g.map (List.map ph)).findIdx (fun l => decide (c < l.length)) = g.findIdx (fun l => decide (c < l.length)) := by
    intro g; induction g with
    | nil => rfl
    | cons a g ih => simp only [List.map_cons, List.findIdx_cons, ih, List.length_map]
  unfold advance
  simp only [h1, h2, h3, ← List.map_reverse, List.length_map]

theorem cut_ph (src : List Char) : Cut (rows src) (rows (src.map ph)) := by
  rw [rows_ph]
  constructor
  · intro k h
    unfold fetch at h ⊢; rw [cell_ph]
    cases e : cellAt (rows src) k.r k.c with
    | none => rw [e] at h; cases h
    | some ch => rw [e] at h; simp only [Option.map_some, ph]; simp only at h; rw [if_pos h]; decide +kernel
  · intro k h
    have hc : cellAt ((rows src).map (List.map ph)) k.r k.c = cellAt (rows src) k.r k.c := by
      rw [cell_ph]
      unfold fetch at h
      cases e : cellAt (rows src) k.r k.c with
      | none => rfl
      | some ch => rw [e] at h; simp only at h; simp only [Option.map_some, ph, if_neg h]
    refine ⟨by unfold fetch; rw [hc], fun f => ?_⟩
    simp only [next, hc, adv_ph]

/-! ### `상` 뒤의 출력 -/

abbrev WC := Unit ⊕ (Ctl × Nat)
def WV (g : List (List Char)) (w : WC) : Prop :=
  match w with | .inl a => (fun _ => True) a | .inr b => (fun x : Ctl × Nat => AK g x.1 ∧ x.2 < 54) b
def WE (g : List (List Char)) (w : WC) (T : List Char) : Prop :=
  match w with | .inl _ => T = [] | .inr (k, j) => ∃ i m, i <:+ F1 ∧ i.length = j ∧ veval wrap64 g m k 21 [] i = some T

theorem we_of {g T} (h : Tail g F1 T) : ∃ w, WV g w ∧ WE g w T := by
  rcases h with h | ⟨k, i, m, h1, h2, h3⟩
  · exact ⟨.inl (), trivial, h⟩
  · have := h1.length_le; rw [F1_len] at this
    exact ⟨.inr (k, i.length), ⟨h2, by simp only; omega⟩, i, m, h1, rfl, h3⟩
theorem we_det {g w T T'} (h : WE g w T) (h' : WE g w T') : T = T' := by
  rcases w with u | ⟨k, j⟩
  · exact h.trans h'.symm
  · obtain ⟨i, m, h1, h2, h3⟩ := h
    obtain ⟨i', m', h1', h2', h3'⟩ := h'
    have := suf_eq h1 h1' (by rw [h2, h2']); subst this
    exact veval_det _ _ _ _ _ _ _ _ h3 h3'

/-! ### 네 갈래 -/

variable {src : List Char}

/-- 다 읽기 전의 출력이 짧은 갈래 -/
abbrev SC := Bool × Bool × WC
def VS (src : List Char) (c : SC) : Prop := (fun _ => True) c.1 ∧ (fun _ => True) c.2.1 ∧ WV (rows src) c.2.2
def RS (src : List Char) (x : Nat) (c : SC) : Prop := ∃ T', WE (rows src) c.2.2 T' ∧ ob c.2.1 ++ T' ++ nlv c.1 = text (ba x) ++ fin1

def nW : Nat := 1 + 2^20 * (4 * 3) * 2 * 54
def nS : Nat := 2 * (2 * nW)
theorem card_wv (hc : hangulCount src ≤ 2^20) : Card (WV (rows src)) nW := by
  have h1 : Card (fun _ : Unit => True) 1 := ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun _ _ _ _ _ => rfl⟩
  have h2 := h1.or (((card_ak src).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))).prod (Card.nat 54))
  exact h2.sub (fun x hx => by cases x <;> exact hx)

/-- a 번 묶음의 입력에서 마지막 여섯 줄 `yy` 를 읽기 전에 `상` 을 만난다. 그때까지의 출력 `o` 는 많아야 한 글자이고,
뒤에 무엇이 오든(`z`) 그 뒤의 실행은 빈 큐에서 시작한다. -/
def Early (src : List Char) (a : Nat) : Prop := ∃ o k x, x ≠ [] ∧ x <:+ hd9 ++ text (bl 444 0 a) ∧ o.length ≤ 1 ∧ 1 ≤ k.s ∧ k.s ≤ 2 ∧
  Rch (rows src) (inputText (ba a ++ [1000])) k 21 [] (x ++ (yy ++ fin1)) ∧
  ∀ z n T, veval wrap64 (rows src) n start 0 [] ((hd9 ++ text (bl 444 0 a)) ++ z) = some T →
    ∃ m T', veval wrap64 (rows src) m k 21 [] (x ++ z) = some T' ∧ T = o ++ T'

theorem solve_veval {A} (h : Solves wrap64 src) (hok : ∀ k, Okay A (fetch (rows src) k)) (xs) (hv : Valid xs) :
    ∃ n T, veval wrap64 (rows src) n start 0 [] (inputText xs) = some T ∧ Accept xs T := by
  obtain ⟨n, T, e, ha⟩ := h xs hv
  exact ⟨n, T, by rw [← eval_view (w := wrap64) hok n start (mem0 xs) 0 [] (inputText xs) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩]; exact e, ha⟩

theorem inp_split {a} (hlt : a < 6^444) (f : List Char) : (hd9 ++ text (ba a)) ++ f = (hd9 ++ text (bl 444 0 a)) ++ (yy ++ f) := by
  rw [ba_split hlt]; simp

/-- 정답의 첫 글자는 `-`, 둘째 글자는 마지막 수가 1000 이면 `9`, -1000 이면 `1` 이다. -/
theorem two_runs {a T T2} (ha : Accept (ba a ++ [1000]) T) (ha2 : Accept (ba a ++ [-1000]) T2) :
    ∃ v, T ++ nlv v = text (ba a) ++ fin1 ∧ (∃ t, T = '-' :: '9' :: t) ∧ ∃ t, T2 = '-' :: '1' :: t := by
  obtain ⟨v, hv⟩ := acc ha
  obtain ⟨v2, hv2⟩ := acc ha2
  rw [srt1] at hv
  obtain ⟨r2, hr2⟩ := srt2 a
  rw [hr2] at hv2
  obtain ⟨r1, hr1⟩ := ba_head a
  have hv3 : ∃ x r, T ++ nlv v = '-' :: '9' :: x :: r := by
    rw [hv, hr1]
    cases r1 with
    | nil => exact ⟨_, _, rfl⟩
    | cons x r => exact ⟨_, _, rfl⟩
  obtain ⟨x, r, hv3⟩ := hv3
  exact ⟨v, hv, two_heads hv3 hv2⟩

theorem late_card {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay A (fetch (rows src) k)) :
    Card (fun a => a < 6^444 ∧ ¬ Early src a) (nS + (nX * NB + NA * nK nW)) := by
  classical
  have cut := cut_ph src
  have hok' : ∀ k, Okay A (fetch (rows (src.map ph)) k) := by
    intro k
    by_cases hs : fetch (rows src) k = .sel 21
    · rw [cut.sel k hs]; exact .inr (.inl rfl)
    · rw [(cut.same k hs).1]; exact hok k
  have ho : ∀ k, OneStack 0 (fetch (rows (src.map ph)) k) := by
    intro k
    have hns : ∀ j, fetch (rows (src.map ph)) k ≠ .sel j := by
      intro j hj
      by_cases hs : fetch (rows src) k = .sel 21
      · rw [cut.sel k hs] at hj; cases hj
      · rw [(cut.same k hs).1] at hj
        rcases hok k with e | e | e | e | e | e | e | e | ⟨_, e⟩
        all_goals first | (rw [hj] at e; cases e; done) | skip
        · exact hs e
        · rw [hj] at e; simp [arith] at e
    exact ⟨fun j hj => absurd hj (hns j), fun _ _ => rfl⟩
  have hc' : hangulCount (src.map ph) ≤ 2^20 := by rw [hc_ph]; exact hc
  have view := solve_veval h hok
  have toS : ∀ xs n o, veval wrap64 (rows (src.map ph)) n start 0 [] (inputText xs) = some o →
      seval wrap64 (rows (src.map ph)) n ⟨q00, [], inputText xs⟩ = some o := by
    intro xs n o e
    rw [← eval_sview (w := wrap64) (t := 0) (by decide) ho n (mem0 xs) q00 [] (inputText xs) ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩]
    rw [← eval_view (w := wrap64) hok' n start (mem0 xs) 0 [] (inputText xs) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩] at e
    exact e
  have tot : ∀ a, a < 6^444 ∧ ¬ Early src a → (∃ c, VS src c ∧ RS src a c) ∨ OneS (src.map ph) (WV (rows src)) (WE (rows src)) (a % NA) (a / NA) := by
    intro a ⟨hlt, hne⟩
    obtain ⟨n, T, e, ha⟩ := view _ (valid_ba a 1000 (.inl rfl))
    obtain ⟨n2, T2, e2, ha2⟩ := view _ (valid_ba a (-1000) (.inr rfl))
    obtain ⟨v, hv, ⟨t1, ht1⟩, t2, ht2⟩ := two_runs ha ha2
    have es := inp_split hlt
    have e20 := e2
    have hR : Rch (rows src) (inputText (ba a ++ [1000])) start 0 [] ((hd9 ++ text (bl 444 0 a)) ++ (yy ++ fin1)) := by rw [← es, ← inp1]; exact .st
    rw [inp1, es] at e
    rw [inp2, es] at e2
    rcases splitS cut hok (yy ++ fin1) n start [] _ T hR (by decide) (by decide) e with ⟨o, k, x, d1, d2, d3, d4, d5, d6⟩ | ⟨o, T', m, g1, g2, g3⟩
    · refine absurd ⟨o, k, x, d1, d2, ?_, d4, d5, d6, d3⟩ hne
      obtain ⟨_, A1, _, a1⟩ := d3 _ _ _ e
      obtain ⟨_, A2, _, a2⟩ := d3 _ _ _ e2
      rcases o with _ | ⟨x1, _ | ⟨x2, o⟩⟩
      · simp
      · simp
      · exfalso
        rw [ht1] at a1; rw [ht2] at a2
        simp at a1 a2
        rw [← a1.2.1] at a2; exact absurd a2.2.1 (by decide)
    · obtain ⟨w, hw1, hw2⟩ := we_of g3
      by_cases ho2 : 2 ≤ o.length
      · right
        have split : ∀ f, (hd9 ++ text (ba a)) ++ f = pA (a % NA) ++ (tB (a / NA) ++ (yy ++ f)) := by
          intro f; rw [es, text_ab]; simp [pA]
        obtain ⟨o2, T2', m2, k1, k2, _⟩ := splitB cut hok _ _ _ _ _ (by decide) e20
        rw [← es, ← inp1] at g1
        have q1 := toS _ _ _ g1
        have q2 := toS _ _ _ k1
        rw [inp1, split] at q1
        rw [inp2, split] at q2
        refine ⟨m, o, T', v, q1, ho2, ⟨w, hw1, hw2⟩, ?_, m2, o2, q2, ?_⟩
        · rw [← g2, hv, ba_split hlt, text_ab]; simp [F1]
        · intro h2
          rw [ht2] at k2
          rcases o2 with _ | ⟨y1, _ | ⟨y2, o2⟩⟩
          · simp at h2
          · simp at h2
          · simp at k2; exact ⟨o2, by rw [← k2.1, ← k2.2.1]⟩
      · left
        have : ∃ b, o = ob b := by
          rcases o with _ | ⟨x1, _ | ⟨x2, o⟩⟩
          · exact ⟨true, rfl⟩
          · refine ⟨false, ?_⟩
            rw [g2] at ht1; simp at ht1; rw [ht1.1]; rfl
          · simp at ho2
        obtain ⟨b, hb⟩ := this
        subst hb
        exact ⟨(v, b, w), ⟨trivial, trivial, hw1⟩, T', hw2, by rw [← g2]; exact hv⟩
  have c2 : Card (fun x => x < 6^444 ∧ ∃ c, VS src c ∧ RS src x c) nS :=
    (show Card (VS src) nS from card_bool.prod (card_bool.prod (card_wv hc))).rel (R := RS src) (fun x hx => hx.2) (by
      rintro x y c hx hy ⟨T, h1, h2⟩ ⟨T', h1', h2'⟩
      have := we_det h1 h1'; subst this
      rw [h2] at h2'
      have := text_inj2 _ _ (fun x hx => (ba_mem hx).2.2) (fun x hx => (ba_mem hx).2.2) (List.append_cancel_right h2')
      have hp : (6:Nat)^444 ≤ 6^450 := Nat.pow_le_pow_right (by decide) (by decide)
      exact bl_inj 450 0 x y (Nat.lt_of_lt_of_le hx.1 hp) (Nat.lt_of_lt_of_le hy.1 hp) this)
  have c34 := one_card (V := WV (rows src)) (E := WE (rows src)) ho hc' (card_wv hc) (fun _ _ _ => we_det)
  exact Card.union (A := fun x => ∃ c, VS src c ∧ RS src x c) (B := fun x => OneS (src.map ph) (WV (rows src)) (WE (rows src)) (x % NA) (x / NA))
    (c2.sub fun x hx => ⟨hx.1.1, hx.2⟩) (c34.sub fun x hx => ⟨hx.1.1, hx.2⟩) (fun x hx => tot x hx)

set_option exponentiation.threshold 2000 in
theorem numEarly : nS + (nX * 6^219 + 6^225 * nK nW) < 6^444 := by decide +kernel

/-- **모든 풀이는 `상` 을 일찍 만난다.** ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 과 산술만 쓰는 한글 2^20 자 이하의 코드이면 된다. -/
theorem early_sel {A} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay A (fetch (rows src) k)) :
    ∃ a, a < 6^444 ∧ Early src a := by
  classical
  apply Classical.byContradiction
  intro hno
  have cd : Card (fun a : Nat => a < 6^444) (nS + (nX * NB + NA * nK nW)) :=
    (late_card h hc hok).sub fun a ha => ⟨ha, fun he => hno ⟨a, ha, he⟩⟩
  have := cd.len (List.range (6^444)) List.nodup_range (fun a ha => List.mem_range.1 ha)
  rw [List.length_range] at this
  exact absurd numEarly (Nat.not_lt.2 this)

end Aheui
