import NoRoom
/-! # 맨 앞의 둘만 볼 수 있으면 음수를 한 줄 찍을 때마다 글자를 하나 버려야 한다
  음수 한 줄에는 서로 다른 글자가 셋(`-`, 숫자, 줄바꿈) 있다. 큐의 맨 앞의 두 값으로는 둘까지만 찍을 수 있으므로, `파` 로 하나를 붙들고 있어도 한 줄마다 글자가 하나씩 준다(`Win`).
  뒤쪽은 `상` 을 지난 다음에 넣을 입력을 고르는 부분이다(`cut_in`, `use_in`). `Hold.lean` 이 쓴다. -/
namespace Aheui
open Wall

/-- 앞에서부터 a, b 만으로 찍을 수 있는 데까지 지운다. -/
def cutP (a b : Int) : List Char → List Char
  | [] => []
  | c :: r => if c = chr a ∨ c = chr b then cutP a b r else c :: r
theorem cutP_suf (a b) : ∀ T, cutP a b T <:+ T
  | [] => List.suffix_rfl
  | c :: r => by
    unfold cutP; split
    · exact (cutP_suf a b r).trans (List.suffix_cons ..)
    · exact List.suffix_rfl
theorem cutP_mono (a b) {S T : List Char} (h : S <:+ T) : cutP a b S <:+ cutP a b T := by
  obtain ⟨u, rfl⟩ := h
  induction u with
  | nil => exact List.suffix_rfl
  | cons c u ih =>
    rw [List.cons_append]
    conv => rhs; unfold cutP
    split
    · exact ih
    · exact (cutP_suf a b S).trans ((List.suffix_append u S).trans (List.suffix_cons ..))
theorem cutP_comm (a b T) : cutP a b T = cutP b a T := by
  induction T with
  | nil => rfl
  | cons c r ih => unfold cutP; rw [ih]; simp only [or_comm]

/-- 마지막까지 남아 있어야 할 것. 뒤쪽에 있으면 전체에도 있다. -/
class Base where
  P : List Char → Prop
  up : ∀ {S T}, S <:+ T → P S → P T
section
variable [Base]
/-- 어떤 두 값씩으로 m 번 끊어 찍어도 있어야 할 것이 남는다. -/
def Nd : Nat → List Char → Prop
  | 0, T => Base.P T
  | m+1, T => ∀ a b, Nd m (cutP a b T)
theorem Nd.mono : ∀ {m S T}, S <:+ T → Nd m S → Nd m T
  | 0, _, _, h, n => Base.up h n
  | _+1, _, _, h, n => fun a b => Nd.mono (cutP_mono a b h) (n a b)
theorem Nd.down : ∀ {m T}, Nd (m+1) T → Nd m T := fun h => (h 0 0).mono (cutP_suf 0 0 _)
theorem Nd.zero : ∀ {m T}, Nd m T → Nd 0 T
  | 0, _, h => h
  | _+1, _, h => h.down.zero
theorem Nd.le {a b T} (h : a ≤ b) (n : Nd b T) : Nd a T := by
  induction h with
  | refl => exact n
  | step _ ih => exact ih n.down

/-- `자` 의 결과가 아닌 값인가 -/
def ltr (v : Int) : Bool := decide (v ≠ 0 ∧ v ≠ 1)
/-- 글자의 수 -/
def nl' (X : List Int) : Nat := (X.filter ltr).length
/-- 맨 앞의 두 글자로 찍을 수 있는 것을 다 찍어도 넉넉히 남는다. -/
def Win (X : List Int) (T : List Char) : Prop :=
  match X.filter ltr with
  | a :: b :: r => Nd r.length (cutP a b T)
  | _ => Nd 0 T
theorem Win.zero {X T} (h : Win X T) : Nd 0 T := by
  unfold Win at h; split at h
  · exact h.zero.mono (cutP_suf ..)
  · exact h
theorem win_of {X T} (h : Nd (nl' X - 1) T) : Win X T := by
  unfold Win; unfold nl' at h
  split
  · rename_i e; rw [e] at h; simp only [List.length_cons, Nat.add_sub_cancel] at h; exact h _ _
  · exact h.zero

theorem win_pop {a X T} (h : Win (a :: X) T) : Win X T := by
  by_cases ha : ltr a = true
  · unfold Win at h; rw [List.filter_cons_of_pos ha] at h
    apply win_of
    unfold nl'
    generalize X.filter ltr = F at h
    rcases F with _ | ⟨b, r⟩
    · exact h
    · exact Nd.mono (cutP_suf ..) h
  · unfold Win at h ⊢; rwa [List.filter_cons_of_neg ha] at h
theorem win_pr {a X T} (ha : ltr a = true) (hX : X.filter ltr ≠ []) (h : Win (a :: X) (chr a :: T)) : Win (a :: X) T := by
  unfold Win at h ⊢; rw [List.filter_cons_of_pos ha] at h ⊢
  generalize X.filter ltr = F at h hX
  rcases F with _ | ⟨b, r⟩
  · exact absurd rfl hX
  · simp only at h ⊢; unfold cutP at h; rwa [if_pos (.inl rfl)] at h
theorem win_sw {a b X T} (h : Win (a :: b :: X) T) : Win (b :: a :: X) T := by
  by_cases ha : ltr a = true <;> by_cases hb : ltr b = true
  · unfold Win at h ⊢; simp only [List.filter_cons, ha, hb, if_true] at h ⊢; rwa [cutP_comm]
  all_goals unfold Win at h ⊢; simp only [List.filter_cons, ha, hb, if_true] at h ⊢; exact h
theorem win_eq {X X' T} (e : X'.filter ltr = X.filter ltr) (h : Win X T) : Win X' T := by unfold Win at h ⊢; rwa [e]

end

def cds (i : List Char) : List Int := i.map fun c => (c.toNat : Int)

variable {w : Int → Int} {g : List (List Char)}

/-! ### 입력 -/

theorem insS_perm (x : Int) : ∀ l, (insertSorted x l).Perm (x :: l)
  | [] => .refl _
  | y :: l => by
    unfold insertSorted; split
    · exact .refl _
    · exact ((insS_perm x l).cons y).trans (.swap ..)
theorem srt_perm : ∀ l : List Int, (sort l).Perm l
  | [] => .refl _
  | x :: l => (insS_perm x (sort l)).trans ((srt_perm l).cons x)
theorem insS_pw (x : Int) : ∀ l, l.Pairwise (· ≤ ·) → (insertSorted x l).Pairwise (· ≤ ·)
  | [], _ => by simp [insertSorted]
  | y :: l, h => by
    have h1 := List.pairwise_cons.1 h
    unfold insertSorted; split
    · rename_i hx
      exact List.pairwise_cons.2 ⟨fun z hz => by
        rcases List.mem_cons.1 hz with e | e
        · omega
        · have := h1.1 z e; omega, h⟩
    · rename_i hx
      exact List.pairwise_cons.2 ⟨fun z hz => by
        rcases List.mem_cons.1 ((insS_perm x l).mem_iff.1 hz) with e | e
        · omega
        · exact h1.1 z e, insS_pw x l h1.2⟩
theorem srt_pw : ∀ l : List Int, (sort l).Pairwise (· ≤ ·)
  | [] => .nil
  | x :: l => insS_pw x _ (srt_pw l)

/-- a, b 와 다른 글자를 지나면 멈춘다. -/
theorem cutP_stop {a b : Int} {c : Char} (h1 : c ≠ chr a) (h2 : c ≠ chr b) (T) : ∀ u, c ∈ u → T <:+ cutP a b (u ++ T)
  | [], h => by cases h
  | d :: u, h => by
    rw [List.cons_append]; unfold cutP; split
    · rename_i hd
      rcases List.mem_cons.1 h with e | e
      · subst e; exact absurd hd (by simp [h1, h2])
      · exact cutP_stop h1 h2 T u e
    · exact (List.suffix_append u T).trans (List.suffix_cons ..)
theorem neg_line : ∀ n : Nat, n < 1001 → 0 < n → ∃ d r, showInt (-(n : Int)) = '-' :: d :: r ∧ d ≠ '-' ∧ d ≠ '\n' := by
  have : ∀ n : Nat, n < 1001 → 0 < n → (showInt (-(n : Int))).take 1 = ['-'] ∧ 2 ≤ (showInt (-(n : Int))).length ∧ ((showInt (-(n : Int))).drop 1).take 1 ≠ ['-'] ∧ ((showInt (-(n : Int))).drop 1).take 1 ≠ ['\n'] := by decide +kernel
  intro n h h'
  obtain ⟨a, b, c, d⟩ := this n h h'
  generalize showInt (-(n : Int)) = l at a b c d
  rcases l with _ | ⟨x, _ | ⟨z, l⟩⟩
  · simp at b
  · simp at b
  · simp at a c d; exact ⟨z, l, by rw [a], c, d⟩
theorem neg_cut {x : Int} (h : -1000 ≤ x) (h0 : x < 0) (a b T) : T <:+ cutP a b (showInt x ++ ['\n'] ++ T) := by
  obtain ⟨d, r, e, h1, h2⟩ := neg_line x.natAbs (by omega) (by omega)
  rw [show -(x.natAbs : Int) = x by omega] at e
  rw [e]
  by_cases p : '-' = chr a ∨ '-' = chr b
  · by_cases q : d = chr a ∨ d = chr b
    · refine cutP_stop (c := '\n') (fun h => ?_) (fun h => ?_) T _ (by simp)
      · rw [h] at h2
        rcases p with p | p
        · exact absurd (p.trans h.symm) (by decide)
        · rcases q with q | q
          · exact h2 q
          · exact h1 (q.trans p.symm)
      · rw [h] at h2
        rcases p with p | p
        · rcases q with q | q
          · exact h1 (q.trans p.symm)
          · exact h2 q
        · exact absurd (p.trans h.symm) (by decide)
    · exact cutP_stop (c := d) (fun h => q (.inl h)) (fun h => q (.inr h)) T _ (by simp)
  · exact cutP_stop (c := '-') (fun h => p (.inl h)) (fun h => p (.inr h)) T _ (by simp)

def neg (v : Int) : Bool := decide (v < 0)
/-- 차례대로 놓인 수들에 음수가 여럿 있고, 음수가 아닌 M 이 모두 있으면 넉넉하다. hb 는 M 만으로 마지막 조건이 나온다는 뜻이다. -/
theorem nd_text [Base] {M : List Int} (hM : M ≠ [] ∧ ∀ v ∈ M, 0 ≤ v) (hb : ∀ {v} L T, L.Pairwise (· ≤ ·) → (∀ x ∈ M, x ∈ L) → T ++ nlv v = text L → Base.P T) {v : Bool} :
    ∀ (L : List Int) T, T ++ nlv v = text L → L.Pairwise (· ≤ ·) → (∀ x ∈ L, -1000 ≤ x) → (∀ x ∈ M, x ∈ L) → Nd (L.countP neg) T
  | [], T, e, hp, _, h => hb [] T hp h e
  | x :: L, T, e, hp, hr, hm => by
    have hp' := List.pairwise_cons.1 hp
    by_cases hx : x < 0
    · have hm' : ∀ y ∈ M, y ∈ L := fun y hy => by
        rcases List.mem_cons.1 (hm y hy) with h | h
        · have := hM.2 y hy; omega
        · exact h
      obtain ⟨T', rfl, e'⟩ : ∃ T', T = showInt x ++ ['\n'] ++ T' ∧ T' ++ nlv v = text L := by
        have e1 : T ++ nlv v = (showInt x ++ ['\n']) ++ text L := by rw [e]; simp [text]
        rcases List.append_eq_append_iff.1 e1 with ⟨m, m1, m2⟩ | ⟨m, m1, m2⟩
        · have l1 := congrArg List.length m2
          have l2 := nlv_len v
          have l3 : 2 ≤ (text L).length := by
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hM.1
            obtain ⟨p, q, rfl⟩ := List.append_of_mem (hm' y hy)
            obtain ⟨c, r, hc⟩ := show_cons y
            simp [text, hc]; omega
          simp only [List.length_append] at l1; omega
        · exact ⟨m, m1, m2.symm⟩
      rw [List.countP_cons_of_pos (by simpa [neg] using hx)]
      exact fun a b => (nd_text hM hb L T' e' hp'.2 (fun y hy => hr y (by simp [hy])) hm').mono (neg_cut (hr x (by simp)) hx a b T')
    · have : (x :: L).countP neg = 0 := List.countP_eq_zero.2 fun y hy => by
        unfold neg; rw [decide_eq_true_eq]
        rcases List.mem_cons.1 hy with h | h
        · omega
        · have := hp'.1 y h; omega
      rw [this]
      exact hb _ T hp hm e

def zz (e : Bool) : Int := if e then -1000 else 100
/-- `상` 뒤에 넣을 수. M 을 먼저 넣고 나머지를 pd 로 채운다. -/
structure Pad (M pd : List Int) : Prop where
  lm : 1 ≤ M.length ∧ M.length ≤ 3
  lp : 899 ≤ pd.length
  hd : ∃ z Q, pd = z :: Q ∧ z ≤ -700
  ng : (pd.take 10).countP neg = 10
  rg : ∀ v ∈ pd, -918 ≤ v ∧ v ≤ 1000 ∧ v ≠ 100
  nd : pd.Nodup
  nm : M.Nodup
  rm : ∀ v ∈ M, 0 ≤ v ∧ v ≤ 99 ∧ v ∉ pd

variable {A M pd : List Int} {e : Bool}
def xs6 (M pd A : List Int) (e : Bool) : List Int := A ++ (M ++ (pd.take (900 - M.length - A.length) ++ [zz e]))
theorem xs6_mem {v} (h : v ∈ xs6 M pd A e) : v ∈ A ∨ v ∈ M ∨ v ∈ pd ∨ v = zz e := by
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  rcases List.mem_append.1 h with h | h
  · exact .inr (.inl h)
  rcases List.mem_append.1 h with h | h
  · exact .inr (.inr (.inl (List.mem_of_mem_take h)))
  · exact .inr (.inr (.inr (List.mem_singleton.1 h)))
theorem xs6_len (P : Pad M pd) (h : Pre A) : (xs6 M pd A e).length = 901 := by
  have := h.len; have := P.lp; have := P.lm; unfold xs6; simp; omega
theorem xs6_valid (P : Pad M pd) (h : Pre A) : Valid (xs6 M pd A e) := by
  have hz : zz e = -1000 ∨ zz e = 100 := by cases e <;> simp [zz]
  refine ⟨by rw [xs6_len P h]; omega, by rw [xs6_len P h]; omega, fun v hv => ?_, ?_⟩
  · rcases xs6_mem hv with q | q | q | q
    · have := h.rng v q; omega
    · have := P.rm v q; omega
    · have := P.rg v q; omega
    · omega
  · have tail : ∀ b ∈ pd.take (900 - M.length - A.length) ++ [zz e], b ∈ pd ∨ b = zz e := fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · exact .inl (List.mem_of_mem_take hb)
      · exact .inr (List.mem_singleton.1 hb)
    refine List.nodup_append.2 ⟨h.nd, List.nodup_append.2 ⟨P.nm, List.nodup_append.2 ⟨P.nd.sublist (List.take_sublist _ _), by simp, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
    · have := P.rg a (List.mem_of_mem_take ha); have := List.mem_singleton.1 hb; omega
    · have h1 := P.rm a ha
      rcases tail b hb with q | q
      · exact h1.2.2 (e ▸ q)
      · omega
    · have h1 := h.rng a ha
      rcases List.mem_append.1 hb with hb | hb
      · have := P.rm b hb; omega
      · rcases tail b hb with q | q
        · have := P.rg b q; omega
        · rename_i hh; rcases hz with r | r
          · have : a = -1000 := by rw [e, q, r]
            omega
          · have : a = 100 := by rw [e, q, r]
            omega
theorem xs6_inp (P : Pad M pd) (h : Pre A) {c rl : List Char} (hc : c ++ rl = hd9 ++ text A) :
    inputText (xs6 M pd A e) = c ++ (rl ++ (text M ++ (text (pd.take (900 - M.length - A.length)) ++ text [zz e]))) := by
  have s : showNat 901 = ['9', '0', '1'] := by decide
  unfold inputText; rw [xs6_len P h, s, ← List.append_assoc c, hc]
  unfold xs6; rw [text_app, text_app, text_app]; simp [hd9]

theorem chr_big : ∀ n : Nat, n < 1001 → (∀ c ∈ showInt (n : Int), 10 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ ∀ c ∈ showInt (-(n : Int)), 10 ≤ c.toNat ∧ c.toNat ≤ 57 := by decide +kernel
theorem text_rng {L : List Int} (h : ∀ v ∈ L, -1000 ≤ v ∧ v ≤ 1000) : ∀ c ∈ text L, 10 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  intro c hc
  obtain ⟨v, hv, hc⟩ := List.mem_flatMap.1 hc
  rcases List.mem_append.1 hc with hc | hc
  · have r := h v hv
    have k := chr_big v.natAbs (by omega)
    by_cases h0 : 0 ≤ v
    · rw [show (v.natAbs : Int) = v by omega] at k; exact k.1 c hc
    · rw [show -(v.natAbs : Int) = v by omega] at k; exact k.2 c hc
  · rw [List.mem_singleton.1 hc]; decide
theorem text_big {L : List Int} (h : ∀ v ∈ L, -1000 ≤ v ∧ v ≤ 1000) : ∀ c ∈ text L, c ≠ chr 0 ∧ c ≠ chr 1 := by
  intro c hc
  have := (text_rng h c hc).1
  exact ⟨fun h => by rw [h] at this; exact absurd this (by decide), fun h => by rw [h] at this; exact absurd this (by decide)⟩

variable {src : List Char}
/-- 모든 풀이는 처음 20개의 수 안에서 `상` 을 만난다. 그때 읽던 줄은 다섯 글자까지 남아 있다. -/
theorem cut_in {B} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okw B (fetch (rows src) k)) :
    ∃ A rl c o k, Pre A ∧ c ++ rl = hd9 ++ text A ∧ rl.length ≤ 5 ∧ (∀ x ∈ rl, x.toNat ≤ 57) ∧ Cuts (rows src) c o k 21 [] := by
  obtain ⟨a, c, o, k, r, _, hcr, _, _, hcut⟩ := near_selw h hc hok
  have hv : ∀ v ∈ bl 20 0 a, -999 ≤ v ∧ v ≤ -919 := fun v hv => by
    have a1 := (bl_mem 20 0 a (by omega) v hv).1; have b := bl_up 20 0 a v hv
    have h0 : bs 0 = -999 := by decide
    have h1 : bs (0 + 20) = -919 := by decide
    omega
  obtain ⟨A, rl, h1, h2, h3, h4⟩ := head_cut hv hcr
  exact ⟨A, rl, c, o, k, ⟨by have := h1.length_le; rw [bl_len] at this; exact this, fun v hv' => hv v (h1.subset hv'), ((bl_pw 20 0 a (by omega)).imp fun h => by omega : (bl 20 0 a).Nodup).sublist h1.sublist⟩, h2, h3, h4, hcut⟩

/-- 그 뒤에 M 과 pd 를 넣으면, 남은 출력에는 음수가 넉넉히 있고 M 이 맨 나중에 있다. -/
theorem use_in [Base] {B rl c o k} (h : Solves wrap64 src) (hokw : ∀ k, Okw B (fetch (rows src) k)) (pA : Pre A) (h2 : c ++ rl = hd9 ++ text A) (hcut : Cuts (rows src) c o k 21 [])
    (P : Pad M pd) (hb : ∀ {v} L T, L.Pairwise (· ≤ ·) → (∀ x ∈ M, x ∈ L) → T ++ nlv v = text L → Base.P T) :
    ∃ n T, veval wrap64 (rows src) n k 21 [] (rl ++ (text M ++ (text (pd.take (900 - M.length - A.length)) ++ text [zz true]))) = some T ∧ Nd 9 T ∧ (∀ c ∈ T, c ≠ chr 0 ∧ c ≠ chr 1) ∧ ∃ v, (o ++ T) ++ nlv v = text (sort (xs6 M pd A true)) := by
  have R : ∀ e, ∃ n T v x L, veval wrap64 (rows src) n k 21 [] (rl ++ (text M ++ (text (pd.take (900 - M.length - A.length)) ++ text [zz e]))) = some T ∧
      (o ++ T) ++ nlv v = text (x :: L) ∧ sort (xs6 M pd A e) = x :: L := fun e => by
    obtain ⟨n, T, a1, a2⟩ := solve_vevalw h hokw _ (xs6_valid (e := e) P pA)
    rw [xs6_inp P pA h2] at a1
    obtain ⟨m, T', b1, rfl⟩ := hcut _ n T a1
    obtain ⟨v, hv⟩ := acc a2
    rcases hs : sort (xs6 M pd A e) with _ | ⟨x, L⟩
    · have := (srt_perm (xs6 M pd A e)).length_eq; rw [hs, xs6_len P pA] at this; cases this
    · exact ⟨m, T', v, x, L, b1, by rw [hv, hs], rfl⟩
  -- 정렬한 줄의 성질
  have S : ∀ {e x L}, sort (xs6 M pd A e) = x :: L → (x :: L).Pairwise (· ≤ ·) ∧ (∀ v, v ∈ x :: L ↔ v ∈ xs6 M pd A e) ∧ x ≤ -700 := fun {e x L} hs => by
    have p1 := srt_pw (xs6 M pd A e); have p2 := srt_perm (xs6 M pd A e); rw [hs] at p1 p2
    refine ⟨p1, fun v => p2.mem_iff, ?_⟩
    obtain ⟨z, Q, hP, hz⟩ := P.hd
    have : z ∈ x :: L := p2.mem_iff.2 (by
      have hl := pA.len; have := P.lm
      unfold xs6; rw [hP, show 900 - M.length - A.length = (899 - M.length - A.length) + 1 by omega, List.take_succ_cons]; simp)
    rcases List.mem_cons.1 this with q | q
    · omega
    · have := (List.pairwise_cons.1 p1).1 _ q; omega
  have ho : o.length ≤ 1 := by
    obtain ⟨_, T, v, x, L, _, b1, b2⟩ := R true
    obtain ⟨_, T', v', x', L', _, d1, d2⟩ := R false
    obtain ⟨q1, q2, q3⟩ := S b2
    obtain ⟨r1, r2, r3⟩ := S d2
    have hx : x = -1000 := by
      have m1 : (-1000 : Int) ∈ x :: L := (q2 _).2 (by simp [xs6, zz])
      have m2 := (xs6_valid (e := true) P pA).2.2.1 x ((q2 x).1 (by simp))
      rcases List.mem_cons.1 m1 with q | q
      · exact q.symm
      · have := (List.pairwise_cons.1 q1).1 _ q; omega
    have hx' : -999 ≤ x' := by
      rcases xs6_mem ((r2 x').1 (by simp)) with q | q | q | q
      · exact (pA.rng _ q).1
      · have := (P.rm _ q).1; omega
      · have := (P.rg _ q).1; omega
      · simp [zz] at q; omega
    subst hx
    obtain ⟨d, r, z1, z2, z3⟩ := neg_two x'.natAbs (by omega) (by omega)
    rw [show -(x'.natAbs : Int) = x' by omega] at z1
    have t1 : text (-1000 :: L) = '-' :: '1' :: ('0' :: '0' :: '0' :: '\n' :: text L) := by
      simp [text, show showInt (-1000) = ['-','1','0','0','0'] by decide]
    have t2 : text (x' :: L') = '-' :: d :: (r ++ ('\n' :: text L')) := by simp [text, z1]
    rw [t1] at b1; rw [t2] at d1
    obtain ⟨y1, y2⟩ := cut_two b1 (by simp)
    obtain ⟨w1, w2⟩ := cut_two d1 (by simp; omega)
    rcases o with _ | ⟨u, _ | ⟨z, o⟩⟩
    · simp
    · simp
    · simp only [List.cons_append, List.cons.injEq] at y2 w2; exact absurd (w2.2.1.symm.trans y2.2.1) z2
  obtain ⟨n, T, v, x, L, b0, b1, b2⟩ := R true
  obtain ⟨q1, q2, q3⟩ := S b2
  have vx := (xs6_valid (e := true) P pA).2.2.1
  have hcnt : 10 ≤ (x :: L).countP neg := by
    have p := srt_perm (xs6 M pd A true); rw [b2] at p
    rw [p.countP_eq, ← P.ng]
    refine List.Sublist.countP_le ?_
    have : (pd.take 10).Sublist (pd.take (900 - M.length - A.length)) := (List.take_prefix_take_left (by have := pA.len; have := P.lm; omega)).sublist
    exact this.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)))
  have hN := nd_text (v := v) ⟨by have := P.lm; intro e; rw [e] at this; simp at this, fun v hv => (P.rm v hv).1⟩ hb (x :: L) (o ++ T) b1 q1 (fun y hy => (vx y ((q2 y).1 hy)).1) fun y hy => (q2 _).2 (by simp [xs6, hy])
  refine ⟨n, T, b0, ?_, fun c hc => ?_, v, by rw [b1, b2]⟩
  -- 한 글자를 덜어도 넉넉하다
  · have hN := hN.le hcnt
    rcases o with _ | ⟨u, _ | ⟨z, o⟩⟩
    · exact hN.down
    · refine (hN (u.toNat) 0).mono ?_
      have : u = chr (u.toNat : Int) := by
        unfold chr; rw [if_pos ⟨by omega, by simpa using u.valid⟩]; simp
      show cutP _ _ (u :: T) <:+ T
      unfold cutP; rw [if_pos (.inl this)]; exact cutP_suf ..
    · simp at ho
  · refine text_big (L := x :: L) (fun y hy => vx y ((q2 y).1 hy)) c ?_
    rw [← b1]; exact List.mem_append_left _ (List.mem_append_right _ hc)

theorem pads_nd {p : Int → Bool} : ((((List.range 917).map fun n : Nat => (n : Int) - 917) ++ (List.range 1000).map fun n : Nat => (n : Int)).filter p).Nodup := by
  refine List.Nodup.sublist List.filter_sublist ?_
  refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
  · unfold List.Nodup; rw [List.pairwise_map]
    exact List.Pairwise.imp (by intro a b h e; omega) (List.nodup_range (n := 917))
  · unfold List.Nodup; rw [List.pairwise_map]
    exact List.Pairwise.imp (by intro a b h e; omega) (List.nodup_range (n := 1000))
  · intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
    have := List.mem_range.1 hx; omega
end Aheui
