import Near
import Blind
/-! # 산술이 `타` 뿐이고 갈림길의 깊이가 2 이하이면 풀이가 없다
  입력은 `near_sel` 이 고른 앞의 20묶음, 고를 수 있는 60묶음, 독립인 묶음 다섯(`blk`), 채움 수의 차례이다. 모두 901개이다.
  앞의 80묶음은 -680 이하이고 처음 수가 -999..-996 이다. 그래서 답은 -1000 이 있으면 `-1`, 없으면 `-9` 로 시작한다.
  고를 수 있는 60묶음은 값이 모자라지 않는 것(`Fat`)으로 고른다. 모자라는 것은 세어 보면 적다(`thin_few`). -/
namespace Aheui
open Blind (Goal Runs Fats)

/-! ### 입력 -/

/-- 어느 묶음에도 없고 앞의 80묶음과도 겹치지 않는 수 726개 -/
def fil : List Int := (((List.range 1679).map fun n : Nat => if n < 1000 then (n : Int) else 999 - (n : Int)).filter fun v => decide (kap v = 5)).take 726
theorem fil_ok : fil.length = 726 ∧ (∀ v ∈ fil, kap v = 5 ∧ -679 ≤ v ∧ v ≤ 999) ∧ (text fil).length ≤ 4000 := by decide +kernel
theorem fil_nd : fil.Nodup := by
  unfold fil; refine List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist List.filter_sublist ?_)
  unfold List.Nodup; rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (List.nodup_range (n := 1679))
  intro a b h e
  split at e <;> split at e <;> omega

variable {σ : Asg} {X : Nat}
def xsR (X : Nat) (σ : Asg) : List Int := bl 80 0 X ++ (blk σ ++ fil)

/-- 묶음 γ 에 들어가는 것이 갖추는 성질 -/
def InG (γ : Nat) (t : List Int) : Prop := (∀ v ∈ t, kap v = γ ∧ -599 ≤ v ∧ v ≤ 599 ∨ v = -1000) ∧ t.Nodup ∧ t.length = 3
theorem tw_in {γ t} (h : γ < 5) (ht : t ∈ tw γ) : InG γ t := by
  obtain ⟨_, _, a, b, c⟩ := tw_ok γ h t ht; exact ⟨fun v hv => .inl (a v hv), b, c⟩
theorem big_in {γ} (h : γ < 5) : InG γ (big1 γ) := by
  obtain ⟨_, _, a, b, c, d⟩ := big1_ok γ h
  refine ⟨fun v hv => ?_, c, d⟩
  rw [a] at hv
  rcases List.mem_cons.1 hv with h | h
  · exact .inr h
  · exact .inl (b v h)
/-- 묶음 다섯이 모두 고른 것이고, -1000 은 많아야 한 묶음에 있다. -/
theorem famA_in (h : PickA (fun _ => none) σ) : (∀ γ < 5, InG γ (σ γ)) ∧ ∀ γ < 5, ∀ γ' < 5, γ ≠ γ' → -1000 ∈ σ γ → -1000 ∉ σ γ' := by
  have no : ∀ {σ γ}, Picks (fun _ => none) σ → γ < 5 → (-1000 : Int) ∉ σ γ := fun h hγ hm => by
    have := ((tw_ok _ hγ _ (h _ hγ).1).2.2.1 _ hm).2.1; omega
  rcases h with h | ⟨σ0, γ, h, h2, _, rfl⟩
  · exact ⟨fun γ hγ => tw_in hγ (h γ hγ).1, fun γ hγ _ _ _ hm => absurd hm (no h hγ)⟩
  · refine ⟨fun γ' hγ' => ?_, fun a ha b hb hab hm hm' => ?_⟩
    · by_cases e : γ' = γ
      · subst e; rw [put_at]; exact big_in hγ'
      · rw [put_ne e]; exact tw_in hγ' (h γ' hγ').1
    · by_cases e : a = γ
      · rw [put_ne (fun e' => hab (e.trans e'.symm))] at hm'; exact no h hb hm'
      · rw [put_ne e] at hm; exact no h ha hm

theorem blk_mem {v} : v ∈ blk σ ↔ ∃ γ < 5, v ∈ σ γ := by
  unfold blk; simp only [List.mem_append]
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · exact ⟨4, by omega, h⟩
  · rintro ⟨γ, h1, h⟩
    have : γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ γ = 3 ∨ γ = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [h]
theorem blk_nd (h : PickA (fun _ => none) σ) : (blk σ).Nodup := by
  obtain ⟨h1, h2⟩ := famA_in h
  have dj : ∀ {γ γ'}, γ < 5 → γ' < 5 → γ ≠ γ' → ∀ a ∈ σ γ, ∀ b ∈ σ γ', a ≠ b := fun hγ hγ' hn a ha b hb e => by
    subst e
    rcases (h1 _ hγ).1 a ha with h | h
    · rcases (h1 _ hγ').1 a hb with h' | h'
      · exact hn (h.1.symm.trans h'.1)
      · omega
    · subst h; exact h2 _ hγ _ hγ' hn ha hb
  have nd : ∀ {γ}, γ < 5 → (σ γ).Nodup := fun h => (h1 _ h).2.1
  unfold blk
  simp only [List.nodup_append, List.mem_append]
  refine ⟨nd (by omega), ⟨nd (by omega), ⟨nd (by omega), ⟨nd (by omega), nd (by omega), ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact dj (by omega) (by omega) (by decide)
  · rintro a ha b (hb | hb) <;> exact dj (by omega) (by omega) (by decide) a ha b hb
  · rintro a ha b (hb | hb | hb) <;> exact dj (by omega) (by omega) (by decide) a ha b hb
  · rintro a ha b (hb | hb | hb | hb) <;> exact dj (by omega) (by omega) (by decide) a ha b hb
theorem xsR_len (h : PickA (fun _ => none) σ) : (xsR X σ).length = 901 := by
  have h1 := (famA_in h).1
  have l := fun γ (hγ : γ < 5) => (h1 γ hγ).2.2
  simp only [xsR, blk, List.length_append, bl_len, l 0 (by omega), l 1 (by omega), l 2 (by omega), l 3 (by omega), l 4 (by omega), fil_ok.1]
theorem bl_up : ∀ n i a, ∀ x ∈ bl n i a, x < bs (i + n) := by
  intro n; induction n with
  | zero => intro i a x h; cases h
  | succ n ih =>
    intro i a x hx
    have hp := pq_r (a % 6)
    have mono : ∀ j, bs (i + 1) ≤ bs (i + 1 + j) := by
      intro j; induction j with
      | zero => exact Int.le_refl _
      | succ j ih => have := bs_lt (i+1+j); rw [show i+1+(j+1) = i+1+j+1 by omega]; omega
    have h2 := bs_lt i; have h3 := mono n
    rw [show i + (n+1) = i + 1 + n by omega]
    simp only [bl, List.mem_cons] at hx
    rcases hx with e | e | e
    · omega
    · omega
    · exact ih _ _ x e


theorem fr_rng {v} (h : v ∈ bl 80 0 X) : -999 ≤ v ∧ v ≤ -680 := by
  have a := (bl_mem 80 0 X (by omega) v h).1; have b := bl_up 80 0 X v h
  have h0 : bs 0 = -999 := by decide
  have h1 : bs (0 + 80) = -679 := by decide
  omega
theorem bk_rng (h : PickA (fun _ => none) σ) {v} (hv : v ∈ blk σ ++ fil) : -679 ≤ v ∧ v ≤ 999 ∨ v = -1000 := by
  rcases List.mem_append.1 hv with q | q
  · obtain ⟨γ, hγ, q⟩ := blk_mem.1 q
    rcases ((famA_in h).1 γ hγ).1 v q with q | q
    · exact .inl (by omega)
    · exact .inr q
  · exact .inl (fil_ok.2.1 v q).2
theorem xsR_valid (h : PickA (fun _ => none) σ) : Valid (xsR X σ) := by
  refine ⟨by rw [xsR_len h]; omega, by rw [xsR_len h]; omega, fun v hv => ?_, ?_⟩
  · rcases List.mem_append.1 hv with q | q
    · have := fr_rng q; omega
    · have := bk_rng h q; omega
  · unfold xsR
    rw [List.nodup_append, List.nodup_append]
    refine ⟨(bl_pw 80 0 X (by omega)).imp fun h => by omega, ⟨blk_nd h, fil_nd, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
    · subst e
      have k := fil_ok.2.1 a hb
      obtain ⟨γ, hγ, q⟩ := blk_mem.1 ha
      rcases ((famA_in h).1 γ hγ).1 a q with q | q <;> omega
    · subst e; have := fr_rng ha; have := bk_rng h hb; omega
theorem xsR_inp (h : PickA (fun _ => none) σ) (a b : Nat) : inputText (xsR (a % 6^20 + 6^20 * b) σ) = (hd9 ++ text (bl 20 0 a)) ++ (text (bl 60 20 b) ++ full (text fil) σ) := by
  have e1 : (a % 6^20 + 6^20 * b) / 6^20 = b := by omega
  have e2 : bl 20 0 (a % 6^20 + 6^20 * b) = bl 20 0 a := by rw [← bl_mod 20 0 (a % 6^20 + 6^20 * b), ← bl_mod 20 0 a]; congr 1; omega
  have s : showNat 901 = ['9', '0', '1'] := by decide
  unfold inputText; rw [xsR_len h, s]; unfold xsR blk full
  rw [show bl 80 0 (a % 6^20 + 6^20 * b) = _ from bl_app 20 60 0 _, e1, e2]
  simp [text_app, hd9, List.append_assoc]

/-! ### 답의 첫 두 글자 -/

theorem srt_min : ∀ (l : List Int), l ≠ [] → ∃ h r, sort l = h :: r ∧ h ∈ l ∧ ∀ x ∈ l, h ≤ x := by
  intro l; induction l with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    by_cases h0 : l = []
    · subst h0; exact ⟨a, [], rfl, by simp, by simp⟩
    · obtain ⟨h, r, e, h1, h2⟩ := ih h0
      show ∃ h' r', insertSorted a (sort l) = _ ∧ _
      rw [e]; unfold insertSorted
      by_cases ha : a ≤ h
      · rw [if_pos ha]; exact ⟨a, _, rfl, by simp, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; have := h2 x hx; omega⟩
      · rw [if_neg ha]; exact ⟨h, _, rfl, by simp [h1], fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; omega; exact h2 x hx⟩
theorem acc_min {xs T} (h : Accept xs T) (h0 : xs ≠ []) : ∃ a v r, a ∈ xs ∧ (∀ x ∈ xs, a ≤ x) ∧ T ++ nlv v = showInt a ++ '\n' :: r := by
  obtain ⟨v, hv⟩ := acc h
  obtain ⟨a, r, e, h1, h2⟩ := srt_min xs h0
  exact ⟨a, v, _, h1, h2, by rw [hv, e, text_cons']⟩
theorem hd_neg : ∀ n : Nat, n < 1000 → 899 < n → ∃ r, showInt (-(n : Int)) = '-' :: '9' :: r := by
  have : ∀ n : Nat, n < 1000 → 899 < n → (showInt (-(n : Int))).take 2 = ['-', '9'] := by decide +kernel
  intro n h h'
  have := this n h h'
  generalize showInt (-(n : Int)) = l at this
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at this ⊢; exact this
theorem nlv_len (v) : (nlv v).length ≤ 1 := by cases v <;> decide
theorem cut_two {T l : List Char} {v a b} (h : T ++ nlv v = a :: b :: l) (hl : 2 ≤ l.length) : ∃ r, T = a :: b :: r := by
  rcases T with _ | ⟨x, _ | ⟨z, T⟩⟩
  · have := congrArg List.length h; have := nlv_len v; simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
  · have := congrArg List.length h; have := nlv_len v; simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
  · simp at h; exact ⟨T, by rw [h.1, h.2.1]⟩


theorem goal_of : Goal fun σ T => Accept (xsR X σ) T := by
  obtain ⟨m0, mX, m1, m2⟩ : ∃ m0, m0 ∈ bl 80 0 X ∧ -999 ≤ m0 ∧ m0 < -900 := by
    have hp := pq_r (X % 6); have h0 : bs 0 = -999 := by decide
    exact ⟨_, List.mem_cons_self .., by omega, by omega⟩
  have mm : ∀ σ, m0 ∈ xsR X σ := fun σ => List.mem_append_left _ mX
  refine ⟨fun {σ σ' T} h h' hd a a' => ?_, fun {σ T} h a => ?_, fun {σ γ T} h h6 a => ?_⟩
  · obtain ⟨γ, hγ, hn⟩ := hd
    refine hn fun v hv => ?_
    have k := (tw_ok γ hγ _ (h γ hγ).1).2.2.1 v hv
    have := accept_mem a a' (xsR_valid (.inl h)).2.2.1 (xsR_valid (.inl h')).2.2.1 (by rw [xsR_len (.inl h), xsR_len (.inl h')]) v
      (List.mem_append_right _ (List.mem_append_left _ (blk_mem.2 ⟨γ, hγ, hv⟩)))
    rcases List.mem_append.1 this with q | q
    · have := fr_rng q; omega
    · rcases List.mem_append.1 q with q | q
      · obtain ⟨γ', h1, h2⟩ := blk_mem.1 q
        have := (tw_ok γ' h1 _ (h' γ' h1).1).2.2.1 v h2
        have : γ' = γ := this.1.symm.trans k.1
        subst this; exact h2
      · have := fil_ok.2.1 v q; omega
  · obtain ⟨a, v, r, h1, h2, h3⟩ := acc_min a (fun e => by have := mm σ; rw [e] at this; cases this)
    have h4 := h2 _ (mm σ)
    have h5 : -999 ≤ a := by
      rcases List.mem_append.1 h1 with q | q
      · exact (fr_rng q).1
      · rcases List.mem_append.1 q with q | q
        · obtain ⟨γ, hγ, q⟩ := blk_mem.1 q
          have := ((tw_ok γ hγ _ (h γ hγ).1).2.2.1 a q).2.1; omega
        · have := fil_ok.2.1 a q; omega
    obtain ⟨q, hq⟩ := hd_neg a.natAbs (by omega) (by omega)
    rw [show -(a.natAbs : Int) = a by omega] at hq
    rw [hq] at h3
    have hl : (showInt a).length = 4 := domA.len a ⟨h5, by omega⟩
    rw [hq] at hl
    exact cut_two h3 (by simp at hl ⊢; omega)
  · have hA : PickA (fun _ => none) (put σ γ (big1 γ)) := .inr ⟨σ, γ, h, h6, rfl, rfl⟩
    obtain ⟨a, v, r, h1, h2, h4⟩ := acc_min a (fun e => by have := mm (put σ γ (big1 γ)); rw [e] at this; cases this)
    have := h2 (-1000) (List.mem_append_right _ (List.mem_append_left _ (blk_mem.2 ⟨γ, h6, by rw [put_at, (big1_ok γ h6).2.2.1]; exact List.mem_cons_self ..⟩)))
    have := (xsR_valid hA).2.2.1 a h1
    rw [show a = -1000 by omega, show showInt (-1000) = ['-', '1', '0', '0', '0'] by decide] at h4
    exact cut_two h4 (by simp)

/-! ### 값이 모자라는 입력은 드물다 -/

theorem sort_ext : ∀ l l' : List Int, l.Pairwise (· < ·) → l'.Pairwise (· < ·) → (∀ v, v ∈ l ↔ v ∈ l') → l = l' := by
  intro l; induction l with
  | nil => intro l' _ _ h; cases l' with
    | nil => rfl
    | cons a l' => exact absurd ((h a).2 (List.mem_cons_self ..)) (fun h => nomatch h)
  | cons a l ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => exact absurd ((h a).1 (List.mem_cons_self ..)) (fun h => nomatch h)
    | cons b l' =>
      obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h1; obtain ⟨q1, q2⟩ := List.pairwise_cons.1 h2
      have e : a = b := by
        rcases List.mem_cons.1 ((h a).1 (List.mem_cons_self ..)) with e | e
        · exact e
        · rcases List.mem_cons.1 ((h b).2 (List.mem_cons_self ..)) with e' | e'
          · exact e'.symm
          · have := q1 a e; have := p1 b e'; omega
      subst e
      rw [ih l' p2 q2 fun v => ⟨fun hv => ?_, fun hv => ?_⟩]
      · rcases List.mem_cons.1 ((h v).1 (List.mem_cons_of_mem _ hv)) with e | e
        · have := p1 v hv; omega
        · exact e
      · rcases List.mem_cons.1 ((h v).2 (List.mem_cons_of_mem _ hv)) with e | e
        · have := q1 v hv; omega
        · exact e

variable {src : List Char}

/-- 같은 묶음에 같은 출력이 옳으면 앞의 80묶음도 같다. -/
theorem front_inj {a b b' σ σ' T} (h : Picks (fun _ => none) σ) (h' : Picks (fun _ => none) σ') (hb : b < 6^60) (hb' : b' < 6^60)
    (e : Accept (xsR (a % 6^20 + 6^20 * b) σ) T) (e' : Accept (xsR (a % 6^20 + 6^20 * b') σ') T) : b = b' := by
  have key : ∀ {X X' σ σ'}, Picks (fun _ => none) σ → Picks (fun _ => none) σ' → Accept (xsR X σ) T → Accept (xsR X' σ') T → ∀ v, v ∈ bl 80 0 X → v ∈ bl 80 0 X' := fun h h' e e' v hv => by
    have := accept_mem e e' (xsR_valid (.inl h)).2.2.1 (xsR_valid (.inl h')).2.2.1 (by rw [xsR_len (.inl h), xsR_len (.inl h')]) v (List.mem_append_left _ hv)
    rcases List.mem_append.1 this with q | q
    · exact q
    · have := bk_rng (.inl h') q; have := fr_rng hv; omega
  have p : (6:Nat)^80 = 6^20 * 6^60 := by rw [← Nat.pow_add]
  have lt : ∀ {b : Nat}, b < 6^60 → a % 6^20 + 6^20 * b < 6^80 := fun h => by rw [p]; omega
  have := bl_inj 80 0 _ _ (lt hb) (lt hb') (sort_ext _ _ (bl_pw 80 0 _ (by omega)) (bl_pw 80 0 _ (by omega)) fun v => ⟨key h h' e e' v, key h' h e' e v⟩)
  omega

/-- k 에서 빈 큐로 시작한 실행이, 묶음 다섯을 읽기 시작한 뒤 둘째 글자를 찍기 전에 값이 하나 이하가 된다. -/
def Thin (g : List (List Char)) (k : Ctl) (o r : List Char) (b : Nat) : Prop := ∃ σ p y, Picks (fun _ => none) σ ∧
  Goes g (k, 21, [], r ++ (text (bl 60 20 b) ++ full (text fil) σ)) p y ∧ (o ++ p).length ≤ 1 ∧ y.2.2.2.length ≤ (full (text fil) σ).length ∧ fetch g y.1 ≠ .nop ∧ y.2.2.1.length ≤ 1

abbrev Five := List Int × List Int × List Int × List Int × List Int
abbrev TN := Bool × Ctl × List Int × Nat × Five
def VN (src : List Char) (c : TN) : Prop := (fun _ => True) c.1 ∧ LK (rows src) c.2.1 ∧ (c.2.2.1.length ≤ 1 ∧ ∀ v ∈ c.2.2.1, VB v) ∧ c.2.2.2.1 < 4056 ∧
  c.2.2.2.2.1 ∈ tw 0 ∧ c.2.2.2.2.2.1 ∈ tw 1 ∧ c.2.2.2.2.2.2.1 ∈ tw 2 ∧ c.2.2.2.2.2.2.2.1 ∈ tw 3 ∧ c.2.2.2.2.2.2.2.2 ∈ tw 4
def RN (src : List Char) (a b : Nat) (c : TN) : Prop := ∃ σ i n T, Picks (fun _ => none) σ ∧ c.2.2.2.2 = (σ 0, σ 1, σ 2, σ 3, σ 4) ∧ i <:+ full (text fil) σ ∧ i.length = c.2.2.2.1 ∧
  veval wrap64 (rows src) n c.2.1 21 c.2.2.1 i = some T ∧ Accept (xsR (a % 6^20 + 6^20 * b) σ) (ob c.1 ++ T)
def nN : Nat := 2 * (2^20 * (4 * 3) * ((2^64 + 1) * (4056 * (230 * (230 * (230 * (230 * 230)))))))

theorem run_of (h : Solves wrap64 src) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) {a c o k r} (hcr : c ++ r = hd9 ++ text (bl 20 0 a)) (hcut : Cuts (rows src) c o k 21 [])
    (b) {σ} (hσ : PickA (fun _ => none) σ) : ∃ n T, veval wrap64 (rows src) n k 21 [] (r ++ (text (bl 60 20 b) ++ full (text fil) σ)) = some T ∧ Accept (xsR (a % 6^20 + 6^20 * b) σ) (o ++ T) := by
  obtain ⟨n, T, a1, a2⟩ := solve_veval h (fun k => (hok k).up) _ (xsR_valid (X := a % 6^20 + 6^20 * b) hσ)
  rw [xsR_inp hσ, ← hcr, List.append_assoc] at a1
  obtain ⟨n', T', b1, rfl⟩ := hcut _ n T a1
  exact ⟨n', T', b1, a2⟩

theorem full_len {σ} (h : Picks (fun _ => none) σ) : (full (text fil) σ).length ≤ 4055 := by
  have l := fun γ (hγ : γ < 5) => (h.lens γ hγ).1
  have := fil_ok.2.2
  simp only [full, List.length_append, l 0 (by omega), l 1 (by omega), l 2 (by omega), l 3 (by omega), l 4 (by omega)]; omega

theorem thin_few (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) {a c o k r} (hcr : c ++ r = hd9 ++ text (bl 20 0 a)) (hk : k.s ≤ 2)
    (hcut : Cuts (rows src) c o k 21 []) : Card (fun b => b < 6^60 ∧ Thin (rows src) k o r b) nN := by
  have ct : ∀ γ < 5, Card (fun t => t ∈ tw γ) 230 := fun γ hγ => (Card.list (tw γ)).mono (Nat.le_of_eq (tw_len γ hγ))
  have cv : Card (VN src) nN := card_bool.prod (((card_lk src).mono (Nat.mul_le_mul_right _ hc)).prod (card_1.prod ((Card.nat 4056).prod
    ((ct 0 (by omega)).prod ((ct 1 (by omega)).prod ((ct 2 (by omega)).prod ((ct 3 (by omega)).prod (ct 4 (by omega)))))))))
  refine cv.rel (R := RN src a) ?_ ?_
  · rintro b ⟨_, σ, p, y, hσ, hg, hp, hl, hn, hq⟩
    obtain ⟨n, T, e, ha⟩ := run_of h hok hcr hcut b (.inl hσ)
    obtain ⟨m, T', e', rfl⟩ := hg.left e
    obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hg.good (fun k => (hok k).up) ⟨rfl, (fun _ h => nomatch h), hk⟩
    have hs : y.2.2.2 <:+ full (text fil) σ :=
      List.suffix_of_suffix_length_le g4 ((List.suffix_append _ _).trans (List.suffix_append _ _)) hl
    obtain ⟨s, hs'⟩ : ∃ s, o ++ p = ob s := by
      obtain ⟨q, hq⟩ := goal_of.nine hσ ha
      rw [← List.append_assoc] at hq
      generalize o ++ p = P at hq hp
      rcases P with _ | ⟨x, _ | ⟨z, P⟩⟩
      · exact ⟨true, rfl⟩
      · simp at hq; exact ⟨false, by rw [hq.1]; rfl⟩
      · simp at hp
    have t := fun γ (hγ : γ < 5) => (hσ γ hγ).1
    rw [g1] at e'
    exact ⟨(s, y.1, y.2.2.1, y.2.2.2.length, σ 0, σ 1, σ 2, σ 3, σ 4),
      ⟨trivial, ⟨hn, g3⟩, ⟨hq, g2⟩, by have := full_len hσ; show y.2.2.2.length < 4056; omega, t 0 (by omega), t 1 (by omega), t 2 (by omega), t 3 (by omega), t 4 (by omega)⟩,
      σ, y.2.2.2, m, T', hσ, rfl, hs, rfl, e', by rw [← hs', List.append_assoc]; exact ha⟩
  · rintro b b' c ⟨hb, _⟩ ⟨hb', _⟩ ⟨σ, i, n, T, h1, h2, h3, h4, h5, h6⟩ ⟨σ', i', n', T', h1', h2', h3', h4', h5', h6'⟩
    rw [h2] at h2'
    simp only [Prod.mk.injEq] at h2'
    obtain ⟨e0, e1, e2, e3, e4⟩ := h2'
    rw [show full (text fil) σ' = full (text fil) σ by unfold full; rw [e0, e1, e2, e3, e4]] at h3'
    have := suf_eq h3 h3' (h4.trans h4'.symm); subst this
    have := veval_det _ _ _ _ _ _ _ _ h5 h5'; subst this
    exact front_inj h1 h1' hb hb' h6 h6'
theorem numN : nN < 6^60 := by decide +kernel

/-! ### 합치기 -/

theorem Goes.trans {g x y z p q} (h : Goes g x p y) (h' : Goes g y q z) : Goes g x (p ++ q) z := by
  induction h' with
  | rf => rw [List.append_nil]; exact h
  | st _ e ih => rw [← List.append_assoc]; exact .st ih e

/-- 고를 수 있는 것이 하나는 있다. -/
theorem fam_ex : ∃ σ, Picks (fun _ => none) σ := by
  have : ∀ γ < 5, ∃ t, t ∈ tw γ := fun γ hγ => by
    obtain ⟨p, h, _⟩ := tw1_ok γ hγ 0 (by omega); exact ⟨_, (tw1_mem h).1⟩
  exact ⟨fun γ => if h : γ < 5 then (this γ h).choose else [], fun γ hγ => ⟨by simp only [hγ, dif_pos]; exact (this γ hγ).choose_spec, fun _ h => nomatch h⟩⟩

/-- **산술이 `타` 뿐이고 갈림길의 깊이가 2 이하이면 풀이가 없다.** `ㅊ` 의 수와 모음, 바퀴 수에 조건이 없고, 한글은 2^20 자까지 된다. -/
theorem no_rank (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) {φ} (K : Rank (rows src) φ) : False := by
  obtain ⟨a, c, o, k, r, _, hcr, hk, hrk, hcut⟩ := near_sel h hc (fun k => (hok k).up)
  obtain ⟨b, hb⟩ : ∃ b, ¬ Thin (rows src) k o r b := by
    apply Classical.byContradiction; intro hno
    have cd : Card (fun b : Nat => b < 6^60) nN := (thin_few h hc hok hcr hk hcut).sub fun b hb => ⟨hb, Classical.byContradiction fun h => hno ⟨b, h⟩⟩
    exact absurd numN (Nat.not_lt.2 cd.le)
  have run := fun {σ} (hσ : PickA (fun _ => none) σ) => run_of h hok hcr hcut b hσ
  obtain ⟨σ, hσ⟩ := fam_ex
  have hσ' : PickA (fun _ => none) (put σ 0 (big1 0)) := .inr ⟨σ, 0, hσ, by omega, rfl, rfl⟩
  have G := goal_of (X := a % 6^20 + 6^20 * b)
  obtain ⟨n, T, e, ha⟩ := run (.inl hσ)
  have hw : ∃ k0 l0 p0, ∀ w', Goes (rows src) (k, 21, [], (r ++ text (bl 60 20 b)) ++ w') p0 (k0, 21, l0, w') := by
    rcases walk_on (fun k => (hok k).up) (full (text fil) σ) n k [] (r ++ text (bl 60 20 b)) T (by rw [List.append_assoc]; exact e) with w | w
    · exact w
    · obtain ⟨m, hm⟩ := w (full (text fil) (put σ 0 (big1 0)))
      obtain ⟨m', T', e', ha'⟩ := run hσ'
      rw [List.append_assoc] at hm
      have := veval_det _ _ _ _ _ _ _ _ hm e'; subst this
      obtain ⟨q, h1⟩ := G.nine hσ ha; obtain ⟨q', h2⟩ := G.one hσ (by omega) ha'
      rw [h1] at h2; simp at h2
  obtain ⟨k0, l0, p0, hw⟩ := hw
  have hqx : ∀ x : Nat → Int, Blind.Qx x 1 (l0.map .con) = l0 := fun x => by
    rw [Blind.Qx_one, List.map_map]; exact List.map_id'' (fun _ => rfl) _
  have R : Runs (text fil) (fun σ T => Accept (xsR (a % 6^20 + 6^20 * b) σ) T) (rows src) (fun _ => none) k0 1 (l0.map .con) 0 (o ++ p0) := fun σ hA => by
    obtain ⟨n, T, e, ha⟩ := run hA
    have g := hw (full (text fil) σ); rw [List.append_assoc] at g
    obtain ⟨m, T', e', rfl⟩ := g.left e
    exact ⟨m, T', by rw [hqx]; exact e', by rw [List.append_assoc]; exact ha⟩
  have F : Fats (text fil) (rows src) (fun _ => none) k0 1 (l0.map .con) 0 (o ++ p0) := fun σ hσ p y hg hp hn => by
    apply Classical.byContradiction; intro hlt
    rw [hqx] at hg
    have g := hw (full (text fil) σ); rw [List.append_assoc] at g
    have G0 := (g.good (fun k => (hok k).up) ⟨rfl, (fun _ h => nomatch h), hk⟩).1
    exact hb ⟨σ, p0 ++ p, y, hσ, g.trans hg, by rw [← List.append_assoc]; exact hp, (hg.good (fun k => (hok k).up) G0).2.length_le, hn, by omega⟩
  have ho : (o ++ p0).length ≤ 1 := by
    obtain ⟨_, T, _, a1⟩ := R σ (.inl hσ)
    obtain ⟨_, T', _, a2⟩ := R _ hσ'
    obtain ⟨q, h1⟩ := G.nine hσ a1
    obtain ⟨q', h2⟩ := G.one hσ (by omega) a2
    generalize o ++ p0 = P at h1 h2
    rcases P with _ | ⟨x, _ | ⟨y, P⟩⟩
    · simp
    · simp
    · simp only [List.cons_append, List.cons.injEq] at h1 h2
      exact absurd (h1.2.1.symm.trans h2.2.1) (by decide)
  have hid : ids (l0.map Dat.con) = [] := by
    clear hw hqx R F; induction l0 with
    | nil => rfl
    | cons _ _ ih => exact ih
  have I : Blind.Inv (fun _ => none) 1 (l0.map .con) 0 := ⟨Nat.le_refl _, fun _ => rfl, fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hd; trivial,
    by rw [hid]; exact List.nodup_nil, fun i => by rw [hid]; exact ⟨(fun h => nomatch h), fun h => absurd h.2 (Nat.not_lt_zero _)⟩⟩
  obtain ⟨n, T, a1, _⟩ := R σ (.inl hσ)
  have hr0 : Reach (rows src) k0 := (hw []).reach hrk
  exact Blind.late hok K G 5 n _ k0 1 _ 0 _ σ T none rfl I R F .no (.st hr0) ho (fun _ => by have := K.le ⟨k0, 1, Blind.frt (l0.map .con), none⟩; show 0 + φ _ ≤ _; omega) hσ a1

/-- 자리만 보아도 갈림길의 깊이가 2 이하이면 풀이가 없다. -/
theorem no_rank1 (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) {φ} (K : Rank1 (rows src) φ) : False := no_rank h hc hok K.up

/-- 입력에 따라 달라지는 값을 `ㅊ` 이 볼 때 그 값이 늘 한 번뿐이면 풀이가 없다. -/
theorem no_once (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k))
    (h1 : ∀ k m, Seen (rows src) ⟨k, m, true, none⟩ → fetch (rows src) k = .br → m ≤ 1) : False :=
  no_rank h hc hok (φ := fun _ => 0) ⟨fun _ => Nat.zero_le _, fun _ _ _ _ _ _ => Nat.le_refl _, fun k m hs hb hm _ _ => absurd (h1 k m hs hb) (by omega)⟩
/-- 산술이 `타` 뿐이고 `ㅃ` 이 없으면 풀이가 없다. `ㅊ` 은 몇 개이든, 어디로 돌아가든 된다. -/
theorem no_dup (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k)) (hd : ∀ k, fetch (rows src) k ≠ .dup) : False := by
  have one : ∀ x, Seen (rows src) x → x.m = 1 := by
    intro x hx; induction hx with
    | st _ => rfl
    | pay _ _ h ih => simp only at ih; omega
    | go _ mv ih =>
      have p : ∀ {j m t c m' t' c'}, 1 ≤ j → m = 1 → Pop j m t c m' t' c' → m' = 1 := fun hj hm h => by
        rcases h with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> omega
      cases mv with
      | st _ => exact ih
      | du h => exact absurd h (hd _)
      | po _ h => exact p (Nat.le_refl _) ih h
      | s1 _ => rfl
      | s2 _ _ h => exact p (by omega) ih h
      | pr _ h => exact p (Nat.le_refl _) ih h
      | br _ _ _ h => exact p (Nat.le_refl _) ih h
  exact no_once h hc hok fun k m hs _ => Nat.le_of_eq (one _ hs)

/-! ### 한쪽이 곧장 `맣` 에 닿는 코드 -/

abbrev Pr (g : List (List Char)) (k : Ctl) : Prop := fetch g k = .printChr
theorem hits_next {g k} (h : Hits1 g (Pr g) k) (h1 : fetch g k ≠ .printChr) : fetch g k ≠ .br ∧ Hits1 g (Pr g) (next g k true) := by
  obtain ⟨m, m1, m2⟩ := h
  cases m with
  | zero => exact absurd m1 h1
  | succ m =>
    have sh : ∀ j, goN g j (next g k true) = goN g (j+1) k := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => show next g (goN g j _) true = next g (goN g (j+1) k) true; rw [ih]
    exact ⟨(m2 0 (by omega)).1, m, by rw [sh]; exact m1, fun j hj => by rw [sh]; exact m2 (j+1) (by omega)⟩

open Classical in
/-- 갈 수 있는 `ㅊ` 마다 한쪽이 곧장 `맣` 에 닿으면 (또는 `맣` 에 더는 닿을 수 없으면) 깊이는 1 이다. -/
theorem rank_hits {g} (hE : ∀ k, Reach g k → fetch g k = .br → Can1 g k → ∃ f, Can1 g (next g k f) → Hits1 g (Pr g) (next g k f)) : Rank1 g fun k => if Hits1 g (Pr g) k then 0 else 1 where
  le k := by split <;> omega
  fw k _ h1 h2 _ _ := by
    by_cases h : Hits1 g (Pr g) k
    · simp only [if_pos h, if_pos (hits_next h h2).2, Nat.le_refl]
    · simp only [if_neg h]; split <;> omega
  br k hr hb hc := by
    have h : ¬ Hits1 g (Pr g) k := fun h => (hits_next h (by rw [hb]; decide)).1 hb
    obtain ⟨f, hf⟩ := hE k hr hb hc
    refine ⟨fun f _ => ?_, f, fun h' => ?_⟩
    · simp only [if_neg h]; split <;> omega
    · simp only [if_neg h, if_pos (hf h')]; decide

/-- 산술이 `타` 뿐이고, 갈 수 있는 `ㅊ` 마다 한쪽이 곧장 `맣` 에 닿으면 풀이가 없다. -/
theorem no_hits (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay' [.sub] (fetch (rows src) k))
    (hE : ∀ k, Reach (rows src) k → fetch (rows src) k = .br → Can1 (rows src) k → ∃ f, Can1 (rows src) (next (rows src) k f) → Hits1 (rows src) (Pr (rows src)) (next (rows src) k f)) : False :=
  no_rank1 h hc hok (rank_hits hE)

end Aheui
#print axioms Aheui.no_rank
#print axioms Aheui.no_dup
#print axioms Aheui.no_hits
