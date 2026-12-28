import Board
import Spare
/-! # 입력 고르기
  `상` 을 만날 때까지 읽은 앞부분 p 뒤에 자유 숫자들을 이어 붙여, 숫자를 무엇으로 고르든 올바른 입력이 되게 한다(`cont_of`).
  자유 숫자 x i 는 1·3 또는 5·7 이고, 그래서 다섯 수는 어떻게 골라도 서로 다르며 앞에서 읽은 수와도 다르다. -/
namespace Aheui

/-- i 번째 자유 숫자의 작은 쪽 값: `1` 이나 `5`. 다섯 수마다 세 자리의 1·5 배열이 다르다. -/
def low (i : Nat) : Int := if ((i - 2) / 4) / 2^((i - 2) % 4) % 2 = 1 then 53 else 49
theorem low_or (i) : low i = 49 ∨ low i = 53 := by unfold low; split <;> simp
theorem low_vals : low 2 = 49 ∧ low 3 = 49 ∧ low 4 = 49 ∧ low 6 = 53 ∧ low 7 = 49 ∧ low 8 = 49 ∧ low 10 = 49 ∧ low 11 = 53 ∧ low 12 = 49 ∧
    low 14 = 53 ∧ low 15 = 53 ∧ low 16 = 49 ∧ low 18 = 49 ∧ low 19 = 49 ∧ low 20 = 53 := by decide

theorem on_vals {x} (hx : On low x) (i) : x i = 49 ∨ x i = 51 ∨ x i = 53 ∨ x i = 55 := by have := hx i; have := low_or i; omega

/-- i 번째 글자 -/
def cc (x : Nat → Int) (i : Nat) : Char := if i = 0 then '8' else if i % 4 = 1 then '\n' else Char.ofNat (x i).toNat
/-- i 번째부터 21 번째까지, 그리고 그 뒤 -/
def Ip (R : List Char) (x : Nat → Int) (i : Nat) : List Char := (List.range' i (22 - i)).map (cc x) ++ R

theorem cc_val {x} (hx : On low x) (i) : ((cc x i).toNat : Int) = (rdD i).val x := by
  unfold cc rdD
  by_cases h0 : i = 0
  · rw [if_pos h0, if_pos h0]; rfl
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : i % 4 = 1
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]
      show _ = wrap64 (1 * x i + 0)
      rcases on_vals hx i with e | e | e | e <;> rw [e] <;> decide

theorem ip_step (R x) {i} (h : i ≤ 20) : Ip R x i = cc x i :: Ip R x (i+1) := by
  unfold Ip; rw [show 22 - i = (22 - (i+1)) + 1 by omega, List.range'_succ]; rfl
theorem ip_tail (R) {x x'} {i} (h : ∀ j, i ≤ j → x j = x' j) : Ip R x i = Ip R x' i := by
  unfold Ip; congr 1
  refine List.map_congr_left fun j hj => ?_
  have := (List.mem_range'_1.1 hj).1
  unfold cc; rw [h j this]

/-! ### 자유 숫자로 된 수 -/

def num (x : Nat → Int) (m : Nat) : Int := 100 * (x (4*m+2) - 48) + 10 * (x (4*m+3) - 48) + (x (4*m+4) - 48)
theorem show_num {x} (hx : On low x) (m) : showInt (num x m) = [Char.ofNat (x (4*m+2)).toNat, Char.ofNat (x (4*m+3)).toNat, Char.ofNat (x (4*m+4)).toNat] := by
  have key : ∀ a ∈ [(49:Int), 51, 53, 55], ∀ b ∈ [(49:Int), 51, 53, 55], ∀ c ∈ [(49:Int), 51, 53, 55],
      showInt (100 * (a - 48) + 10 * (b - 48) + (c - 48)) = [Char.ofNat a.toNat, Char.ofNat b.toNat, Char.ofNat c.toNat] := by decide +kernel
  exact key _ (by simpa using on_vals hx _) _ (by simpa using on_vals hx _) _ (by simpa using on_vals hx _)
theorem num_res {x} (hx : On low x) (m) : Res (num x m) = true := by
  have key : ∀ a ∈ [(49:Int), 51, 53, 55], ∀ b ∈ [(49:Int), 51, 53, 55], ∀ c ∈ [(49:Int), 51, 53, 55], Res (100 * (a - 48) + 10 * (b - 48) + (c - 48)) = true := by decide +kernel
  exact key _ (by simpa using on_vals hx _) _ (by simpa using on_vals hx _) _ (by simpa using on_vals hx _)
theorem num_range {x} (hx : On low x) (m) : 100 ≤ num x m ∧ num x m ≤ 999 := by
  have h1 := on_vals hx (4*m+2); have h2 := on_vals hx (4*m+3); have h3 := on_vals hx (4*m+4)
  unfold num; omega

/-- 어떻게 고르든 다섯 수는 서로 다르고, 수가 같으면 숫자가 모두 같다 -/
theorem num_inj {x x'} (hx : On low x) (hx' : On low x') {m m'} (h : m < 5) (h' : m' < 5) (e : num x m = num x' m') :
    m = m' ∧ x (4*m+2) = x' (4*m+2) ∧ x (4*m+3) = x' (4*m+3) ∧ x (4*m+4) = x' (4*m+4) := by
  have a1 := on_vals hx (4*m+2); have a2 := on_vals hx (4*m+3); have a3 := on_vals hx (4*m+4)
  have b1 := on_vals hx' (4*m'+2); have b2 := on_vals hx' (4*m'+3); have b3 := on_vals hx' (4*m'+4)
  have e1 : x (4*m+2) = x' (4*m'+2) ∧ x (4*m+3) = x' (4*m'+3) ∧ x (4*m+4) = x' (4*m'+4) := by unfold num at e; omega
  obtain ⟨c1, c2, c3⟩ := e1
  have hm : m = m' := by
    have h1 := hx (4*m+2); have h2 := hx (4*m+3); have h3 := hx (4*m+4)
    have h4 := hx' (4*m'+2); have h5 := hx' (4*m'+3); have h6 := hx' (4*m'+4)
    rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
    obtain ⟨l2, l3, l4, l6, l7, l8, l10, l11, l12, l14, l15, l16, l18, l19, l20⟩ := low_vals
    clear a1 a2 a3 b1 b2 b3 e c1 c2 c3
    match m, h, m', h' with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 2, _, 0, _ | 2, _, 1, _
    | 2, _, 3, _ | 2, _, 4, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6; omega
    | n+5, h, _, _ => omega
    | _, _, n+5, h => omega
  subst hm
  exact ⟨rfl, c1, c2, c3⟩

/-- `-` 까지 읽었으면 다음 수는 한 자리 음수이다 -/
def headN (x : Nat → Int) (r0 : Nat) : Int := if r0 = 4 then -(x 4 - 48) else num x 0
def mid (x : Nat → Int) (r0 : Nat) : List Int := [headN x r0, num x 1, num x 2, num x 3, num x 4]

theorem text_num {x} (hx : On low x) (m l) : text (num x m :: l) = Char.ofNat (x (4*m+2)).toNat :: Char.ofNat (x (4*m+3)).toNat :: Char.ofNat (x (4*m+4)).toNat :: '\n' :: text l := by
  rw [text_cons', show_num hx]; rfl
theorem ip2 {x} (hx : On low x) (R) : Ip R x 2 = text [num x 0, num x 1, num x 2, num x 3, num x 4] ++ R := by
  rw [text_num hx, text_num hx, text_num hx, text_num hx, text_num hx]; rfl
theorem ip6 {x} (hx : On low x) (R) : Ip R x 6 = text [num x 1, num x 2, num x 3, num x 4] ++ R := by
  rw [text_num hx, text_num hx, text_num hx, text_num hx]; rfl
theorem ip1 (R x) : Ip R x 1 = '\n' :: Ip R x 2 := ip_step R x (by decide)
theorem ip0 (R x) : Ip R x 0 = '8' :: '\n' :: Ip R x 2 := by rw [ip_step R x (by decide), ip1]; rfl
theorem ip4 {x} (hx : On low x) (R) : '-' :: Ip R x 4 = text [-(x 4 - 48), num x 1, num x 2, num x 3, num x 4] ++ R := by
  rw [ip_step R x (by decide), ip_step R x (by decide), ip6 hx, text_cons' (-(x 4 - 48))]
  have : showInt (-(x 4 - 48)) = ['-', Char.ofNat (x 4).toNat] := by
    rcases on_vals hx 4 with e | e | e | e <;> rw [e] <;> decide
  rw [this]; rfl

/-! ### 앞부분 p 를 이어 붙이기 -/

/-- p 뒤에 자유 숫자를 이어 붙이면 언제나 올바른 입력이 된다. A 는 앞의 수들, C 는 뒤의 수들이고 마지막 수는 −1000 이다. -/
structure Joint (p : List Char) (r0 : Nat) (A C : List Int) : Prop where
  r4 : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 4
  nd : (A ++ C).Nodup
  vals : ∀ v ∈ A ++ C, -1000 < v ∧ v < 1000 ∧ Res v = false ∧ (r0 = 4 → D2 v)
  len : A.length + C.length + 6 ≤ 1000
  eq : ∀ x, On low x → p ++ Ip (text (C ++ [-1000])) x r0 = inputText (A ++ mid x r0 ++ (C ++ [-1000]))

theorem mid_text {x} (hx : On low x) (R) : text (mid x 0) ++ R = Ip R x 2 ∧ text (mid x 1) ++ R = Ip R x 2 ∧ text (mid x 2) ++ R = Ip R x 2 ∧ text (mid x 4) ++ R = '-' :: Ip R x 4 :=
  ⟨(ip2 hx R).symm, (ip2 hx R).symm, (ip2 hx R).symm, (ip4 hx R).symm⟩

/-- 채우는 수: 짝수라서 남겨 둔 수가 아니다 -/
def fill (n : Nat) : List Int := (List.range n).map fun i : Nat => 200 + 2 * (i : Int)
theorem fill_ok (n) (h : n ≤ 90) : (fill n).Nodup ∧ (∀ v ∈ fill n, -1000 < v ∧ v < 1000 ∧ Res v = false) ∧ (fill n).length = n := by
  refine ⟨?_, fun v hv => ?_, by simp [fill]⟩
  · unfold fill
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun {a b} h e => h (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    have hi := List.mem_range.1 hi
    refine ⟨by omega, by omega, ?_⟩
    have e : ((200 + 2 * (i:Int)) % 10 = 0 ∨ (200 + 2 * (i:Int)) % 10 = 2 ∨ (200 + 2 * (i:Int)) % 10 = 4 ∨ (200 + 2 * (i:Int)) % 10 = 6 ∨ (200 + 2 * (i:Int)) % 10 = 8) := by omega
    unfold Res
    have : odig ((200 + 2 * (i:Int)) % 10) = false := by rcases e with e | e | e | e | e <;> rw [e] <;> rfl
    rw [this, Bool.and_false]

/-- 수의 개수를 다 읽기 전: p 가 개수 N 의 표기(또는 빈 것)이다 -/
theorem cont_head {p N C} (h1 : N = C.length + 6) (hN : N ≤ 1000) (hp : p = showNat N) (hC : C.Nodup) (hv : ∀ v ∈ C, -1000 < v ∧ v < 1000 ∧ Res v = false) : Joint p 1 [] C := by
  refine ⟨by simp, hC, fun v h => ⟨(hv v h).1, (hv v h).2.1, (hv v h).2.2, by simp⟩, by simp; omega, fun x hx => ?_⟩
  unfold inputText
  rw [List.nil_append, text_app (mid x 1), (mid_text hx _).2.1, ip1, hp]
  have : (mid x 1 ++ (C ++ [-1000])).length = N := by simp [mid]; omega
  rw [this]

theorem cont_nil : Joint [] 0 [] (fill 2) := by
  obtain ⟨h1, h2, h3⟩ := fill_ok 2 (by decide)
  refine ⟨by simp, h1, fun v h => ⟨(h2 v h).1, (h2 v h).2.1, (h2 v h).2.2, by simp⟩, by decide, fun x hx => ?_⟩
  rw [List.nil_append, List.nil_append]; unfold inputText
  rw [text_app (mid x 0), (mid_text hx _).1, ip0]; rfl

theorem inp901 {xs : List Int} (h : xs.length = 901) : inputText xs = hd9 ++ text xs := by
  unfold inputText; rw [h]; have s : showNat 901 = ['9', '0', '1'] := by decide
  rw [s]; rfl

/-- 줄들을 아무 데서나 자르면 온전한 줄 몇 개와 한 수의 앞부분이다 -/
theorem text_cut : ∀ (L : List Int) (q y : List Char), y ≠ [] → q ++ y = text L → ∃ L1 v L2 u w, L = L1 ++ v :: L2 ∧ q = text L1 ++ u ∧ showInt v = u ++ w := by
  intro L; induction L with
  | nil => intro q y hy h; exact absurd (List.append_eq_nil_iff.1 h).2 hy
  | cons v L ih =>
    intro q y hy h
    rw [text_cons'] at h
    have h : q ++ y = (showInt v ++ ['\n']) ++ text L := by rw [h]; simp
    rcases List.append_eq_append_iff.1 h with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
    · by_cases ht : t = []
      · subst ht
        cases L with
        | nil => exact absurd h2 hy
        | cons v2 L =>
          refine ⟨[v], v2, L, [], showInt v2, rfl, ?_, rfl⟩
          rw [text_cons']; simp at h1 ⊢; rw [← h1]; rfl
      · refine ⟨[], v, L, q, t.dropLast, rfl, rfl, ?_⟩
        have e := congrArg List.dropLast h1
        rw [List.dropLast_concat, List.dropLast_append_of_ne_nil ht] at e; exact e
    · obtain ⟨L1, v', L2, u, w, e1, e2, e3⟩ := ih t y hy h2.symm
      refine ⟨v :: L1, v', L2, u, w, by rw [e1]; rfl, ?_, e3⟩
      rw [h1, e2, text_cons']; simp

theorem showNat1 : ∀ k < 100, 1 ≤ k → showNat k = if k < 10 then [digit k] else [digit (k / 10), digit (k % 10)] := by decide +kernel
/-- 세 자리 수의 앞부분은 비었거나, `-` 이거나, 그 자체로 수이다 -/
theorem cut_num {v u w} (hv : D2 v) (h : showInt v = u ++ w) : u = [] ∨ u = ['-'] ∨ ∃ v', u = showInt v' ∧ (v' = v ∨ (-99 ≤ v' ∧ v' ≤ 99)) := by
  have core : ∀ m, 100 ≤ m → m < 1000 → ∀ {u w}, showNat m = u ++ w → u = [] ∨ ∃ k, 1 ≤ k ∧ u = showNat k ∧ (k = m ∨ k < 100) := by
    intro m h1 h2 u w h
    have a1 := showNat1 (m / 100) (by omega) (by omega)
    have a2 := showNat1 (m / 10) (by omega) (by omega)
    rw [if_pos (by omega)] at a1
    rw [if_neg (by omega), show m / 10 / 10 = m / 100 by omega] at a2
    rw [show3 h1 h2] at h
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
    · exact .inl rfl
    · cases h; exact .inr ⟨_, by omega, a1.symm, .inr (by omega)⟩
    · cases h; exact .inr ⟨_, by omega, a2.symm, .inr (by omega)⟩
    · right
      refine ⟨m, by omega, ?_, .inl rfl⟩
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨e1, e2, e3, e4⟩ := h
      obtain ⟨e4, _⟩ := List.append_eq_nil_iff.1 e4.symm
      rw [show3 h1 h2, e1, e2, e3, e4]
  rcases hv with hv | hv
  · obtain ⟨m, e0, h1, h2, e⟩ := showA hv
    rw [e] at h
    cases u with
    | nil => exact .inl rfl
    | cons c u =>
      obtain ⟨rfl, h7⟩ := List.cons.inj h
      rcases core m h1 h2 h7 with rfl | ⟨k, k1, rfl, hk⟩
      · exact .inr (.inl rfl)
      · refine .inr (.inr ⟨-(k : Int), ?_, by omega⟩)
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rfl
  · obtain ⟨m, e0, h1, h2, e⟩ := showB hv
    rw [e] at h
    rcases core m h1 h2 h with rfl | ⟨k, k1, rfl, hk⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨(k : Int), rfl, by omega⟩)

theorem small_res {v : Int} (h1 : -99 ≤ v) (h2 : v ≤ 99) : Res v = false := by
  have : v / 100 = 0 ∨ v / 100 = -1 := by omega
  unfold Res; rcases this with e | e <;> rw [e] <;> rfl

/-- **어디까지 읽었든 이어 붙일 수 있다.** -/
theorem cont_of {a} (ha : a < 6^444) (hR : ∀ v ∈ ba a, Res v = false) {p y} (hy : y ≠ []) (h : p ++ y = hd9 ++ text (bl 444 0 a)) : ∃ r0 A C, Joint p r0 A C := by
  have nd : (ba a).Nodup := (bl_pw 450 0 a (by omega)).imp (fun h => by omega)
  have hba := ba_app ha
  have l6 : (bl 6 444 0).length = 12 := by rw [bl_len]
  have l444 : (bl 444 0 a).length = 888 := by rw [bl_len]
  have val : ∀ v ∈ ba a, -1000 < v ∧ v < 1000 ∧ Res v = false := fun v hv => ⟨(ba_mem hv).1, (ba_mem hv).2.1, hR v hv⟩
  rcases p with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, q⟩⟩⟩⟩
  · exact ⟨_, _, _, cont_nil⟩
  · obtain ⟨h1, h2, h3⟩ := fill_ok 3 (by decide)
    cases h
    exact ⟨_, _, _, cont_head (N := 9) (C := fill 3) (by rw [h3]) (by decide) (by decide) h1 h2⟩
  · obtain ⟨h1, h2, h3⟩ := fill_ok 84 (by decide)
    cases h
    exact ⟨_, _, _, cont_head (N := 90) (C := fill 84) (by rw [h3]) (by decide) (by decide) h1 h2⟩
  · have e : c1 = '9' ∧ c2 = '0' ∧ c3 = '1' := by
      have : c1 :: c2 :: c3 :: y = '9' :: '0' :: '1' :: '\n' :: text (bl 444 0 a) := h
      simp only [List.cons.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, _, _, cont_head (N := 901) (C := (ba a).drop 5) (by rw [List.length_drop, bl_len]) (by decide) (by decide)
      (nd.sublist (List.drop_sublist _ _)) (fun v hv => val v (List.mem_of_mem_drop hv))⟩
  · have e : c1 = '9' ∧ c2 = '0' ∧ c3 = '1' ∧ c4 = '\n' ∧ q ++ y = text (bl 444 0 a) := by
      have : c1 :: c2 :: c3 :: c4 :: (q ++ y) = '9' :: '0' :: '1' :: '\n' :: text (bl 444 0 a) := h
      simp only [List.cons.injEq] at this; exact this
    obtain ⟨rfl, rfl, rfl, rfl, h5⟩ := e
    obtain ⟨L1, v, L2, u, w, e1, rfl, e3⟩ := text_cut _ _ _ hy h5
    have hba2 : ba a = L1 ++ v :: (L2 ++ bl 6 444 0) := by rw [hba, e1]; simp
    have lens : L1.length + L2.length = 887 := by have := congrArg List.length e1; rw [l444] at this; simp at this; omega
    have hv : D2 v := (ba_mem (a := a) (by rw [hba2]; simp)).2.2
    rw [hba2] at nd val
    have d2 : ∀ t ∈ L1 ++ v :: (L2 ++ bl 6 444 0), D2 t := fun t ht => (ba_mem (a := a) (by rw [hba2]; exact ht)).2.2
    have hp : ∀ q', '9' :: '0' :: '1' :: '\n' :: q' = hd9 ++ q' := fun _ => rfl
    rcases cut_num hv e3 with rfl | rfl | ⟨v', rfl, hv'⟩
    · -- 줄이 끝난 곳
      have sub : (L1 ++ (v :: (L2 ++ bl 6 444 0)).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append (List.drop_sublist _ _)
      have ld : ((v :: (L2 ++ bl 6 444 0)).drop 5).length + L1.length = 895 := by rw [List.length_drop, List.length_cons, List.length_append, l6]; omega
      refine ⟨2, L1, (v :: (L2 ++ bl 6 444 0)).drop 5, by simp, nd.sublist sub, fun t ht => ?_, by omega, fun x hx => ?_⟩
      · have := val t (sub.subset ht); exact ⟨this.1, this.2.1, this.2.2, by simp⟩
      · rw [inp901 (by simp only [List.length_append]; simp [mid]; simp at ld; omega), text_app (L1 ++ mid x 2), text_app L1, List.append_assoc (text L1), (mid_text hx _).2.2.1, hp]; simp
    · -- `-` 만 읽은 곳
      have sub : (L1 ++ (L2 ++ bl 6 444 0).drop 4).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append ((List.drop_sublist _ _).cons _)
      have ld : ((L2 ++ bl 6 444 0).drop 4).length + L1.length = 895 := by rw [List.length_drop, List.length_append, l6]; omega
      refine ⟨4, L1, (L2 ++ bl 6 444 0).drop 4, by simp, nd.sublist sub, fun t ht => ?_, by omega, fun x hx => ?_⟩
      · have := val t (sub.subset ht); exact ⟨this.1, this.2.1, this.2.2, fun _ => d2 t (sub.subset ht)⟩
      · rw [inp901 (by simp only [List.length_append]; simp [mid]; simp at ld; omega), text_app (L1 ++ mid x 4), text_app L1, List.append_assoc (text L1), (mid_text hx _).2.2.2, hp]; simp
    · -- 수 하나를 읽다 만 곳: 거기서 줄을 끝낸다
      have sub : (L1 ++ v :: (L2 ++ bl 6 444 0).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append ((List.drop_sublist _ _).cons₂ _)
      have sub2 : (L1 ++ (L2 ++ bl 6 444 0).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0).drop 5) := (List.Sublist.refl _).append (List.sublist_cons_self _ _)
      have ld : ((L2 ++ bl 6 444 0).drop 5).length + L1.length = 894 := by rw [List.length_drop, List.length_append, l6]; omega
      have nd1 := nd.sublist sub
      refine ⟨1, L1 ++ [v'], (L2 ++ bl 6 444 0).drop 5, by simp, ?_, fun t ht => ?_, by simp at ld ⊢; omega, fun x hx => ?_⟩
      · rcases hv' with rfl | hv'
        · simpa using nd1
        · have nd2 := nd1.sublist sub2
          have out : v' ∉ L1 ++ (L2 ++ bl 6 444 0).drop 5 := fun hm => by
            rcases d2 v' (sub.subset (sub2.subset hm)) with h | h
            · have := h.2; omega
            · have := h.1; omega
          rw [List.mem_append, not_or] at out
          rw [List.append_assoc, List.nodup_append] at *
          refine ⟨nd2.1, List.nodup_cons.2 ⟨out.2, nd2.2.1⟩, fun s hs t ht => ?_⟩
          rcases List.mem_cons.1 ht with e | ht
          · subst e; exact fun e => out.1 (e ▸ hs)
          · exact nd2.2.2 s hs t ht
      · have hv2 : -1000 < v' ∧ v' < 1000 ∧ Res v' = false := by
          rcases hv' with rfl | hv'
          · exact val _ (by simp)
          · exact ⟨by omega, by omega, small_res hv'.1 hv'.2⟩
        have : t = v' ∨ t ∈ L1 ++ (L2 ++ bl 6 444 0).drop 5 := by
          simp only [List.mem_append, List.mem_singleton] at ht ⊢
          rcases ht with (h | h) | h
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        rcases this with rfl | h
        · exact ⟨hv2.1, hv2.2.1, hv2.2.2, by simp⟩
        · have := val t (sub.subset (sub2.subset h)); exact ⟨this.1, this.2.1, this.2.2, by simp⟩
      · rw [inp901 (by simp only [List.length_append]; simp [mid]; simp at ld; omega), text_app (L1 ++ [v'] ++ mid x 1), text_app (L1 ++ [v']), List.append_assoc (text (L1 ++ [v'])), (mid_text hx _).2.1, hp, ip1, text_app]
        simp [text]

end Aheui
#print axioms Aheui.cont_of
