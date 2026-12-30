import Pick
import Frame
/-! # 입력 이어 붙이기
  `상` 을 만날 때까지 읽은 앞부분 p 뒤에 비워 둔 수 다섯 개를 이어 붙여 올바른 입력을 만든다(`feed_of`).
  p 가 어디서 끊겼든 이어 갈 글자는 세 가지로 시작한다: 새 줄이면 바로 숫자(`-` 까지 읽었으면 첫 수가 음수가 된다), 수를 읽다 말았으면 줄바꿈,
  아무것도 읽지 않았으면 `9⏎`. 맨 끝의 수는 −1000 이라 정답은 늘 `-1` 로 시작한다. `타` 와 `다` 는 비워 둔 수의 모임 P 만 다르다. -/
namespace Aheui
variable {P : Int → Bool}

/-- 글자 번호의 목록을 입력으로 -/
def txt (z : List Nat) : List Char := z.map Char.ofNat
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

/-- 채우는 수: 짝수라서 비워 둔 수가 아니다 -/
def fill (n : Nat) : List Int := (List.range n).map fun i : Nat => 200 + 2 * (i : Int)
theorem fill_ok (n) (h : n ≤ 90) : (fill n).Nodup ∧ (∀ v ∈ fill n, v % 2 = 0 ∧ 200 ≤ v ∧ v < 1000) ∧ (fill n).length = n := by
  refine ⟨?_, fun v hv => ?_, by simp [fill]⟩
  · unfold fill
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp fun {a b} h e => h (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    have hi := List.mem_range.1 hi
    exact ⟨by omega, by omega, by omega⟩
theorem fill_ok2 (hP : Rsv P) (n) (h : n ≤ 90) : (fill n).Nodup ∧ (∀ v ∈ fill n, -1000 < v ∧ v < 1000 ∧ P v = false) ∧ (fill n).length = n := by
  obtain ⟨h1, h2, h3⟩ := fill_ok n h
  exact ⟨h1, fun v hv => by have := h2 v hv; exact ⟨by omega, by omega, hP.even v this.1⟩, h3⟩

/-- 줄들을 글자 번호로 -/
def cod (ns : List Int) : List Nat := (text ns).map Char.toNat
theorem txt_cod (ns) : txt (cod ns) = text ns := by
  unfold txt cod; rw [List.map_map]
  conv => rhs; rw [← List.map_id (text ns)]
  exact List.map_congr_left fun c _ => Char.ofNat_toNat c
theorem txt_app (a b) : txt (a ++ b) = txt a ++ txt b := List.map_append ..

/-- `-` 까지 읽었으면 첫 수의 부호가 바뀐다 -/
def sgn (neg : Bool) (ns : List Int) : List Int := if neg then (match ns with | [] => [] | n :: t => -n :: t) else ns

/-- p 뒤에 c 와 비워 둔 수 다섯 개를 이어 붙이면 언제나 올바른 입력이 된다. A 는 앞의 수들, C 는 뒤의 수들이다. -/
structure Jt (P : Int → Bool) (p : List Char) (c : List Nat) (neg : Bool) (A C : List Int) : Prop where
  nd : (A ++ C).Nodup
  vals : ∀ v ∈ A ++ C, -1000 < v ∧ v < 1000 ∧ P v = false
  len : A.length + C.length + 6 ≤ 1000
  eq : ∀ n t, 0 < n → t.length = 4 → p ++ (txt (c ++ cod (n :: t)) ++ text (C ++ [-1000])) = inputText (A ++ sgn neg (n :: t) ++ (C ++ [-1000]))

theorem neg_show {n : Int} (h : 0 < n) : showInt (-n) = '-' :: showInt n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 1 := ⟨n.toNat - 1, by omega⟩
  rfl

/-- 수의 개수를 다 읽기 전 -/
theorem feed_head {p N C} (h1 : N = C.length + 6) (hN : N ≤ 1000) (hp : p = showNat N) (hC : C.Nodup) (hv : ∀ v ∈ C, -1000 < v ∧ v < 1000 ∧ P v = false) : Jt P p [10] false [] C := by
  refine ⟨hC, hv, by simp; omega, fun n t _ ht => ?_⟩
  have e : ([] ++ sgn false (n :: t) ++ (C ++ [-1000]) : List Int).length = N := by simp [sgn, ht]; omega
  unfold inputText
  rw [e, ← hp, txt_app, txt_cod, List.nil_append, show text (sgn false (n :: t) ++ (C ++ [-1000])) = text (n :: t) ++ text (C ++ [-1000]) from text_app _ _, List.append_assoc (txt [10])]; rfl
/-- 아무것도 읽지 않았으면 수의 개수도 고른다: `8` 이나 `9` -/
theorem feed_nil (hP : Rsv P) {n} (h : n = 56 ∨ n = 57) : Jt P [] [n, 10] false [] (fill (n - 54)) := by
  obtain ⟨h1, h2, h3⟩ := fill_ok2 hP (n - 54) (by omega)
  refine ⟨h1, h2, by rw [h3]; simp; omega, fun v t _ ht => ?_⟩
  have e : ([] ++ sgn false (v :: t) ++ (fill (n - 54) ++ [-1000]) : List Int).length = n - 48 := by simp [sgn, ht, h3]; omega
  unfold inputText
  rw [e, txt_app, txt_cod, List.nil_append, List.nil_append, show text (sgn false (v :: t) ++ (fill (n - 54) ++ [-1000])) = text (v :: t) ++ text (fill (n - 54) ++ [-1000]) from text_app _ _, List.append_assoc (txt [n, 10])]
  rcases h with rfl | rfl <;> rfl

theorem inp901b {xs : List Int} (h : xs.length = 901) : inputText xs = '9' :: '0' :: '1' :: '\n' :: text xs := inp901 h

theorem rst_mem {v} (h : v ∈ rst) : (-700 ≤ v ∧ v ≤ -100) ∨ (424 ≤ v ∧ v < 1000) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  have := List.mem_range.1 hi; split <;> omega
theorem rst_nd : rst.Nodup := by
  unfold rst
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine (List.pairwise_lt_range (n := 1177)).imp fun {a b} h => ?_
  split <;> split <;> omega
theorem rst_len : rst.length = 1177 := by simp [rst]

/-- 증명서의 입력과 겹치지 않는 나머지 수들 -/
def rsc (P : Int → Bool) : List Int := rst.filter fun v => !(P v)
theorem rsc_mem {v} (h : v ∈ rsc P) : v ∈ rst ∧ P v = false := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h; exact ⟨h1, by simpa using h2⟩
theorem rsc_nd : (rsc P).Nodup := rst_nd.sublist List.filter_sublist
/-- 앞부분 뒤에 오는 수들: 200, 202, 204 다음에 나머지 -/
def cc9 (P : Int → Bool) (n : Nat) : List Int := [200, 202, 204] ++ (rsc P).take n
theorem cc9_ok (hP : Rsv P) {n} (hn : n ≤ 892) : (cc9 P n).length = n + 3 ∧ (cc9 P n).Nodup ∧ ∀ v ∈ cc9 P n, -700 ≤ v ∧ (v ≤ -100 ∨ 200 ≤ v) ∧ v < 1000 ∧ P v = false := by
  have h3 : ∀ v ∈ ([200, 202, 204] : List Int), 200 ≤ v ∧ v ≤ 204 ∧ P v = false := fun v hv => by
    have h : v % 2 = 0 ∧ 200 ≤ v ∧ v ≤ 204 := by simp at hv; omega
    exact ⟨h.2.1, h.2.2, hP.even v h.1⟩
  refine ⟨by have : 892 ≤ (rsc P).length := hP.rst; simp [cc9]; omega, ?_, fun v hv => ?_⟩
  · refine List.nodup_append.2 ⟨by decide, rsc_nd.sublist (List.take_sublist _ _), fun a ha b hb e => ?_⟩
    have := h3 a ha; have := rst_mem (rsc_mem (List.mem_of_mem_take hb)).1; omega
  · rcases List.mem_append.1 hv with h | h
    · have := h3 v h; exact ⟨by omega, by omega, by omega, this.2.2⟩
    · have h := rsc_mem (List.mem_of_mem_take h); have := rst_mem h.1; exact ⟨by omega, by omega, by omega, h.2⟩

/-- 수 901개짜리 입력으로도 이어 갈 수 있다: 글자 c2 다음에는 새 줄이고, 앞의 수들 A2 는 작거나 두 자리이다. -/
def Fm9 (p : List Char) : Prop := ∃ (c2 : List Nat) (A2 : List Int), c2 ∈ [[10], [49, 10], [48, 49, 10], [57, 48, 49, 10]] ∧ A2.Nodup ∧ (∀ v ∈ A2, -1000 < v ∧ (v < -700 ∨ (-99 ≤ v ∧ v ≤ 99))) ∧ A2.length ≤ 132 ∧
  ∀ ys, A2.length + ys.length = 901 → p ++ (txt c2 ++ text ys) = inputText (A2 ++ ys)

theorem fm0 : ∀ (p : List Char) (c2 : List Nat), c2 ∈ [[10], [49, 10], [48, 49, 10], [57, 48, 49, 10]] → p ++ txt c2 = hd9 → Fm9 p := fun p c2 h1 h2 =>
  ⟨c2, [], h1, List.nodup_nil, fun _ h => (nomatch h), by decide, fun ys hl => by rw [List.nil_append, inp901b (by simpa using hl), ← List.append_assoc, h2]; rfl⟩
/-- `9` 한 글자만 읽은 곳 -/
theorem feed_9 (hP : Rsv P) : Jt P ['9'] [10] false [] (fill 3) ∧ Fm9 ['9'] ∧ ∃ C', fill 3 = [200, 202, 204] ++ C' := by
  obtain ⟨h1, h2, h3⟩ := fill_ok2 hP 3 (by decide)
  exact ⟨feed_head (N := 9) (C := fill 3) (by rw [h3]) (by decide) (by decide) h1 h2, fm0 ['9'] [48, 49, 10] (by simp) (by decide), [], by decide⟩

/-- **어디까지 읽었든 이어 붙일 수 있다.** -/
theorem feed_of (hP : Rsv P) {a} (ha : a < 6^444) (hR : ∀ v ∈ ba a, P v = false) {p w0} (h : p ++ (w0 ++ text (bl 378 66 (a / 6^66))) = hd9 ++ text (bl 444 0 a)) : ∃ c neg A C, Jt P p c neg A C ∧ (c = [] ∨ c = [10] ∨ (c = [57, 10] ∧ p = [])) ∧ (c = [] ∨ (Fm9 p ∧ ∃ C', C = [200, 202, 204] ++ C')) := by
  have l378 : (bl 378 66 (a / 6^66)).length = 756 := by rw [bl_len]
  obtain ⟨y, hyy⟩ : ∃ y, y = w0 ++ text (bl 378 66 (a / 6^66)) := ⟨_, rfl⟩
  have hy : y ≠ [] := by
    rw [hyy]; intro e
    have e := (List.append_eq_nil_iff.1 e).2
    cases hb : bl 378 66 (a / 6^66) with
    | nil => rw [hb] at l378; cases l378
    | cons v t => rw [hb, text_cons'] at e; simp at e
  rw [← hyy] at h
  have nd : (ba a).Nodup := (bl_pw 450 0 a (by omega)).imp (fun h => by omega)
  have hba := ba_app ha
  have l6 : (bl 6 444 0).length = 12 := by rw [bl_len]
  have l444 : (bl 444 0 a).length = 888 := by rw [bl_len]
  have val : ∀ v ∈ ba a, -1000 < v ∧ v < 1000 ∧ P v = false := fun v hv => ⟨(ba_mem hv).1, (ba_mem hv).2.1, hR v hv⟩
  rcases p with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, q⟩⟩⟩⟩
  · exact ⟨_, _, _, _, feed_nil hP (.inr rfl), .inr (.inr ⟨rfl, rfl⟩), .inr ⟨fm0 [] [57, 48, 49, 10] (by simp) (by decide), [], by decide⟩⟩
  · cases h; exact ⟨_, _, _, _, (feed_9 hP).1, .inr (.inl rfl), .inr (feed_9 hP).2⟩
  · obtain ⟨h1, h2, h3⟩ := fill_ok2 hP 84 (by decide)
    cases h
    exact ⟨_, _, _, _, feed_head (N := 90) (C := fill 84) (by rw [h3]) (by decide) (by decide) h1 h2, .inr (.inl rfl), .inr ⟨fm0 ['9', '0'] [49, 10] (by simp) (by decide), (fill 84).drop 3, by decide⟩⟩
  · have e : c1 = '9' ∧ c2 = '0' ∧ c3 = '1' := by
      have : c1 :: c2 :: c3 :: y = '9' :: '0' :: '1' :: '\n' :: text (bl 444 0 a) := h
      simp only [List.cons.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, _, _, _, feed_head (N := 901) (C := cc9 P 892) (by rw [(cc9_ok hP (Nat.le_refl _)).1]) (by decide) (by decide) (cc9_ok hP (Nat.le_refl _)).2.1 (fun v hv => by have := (cc9_ok hP (Nat.le_refl _)).2.2 v hv; exact ⟨by omega, by omega, this.2.2.2⟩), .inr (.inl rfl), .inr ⟨fm0 ['9', '0', '1'] [10] (by simp) (by decide), _, rfl⟩⟩
  · have e : c1 = '9' ∧ c2 = '0' ∧ c3 = '1' ∧ c4 = '\n' ∧ q ++ y = text (bl 444 0 a) := by
      have : c1 :: c2 :: c3 :: c4 :: (q ++ y) = '9' :: '0' :: '1' :: '\n' :: text (bl 444 0 a) := h
      simp only [List.cons.injEq] at this; exact this
    obtain ⟨rfl, rfl, rfl, rfl, h5⟩ := e
    obtain ⟨L1, v, L2, u, w, e1, rfl, e3⟩ := text_cut _ _ _ hy h5
    have h50 := h5
    have hba2 : ba a = L1 ++ v :: (L2 ++ bl 6 444 0) := by rw [hba, e1]; simp
    have lens : L1.length + L2.length = 887 := by have := congrArg List.length e1; rw [l444] at this; simp at this; omega
    have hv : D2 v := (ba_mem (a := a) (by rw [hba2]; simp)).2.2
    rw [hba2] at nd val
    have d2 : ∀ t ∈ L1 ++ v :: (L2 ++ bl 6 444 0), D2 t := fun t ht => (ba_mem (a := a) (by rw [hba2]; exact ht)).2.2
    rcases cut_num hv e3 with rfl | rfl | ⟨v', rfl, hv'⟩
    · -- 줄이 끝난 곳
      have sub : (L1 ++ (v :: (L2 ++ bl 6 444 0)).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append (List.drop_sublist _ _)
      have ld : ((v :: (L2 ++ bl 6 444 0)).drop 5).length + L1.length = 895 := by rw [List.length_drop, List.length_cons, List.length_append, l6]; omega
      refine ⟨[], false, L1, (v :: (L2 ++ bl 6 444 0)).drop 5, ⟨nd.sublist sub, fun t ht => val t (sub.subset ht), by omega, fun n t _ ht => ?_⟩, .inl rfl, .inl rfl⟩
      rw [inp901b (by simp only [List.length_append]; simp [sgn, ht]; simp at ld; omega), text_app (L1 ++ _), text_app L1, List.nil_append, txt_cod]
      simp [sgn]
    · -- `-` 만 읽은 곳
      have sub : (L1 ++ (L2 ++ bl 6 444 0).drop 4).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append ((List.drop_sublist _ _).cons _)
      have ld : ((L2 ++ bl 6 444 0).drop 4).length + L1.length = 895 := by rw [List.length_drop, List.length_append, l6]; omega
      refine ⟨[], true, L1, (L2 ++ bl 6 444 0).drop 4, ⟨nd.sublist sub, fun t ht => val t (sub.subset ht), by omega, fun n t hn ht => ?_⟩, .inl rfl, .inl rfl⟩
      rw [inp901b (by simp only [List.length_append]; simp [sgn, ht]; simp at ld; omega), text_app (L1 ++ _), text_app L1, List.nil_append, txt_cod]
      show _ = '9' :: '0' :: '1' :: '\n' :: (text L1 ++ text (-n :: t) ++ _)
      rw [text_cons' (-n), text_cons' n, neg_show hn]; simp
    · -- 수 하나를 읽다 만 곳: 거기서 줄을 끝낸다
      have sub : (L1 ++ v :: (L2 ++ bl 6 444 0).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append ((List.drop_sublist _ _).cons₂ _)
      have sub2 : (L1 ++ (L2 ++ bl 6 444 0).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0).drop 5) := (List.Sublist.refl _).append (List.sublist_cons_self _ _)
      have ld : ((L2 ++ bl 6 444 0).drop 5).length + L1.length = 894 := by rw [List.length_drop, List.length_append, l6]; omega
      have nd1 := nd.sublist sub
      -- 여기까지의 수는 모두 처음 66묶음 안에 있다
      have hneg : L1.length < 132 ∧ ∀ t ∈ L1 ++ [v], -1000 < t ∧ t < -700 := by
        have eL : bl 444 0 a = bl 66 0 a ++ bl 378 66 (a / 6^66) := bl_app 66 378 0 a
        have l66 : (bl 66 0 a).length = 132 := by rw [bl_len]
        have hu : showInt v' ≠ [] := by
          have aux : ∀ f n, showNatAux f n ≠ [] := fun f n => by
            cases f with
            | zero => simp [showNatAux]
            | succ f => simp only [showNatAux]; split <;> simp
          cases v' with
          | ofNat n => exact aux _ n
          | negSucc n => simp [showInt]
        have hy2 : y = w ++ '\n' :: text L2 := by
          have : (text L1 ++ showInt v') ++ y = (text L1 ++ showInt v') ++ (w ++ '\n' :: text L2) := by
            rw [h50, e1, text_app, text_cons', e3]; simp
          exact List.append_cancel_left this
        have hlt : L1.length < 132 := by
          apply Nat.lt_of_not_le; intro hge
          have : ∃ M, L1 = bl 66 0 a ++ M ∧ bl 378 66 (a / 6^66) = M ++ v :: L2 := by
            have hh := eL.symm.trans e1
            have h1 : (bl 66 0 a ++ bl 378 66 (a / 6^66)).take 132 = bl 66 0 a := by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have h2 : (L1 ++ v :: L2).take 132 = L1.take 132 := by rw [List.take_append_of_le_length hge]
            have h3 : L1.take 132 = bl 66 0 a := by rw [← h2, ← hh, h1]
            refine ⟨L1.drop 132, by rw [← h3, List.take_append_drop], ?_⟩
            have h4 : (bl 66 0 a ++ bl 378 66 (a / 6^66)).drop 132 = bl 378 66 (a / 6^66) := List.drop_left' l66
            rw [← h4, hh, List.drop_append_of_le_length hge]
          obtain ⟨M, _, hM⟩ := this
          have h1 := congrArg List.length (hyy.symm.trans hy2)
          rw [hM, text_app, text_cons', e3] at h1
          have := List.length_pos_iff.2 hu
          simp only [List.length_append, List.length_cons] at h1; omega
        refine ⟨hlt, fun t ht => ?_⟩
        have hmem : t ∈ bl 66 0 a := by
          have hh := e1.symm.trans eL
          have h1 : (L1 ++ v :: L2).take (L1.length + 1) = L1 ++ [v] := by
            rw [List.take_append]; simp [List.take_of_length_le]
          have h2 : t ∈ (bl 66 0 a ++ bl 378 66 (a / 6^66)).take (L1.length + 1) := by rw [← hh, h1]; exact ht
          rw [List.take_append_of_le_length (by omega)] at h2
          exact List.mem_of_mem_take h2
        have hpw := bl_pw 444 0 a (by omega)
        rw [eL] at hpw
        have hx0 : bs 66 + (pq (a / 6^66 % 6)).1 ∈ bl 378 66 (a / 6^66) := List.mem_cons_self ..
        have h1 := (List.pairwise_append.1 hpw).2.2 t hmem _ hx0
        have h2 := pq_r (a / 6^66 % 6)
        generalize pq (a / 6^66 % 6) = pp at h1 h2
        have h3 := (bl_mem 66 0 a (by omega) t hmem).1
        unfold bs at h1 h3; simp at h1 h3; omega
      have famv : Fm9 (hd9 ++ (text L1 ++ showInt v')) := by
        refine ⟨[10], L1 ++ [v'], by simp, ?_, fun t ht => ?_, by simp; omega, fun ys hl => ?_⟩
        · have nd0 : (L1 ++ [v]).Nodup := nd.sublist ((List.Sublist.refl _).append (List.singleton_sublist.2 (List.mem_cons_self ..)))
          rcases hv' with rfl | hv'
          · exact nd0
          · rw [List.nodup_append] at nd0 ⊢
            refine ⟨nd0.1, by simp, fun s hs t ht e => ?_⟩
            rw [List.mem_singleton.1 ht] at e; subst e
            have := (hneg.2 s (List.mem_append_left _ hs)).2; omega
        · rcases List.mem_append.1 ht with h | h
          · have := hneg.2 t (List.mem_append_left _ h); exact ⟨this.1, .inl this.2⟩
          · rw [List.mem_singleton.1 h]
            rcases hv' with rfl | hv'
            · have := hneg.2 v' (List.mem_append_right _ (List.mem_singleton.2 rfl)); exact ⟨this.1, .inl this.2⟩
            · exact ⟨by omega, .inr hv'⟩
        · rw [inp901b (by simp at hl ⊢; omega), text_app (L1 ++ [v']), text_app L1]
          simp [hd9, text, txt]
      have hC := cc9_ok hP (n := 895 - (L1.length + 1) - 3) (by omega)
      have hA : (L1 ++ [v']).Nodup ∧ ∀ t ∈ L1 ++ [v'], -1000 < t ∧ (t < -700 ∨ (-99 ≤ t ∧ t ≤ 99)) ∧ P t = false := by
        have nd0 : (L1 ++ [v]).Nodup := nd.sublist ((List.Sublist.refl _).append (List.singleton_sublist.2 (List.mem_cons_self ..)))
        refine ⟨?_, fun t ht => ?_⟩
        · rcases hv' with rfl | hv'
          · exact nd0
          · rw [List.nodup_append] at nd0 ⊢
            refine ⟨nd0.1, by simp, fun s hs t ht e => ?_⟩
            rw [List.mem_singleton.1 ht] at e; subst e
            have := (hneg.2 s (List.mem_append_left _ hs)).2; omega
        · rcases List.mem_append.1 ht with h | h
          · have := hneg.2 t (List.mem_append_left _ h); exact ⟨this.1, .inl this.2, (val t (List.mem_append_left _ h)).2.2⟩
          · rw [List.mem_singleton.1 h]
            rcases hv' with rfl | hv'
            · have := hneg.2 v' (List.mem_append_right _ (List.mem_singleton.2 rfl)); exact ⟨this.1, .inl this.2, (val v' (by simp)).2.2⟩
            · exact ⟨by omega, .inr hv', hP.small _ hv'.1 hv'.2⟩
      refine ⟨[10], false, L1 ++ [v'], _, ⟨List.nodup_append.2 ⟨hA.1, hC.2.1, fun s hs t ht e => ?_⟩, fun t ht => ?_, by rw [hC.1]; simp; omega, fun n t _ ht => ?_⟩, .inr (.inl rfl), .inr ⟨famv, _, rfl⟩⟩
      · have := hA.2 s hs; have := hC.2.2 t ht; omega
      · rcases List.mem_append.1 ht with h | h
        · have := hA.2 t h; exact ⟨this.1, by omega, this.2.2⟩
        · have := hC.2.2 t h; exact ⟨by omega, by omega, this.2.2.2⟩
      · rw [inp901b (by simp only [List.length_append, hC.1]; simp [sgn, ht]; omega), text_app (L1 ++ [v'] ++ _), text_app (L1 ++ [v']), text_app L1, txt_app, txt_cod]
        simp [sgn, text, txt]

variable {p : List Char} {c : List Nat} {neg : Bool} {A C : List Int}

/-- 만들어진 입력의 수들 -/
def nms (A C : List Int) (neg : Bool) (ns : List Int) : List Int := A ++ sgn neg ns ++ (C ++ [-1000])
theorem mem_nms {ns v} : v ∈ nms A C neg ns ↔ v ∈ A ++ C ∨ v ∈ sgn neg ns ∨ v = -1000 := by
  unfold nms; simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h | h) | h | h) <;> simp [h]
  · rintro ((h | h) | h | h) <;> simp [h]
/-- 다섯 수가 갖추어야 할 것: 비워 둔 수이고 겹치지 않는다 -/
structure Gd (P : Int → Bool) (neg : Bool) (ns : List Int) : Prop where
  len : ns.length = 5
  res : ∀ v ∈ sgn neg ns, P v = true
  nd : (sgn neg ns).Nodup
theorem nms_len {ns} (h : ns.length = 5) : (nms A C neg ns).length = A.length + C.length + 6 := by
  have : (sgn neg ns).length = 5 := by unfold sgn; split; cases ns; simp at h; simpa using h; exact h
  simp [nms, this]; omega

theorem Jt.valid (J : Jt P p c neg A C) (hP : Rsv P) {ns} (hn : Gd P neg ns) : Valid (nms A C neg ns) := by
  have hr := hn.res
  have hl := J.len
  refine ⟨by rw [nms_len hn.len]; omega, by rw [nms_len hn.len]; omega, fun v hv => ?_, ?_⟩
  · rcases mem_nms.1 hv with h | h | h
    · have := J.vals v h; omega
    · have := hP.rng _ (hr v h); omega
    · omega
  · have nd := List.nodup_append.1 J.nd
    unfold nms
    rw [List.nodup_append]
    refine ⟨List.nodup_append.2 ⟨nd.1, hn.nd, fun a ha b hb e => ?_⟩, List.nodup_append.2 ⟨nd.2.1, by simp, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
    · subst e; have := (J.vals a (List.mem_append_left _ ha)).2.2; rw [hr a hb] at this; cases this
    · have := (J.vals a (List.mem_append_right _ ha)).1; rw [List.mem_singleton.1 hb] at e; omega
    · subst e
      rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
      · exact nd.2.2 a ha a hb rfl
      · have := (J.vals a (List.mem_append_left _ ha)).1; rw [List.mem_singleton.1 hb] at this; omega
      · have := (J.vals a (List.mem_append_right _ hb)).2.2; rw [hr a ha] at this; cases this
      · have := hP.rng _ (hr a ha); rw [List.mem_singleton.1 hb] at this; omega

/-- 정답은 `-1` 로 시작한다 -/
theorem Jt.head (J : Jt P p c neg A C) (hP : Rsv P) {ns T} (hn : Gd P neg ns) (ha : Accept (nms A C neg ns) T) : ∃ r, T = '-' :: '1' :: r := by
  obtain ⟨v, hv⟩ := acc ha
  obtain ⟨r, e⟩ := srt_head (l := nms A C neg ns) (m := -1000) (mem_nms.2 (.inr (.inr rfl))) (fun v h' => ((J.valid hP hn).2.2.1 v h').1)
  rw [e, text_cons', show showInt (-1000) = ['-', '1', '0', '0', '0'] by decide] at hv
  rcases T with _ | ⟨a, _ | ⟨b, T⟩⟩
  · unfold nlv at hv; split at hv <;> simp at hv
  · unfold nlv at hv; split at hv <;> simp at hv
  · simp at hv; exact ⟨T, by rw [hv.1, hv.2.1]⟩
/-- 정답이 같으면 다섯 수도 같다 -/
theorem Jt.same (J : Jt P p c neg A C) (hP : Rsv P) {ns ms T} (hn : Gd P neg ns) (hm : Gd P neg ms) (ha : Accept (nms A C neg ns) T) (ha' : Accept (nms A C neg ms) T) :
    ∀ v ∈ sgn neg ns, v ∈ sgn neg ms := by
  intro v h1
  rcases mem_nms.1 (accept_mem ha ha' (J.valid hP hn).2.2.1 (J.valid hP hm).2.2.1 (by rw [nms_len hn.len, nms_len hm.len]) v (mem_nms.2 (.inr (.inl h1)))) with h | h | h
  · have := (J.vals v h).2.2; rw [hn.res v h1] at this; cases this
  · exact h
  · have := hP.rng v (hn.res v h1); omega

/-! ### 7자 풀이의 시작 -/

/-- 앞부분 pfx 를 읽고 o 를 찍은 뒤 빈 큐로 k 에 있다: 뒤에 무엇이 오든 옳은 실행이 여기서 이어진다 -/
structure Rea (g : List (List Char)) (k : Ctl) (pfx o : List Char) : Prop where
  s : k.s = 1 ∨ k.s = 2
  o1 : o.length ≤ 1
  run : ∀ xs, Valid xs → ∀ y, pfx ++ y = inputText xs → ∃ n T, veval wrap64 g n k 21 [] y = some T ∧ Accept xs (o ++ T)

/-- **7자 풀이는 `상` 을 일찍 만나고, 그 자리에서 비워 둔 수들로 이어 갈 수 있다.** `타` 와 `다` 의 증명이 모두 여기서 출발한다. -/
theorem Shp.begin {a : Op} {src : List Char} (B : Shp a src) (hP : Rsv P) (h : Solves wrap64 src) : ∃ k p o c neg A C, Rea (rows src) k p o ∧
    Jt P p c neg A C ∧ (c = [] ∨ c = [10] ∨ (c = [57, 10] ∧ p = [])) ∧ (c = [] ∨ (Fm9 p ∧ ∃ C', C = [200, 202, 204] ++ C')) := by
  obtain ⟨a, ha, ⟨o0, k, w, ho, h5, h6, _, hR, hz⟩, hres⟩ := soon_pick hP h B.len (fun r c ch h h' => B.no_nop h h') B.okay
  obtain ⟨p, o, e1, hp⟩ := rch_prefix B.okay hR
  have e2 : p ++ (w ++ text (bl 378 66 (a / 6^66))) = hd9 ++ text (bl 444 0 a) := by
    have e3 : (p ++ (w ++ text (bl 378 66 (a / 6^66)))) ++ (yy ++ fin1) = (hd9 ++ text (bl 444 0 a)) ++ (yy ++ fin1) := by
      rw [← inp_split ha, ← inp1, e1]; simp
    exact List.append_cancel_right e3
  -- 앞부분의 출력은 한 글자 이하이다
  have ho2 : o.length ≤ 1 := by
    obtain ⟨n, T, e, _⟩ := solve_veval h B.okay _ (valid_ba a 1000 (.inl rfl))
    rw [inp1, inp_split ha] at e
    obtain ⟨m, T', f1, f2⟩ := hz _ _ _ e
    rw [← e2, List.append_assoc] at e
    obtain ⟨m', T2, f3, f4⟩ := hp _ _ _ e
    have := veval_det _ _ _ _ _ _ _ _ f1 f3
    subst this
    rw [← List.append_cancel_right (f2.symm.trans f4)]; exact ho
  have hr : Rea (rows src) k p o := ⟨by omega, ho2, fun xs hv y hy => by
    obtain ⟨n, T, e, hacc⟩ := solve_veval h B.okay _ hv
    rw [← hy] at e
    obtain ⟨m, T', f1, f2⟩ := hp _ _ _ e
    exact ⟨m, T', f1, by rw [← f2]; exact hacc⟩⟩
  obtain ⟨c, neg, A, C, J, h3, hF⟩ := feed_of hP ha hres e2
  exact ⟨k, p, o, c, neg, A, C, hr, J, h3, hF⟩

end Aheui
#print axioms Aheui.feed_of
#print axioms Aheui.Shp.begin
