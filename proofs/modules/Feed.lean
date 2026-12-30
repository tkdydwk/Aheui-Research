import Pick
import Trail
import Double
/-! # 입력 이어 붙이기 (다)
  `상` 을 만날 때까지 읽은 앞부분 p 뒤에 비워 둔 수 다섯 개를 이어 붙여 올바른 입력을 만든다(`feed_of`).
  p 가 어디서 끊겼든 이어 갈 글자는 세 가지로 시작한다: 새 줄이면 바로 숫자(`-` 까지 읽었으면 첫 수가 음수가 된다), 수를 읽다 말았으면 줄바꿈,
  아무것도 읽지 않았으면 `9⏎`. 맨 끝의 수는 −1000 이라 정답은 늘 `-1` 로 시작한다. -/
namespace Aheui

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
structure Jt (p : List Char) (c : List Nat) (neg : Bool) (A C : List Int) : Prop where
  c3 : c = [] ∨ c = [10] ∨ c = [57, 10]
  nd : (A ++ C).Nodup
  vals : ∀ v ∈ A ++ C, -1000 < v ∧ v < 1000 ∧ Rv v = false
  len : A.length + C.length + 6 ≤ 1000
  eq : ∀ n t, 0 < n → t.length = 4 → p ++ (txt (c ++ cod (n :: t)) ++ text (C ++ [-1000])) = inputText (A ++ sgn neg (n :: t) ++ (C ++ [-1000]))

theorem rv_even (i : Int) (h : i % 2 = 0) : Rv i = false := by
  have key : ∀ n ∈ resv, n % 2 = 1 := by decide
  cases e : Rv i with
  | false => rfl
  | true =>
    have : i.natAbs ∈ resv := by simpa [Rv] using e
    have := key _ this; omega
theorem rv_small {v : Int} (h1 : -99 ≤ v) (h2 : v ≤ 99) : Rv v = false := by
  have key : ∀ n ∈ resv, 100 ≤ n := by decide
  cases e : Rv v with
  | false => rfl
  | true =>
    have : v.natAbs ∈ resv := by simpa [Rv] using e
    have := key _ this; omega
theorem fill_ok2 (n) (h : n ≤ 90) : (fill n).Nodup ∧ (∀ v ∈ fill n, -1000 < v ∧ v < 1000 ∧ Rv v = false) ∧ (fill n).length = n := by
  obtain ⟨h1, h2, h3⟩ := fill_ok n h
  refine ⟨h1, fun v hv => ⟨(h2 v hv).1, (h2 v hv).2.1, rv_even v ?_⟩, h3⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
  omega

theorem neg_show {n : Int} (h : 0 < n) : showInt (-n) = '-' :: showInt n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 1 := ⟨n.toNat - 1, by omega⟩
  rfl

/-- 수의 개수를 다 읽기 전 -/
theorem feed_head {p N C} (h1 : N = C.length + 6) (hN : N ≤ 1000) (hp : p = showNat N) (hC : C.Nodup) (hv : ∀ v ∈ C, -1000 < v ∧ v < 1000 ∧ Rv v = false) : Jt p [10] false [] C := by
  refine ⟨by simp, hC, hv, by simp; omega, fun n t _ ht => ?_⟩
  have e : ([] ++ sgn false (n :: t) ++ (C ++ [-1000]) : List Int).length = N := by simp [sgn, ht]; omega
  unfold inputText
  rw [e, ← hp, txt_app, txt_cod, List.nil_append, show text (sgn false (n :: t) ++ (C ++ [-1000])) = text (n :: t) ++ text (C ++ [-1000]) from text_app _ _, List.append_assoc (txt [10])]; rfl
theorem feed_nil : Jt [] [57, 10] false [] (fill 3) := by
  obtain ⟨h1, h2, h3⟩ := fill_ok2 3 (by decide)
  refine ⟨by simp, h1, h2, by decide, fun n t _ ht => ?_⟩
  have e : ([] ++ sgn false (n :: t) ++ (fill 3 ++ [-1000]) : List Int).length = 9 := by simp [sgn, ht, h3]
  unfold inputText
  rw [e, txt_app, txt_cod, List.nil_append, List.nil_append, show text (sgn false (n :: t) ++ (fill 3 ++ [-1000])) = text (n :: t) ++ text (fill 3 ++ [-1000]) from text_app _ _, List.append_assoc (txt [57, 10])]; rfl

theorem inp901b {xs : List Int} (h : xs.length = 901) : inputText xs = '9' :: '0' :: '1' :: '\n' :: text xs := inp901 h

/-- **어디까지 읽었든 이어 붙일 수 있다.** -/
theorem feed_of {a} (ha : a < 6^444) (hR : ∀ v ∈ ba a, Rv v = false) {p y} (hy : y ≠ []) (h : p ++ y = hd9 ++ text (bl 444 0 a)) : ∃ c neg A C, Jt p c neg A C := by
  have nd : (ba a).Nodup := (bl_pw 450 0 a (by omega)).imp (fun h => by omega)
  have hba := ba_app2 ha
  have l6 : (bl 6 444 0).length = 12 := by rw [bl_len]
  have l444 : (bl 444 0 a).length = 888 := by rw [bl_len]
  have val : ∀ v ∈ ba a, -1000 < v ∧ v < 1000 ∧ Rv v = false := fun v hv => ⟨(ba_mem hv).1, (ba_mem hv).2.1, hR v hv⟩
  rcases p with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, q⟩⟩⟩⟩
  · exact ⟨_, _, _, _, feed_nil⟩
  · obtain ⟨h1, h2, h3⟩ := fill_ok2 3 (by decide)
    cases h
    exact ⟨_, _, _, _, feed_head (N := 9) (C := fill 3) (by rw [h3]) (by decide) (by decide) h1 h2⟩
  · obtain ⟨h1, h2, h3⟩ := fill_ok2 84 (by decide)
    cases h
    exact ⟨_, _, _, _, feed_head (N := 90) (C := fill 84) (by rw [h3]) (by decide) (by decide) h1 h2⟩
  · have e : c1 = '9' ∧ c2 = '0' ∧ c3 = '1' := by
      have : c1 :: c2 :: c3 :: y = '9' :: '0' :: '1' :: '\n' :: text (bl 444 0 a) := h
      simp only [List.cons.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨_, _, _, _, feed_head (N := 901) (C := (ba a).drop 5) (by rw [List.length_drop, bl_len]) (by decide) (by decide)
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
    rcases cut_num hv e3 with rfl | rfl | ⟨v', rfl, hv'⟩
    · -- 줄이 끝난 곳
      have sub : (L1 ++ (v :: (L2 ++ bl 6 444 0)).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append (List.drop_sublist _ _)
      have ld : ((v :: (L2 ++ bl 6 444 0)).drop 5).length + L1.length = 895 := by rw [List.length_drop, List.length_cons, List.length_append, l6]; omega
      refine ⟨[], false, L1, (v :: (L2 ++ bl 6 444 0)).drop 5, by simp, nd.sublist sub, fun t ht => val t (sub.subset ht), by omega, fun n t _ ht => ?_⟩
      rw [inp901b (by simp only [List.length_append]; simp [sgn, ht]; simp at ld; omega), text_app (L1 ++ _), text_app L1, List.nil_append, txt_cod]
      simp [sgn]
    · -- `-` 만 읽은 곳
      have sub : (L1 ++ (L2 ++ bl 6 444 0).drop 4).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append ((List.drop_sublist _ _).cons _)
      have ld : ((L2 ++ bl 6 444 0).drop 4).length + L1.length = 895 := by rw [List.length_drop, List.length_append, l6]; omega
      refine ⟨[], true, L1, (L2 ++ bl 6 444 0).drop 4, by simp, nd.sublist sub, fun t ht => val t (sub.subset ht), by omega, fun n t hn ht => ?_⟩
      rw [inp901b (by simp only [List.length_append]; simp [sgn, ht]; simp at ld; omega), text_app (L1 ++ _), text_app L1, List.nil_append, txt_cod]
      show _ = '9' :: '0' :: '1' :: '\n' :: (text L1 ++ text (-n :: t) ++ _)
      rw [text_cons' (-n), text_cons' n, neg_show hn]; simp
    · -- 수 하나를 읽다 만 곳: 거기서 줄을 끝낸다
      have sub : (L1 ++ v :: (L2 ++ bl 6 444 0).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0)) := (List.Sublist.refl _).append ((List.drop_sublist _ _).cons₂ _)
      have sub2 : (L1 ++ (L2 ++ bl 6 444 0).drop 5).Sublist (L1 ++ v :: (L2 ++ bl 6 444 0).drop 5) := (List.Sublist.refl _).append (List.sublist_cons_self _ _)
      have ld : ((L2 ++ bl 6 444 0).drop 5).length + L1.length = 894 := by rw [List.length_drop, List.length_append, l6]; omega
      have nd1 := nd.sublist sub
      refine ⟨[10], false, L1 ++ [v'], (L2 ++ bl 6 444 0).drop 5, by simp, ?_, fun t ht => ?_, by simp at ld ⊢; omega, fun n t _ ht => ?_⟩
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
      · have hv2 : -1000 < v' ∧ v' < 1000 ∧ Rv v' = false := by
          rcases hv' with rfl | hv'
          · exact val _ (by simp)
          · exact ⟨by omega, by omega, rv_small hv'.1 hv'.2⟩
        have : t = v' ∨ t ∈ L1 ++ (L2 ++ bl 6 444 0).drop 5 := by
          simp only [List.mem_append, List.mem_singleton] at ht ⊢
          rcases ht with (h | h) | h
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        rcases this with rfl | h
        · exact hv2
        · exact val t (sub.subset (sub2.subset h))
      · rw [inp901b (by simp only [List.length_append]; simp [sgn, ht]; simp at ld; omega), text_app (L1 ++ [v'] ++ _), text_app (L1 ++ [v']), text_app L1, txt_app, txt_cod]
        simp [sgn, text, txt]

/-! ### 입력들의 모임 -/

/-- 증명서의 입력을 수로 적은 목록이 갖추어야 할 것 -/
def libOk (L : List (List Int)) : Bool :=
  L.all (fun ns => ns.length == 5 && ns.all (fun v => decide (0 < v) && Rv v) && (cod ns).all (fun a => decide (a < 1000)) &&
    [false, true].all (fun neg => decide (sgn neg ns).Nodup)) &&
  L.all fun ns => L.all fun ms => [false, true].all fun neg => ns == ms || (sgn neg ns).any fun v => !(sgn neg ms).contains v

theorem libOk_1 {L ns} (h : libOk L = true) (hn : ns ∈ L) : ns.length = 5 ∧ (∀ v ∈ ns, 0 < v ∧ Rv v = true) ∧ Ch (cod ns) ∧ ∀ neg, (sgn neg ns).Nodup := by
  unfold libOk at h; rw [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.1 ns hn
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, fun v hv => h.1.1.2 v hv, fun a ha => h.1.2 a ha, fun neg => h.2 neg (by cases neg <;> simp)⟩
theorem libOk_2 {L ns ms} (h : libOk L = true) (hn : ns ∈ L) (hm : ms ∈ L) (hne : ns ≠ ms) (neg) : ∃ v ∈ sgn neg ns, v ∉ sgn neg ms := by
  unfold libOk at h; rw [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h.2 ns hn) ms hm) neg (by cases neg <;> simp)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (by simpa using h) hne
  · obtain ⟨v, h1, h2⟩ := List.any_eq_true.1 h
    exact ⟨v, h1, by simpa using h2⟩

theorem sgn_rv {ns : List Int} (h : ∀ v ∈ ns, 0 < v ∧ Rv v = true) (neg) : ∀ v ∈ sgn neg ns, Rv v = true := by
  intro v hv
  unfold sgn at hv
  split at hv
  · cases ns with
    | nil => cases hv
    | cons n t =>
      rcases List.mem_cons.1 hv with rfl | hv
      · have := (h n (by simp)).2; simpa [Rv] using this
      · exact (h v (by simp [hv])).2
  · exact (h v hv).2
theorem rv_range {v : Int} (h : Rv v = true) : -1000 < v ∧ v < 1000 := by
  have key : ∀ n ∈ resv, n < 1000 := by decide
  have : v.natAbs ∈ resv := by simpa [Rv] using h
  have := key _ this; omega

variable {p : List Char} {c : List Nat} {neg : Bool} {A C : List Int} {L : List (List Int)}

/-- 만들어진 입력의 수들 -/
def nms (A C : List Int) (neg : Bool) (ns : List Int) : List Int := A ++ sgn neg ns ++ (C ++ [-1000])
theorem mem_nms {ns v} : v ∈ nms A C neg ns ↔ v ∈ A ++ C ∨ v ∈ sgn neg ns ∨ v = -1000 := by
  unfold nms; simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h | h) | h | h) <;> simp [h]
  · rintro ((h | h) | h | h) <;> simp [h]
theorem nms_len {ns} (h : ns.length = 5) : (nms A C neg ns).length = A.length + C.length + 6 := by
  have : (sgn neg ns).length = 5 := by unfold sgn; split; cases ns; simp at h; simpa using h; exact h
  simp [nms, this]; omega

theorem Jt.valid (J : Jt p c neg A C) (hL : libOk L = true) {ns} (hn : ns ∈ L) : Valid (nms A C neg ns) := by
  obtain ⟨h1, h2, _, h4⟩ := libOk_1 hL hn
  have hr := sgn_rv h2 neg
  have hl := J.len
  refine ⟨by rw [nms_len h1]; omega, by rw [nms_len h1]; omega, fun v hv => ?_, ?_⟩
  · rcases mem_nms.1 hv with h | h | h
    · have := J.vals v h; omega
    · have := rv_range (hr v h); omega
    · omega
  · have nd := List.nodup_append.1 J.nd
    unfold nms
    rw [List.nodup_append]
    refine ⟨List.nodup_append.2 ⟨nd.1, h4 neg, fun a ha b hb e => ?_⟩, List.nodup_append.2 ⟨nd.2.1, by simp, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
    · subst e; have := (J.vals a (List.mem_append_left _ ha)).2.2; rw [hr a hb] at this; cases this
    · have := (J.vals a (List.mem_append_right _ ha)).1; rw [List.mem_singleton.1 hb] at e; omega
    · subst e
      rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
      · exact nd.2.2 a ha a hb rfl
      · have := (J.vals a (List.mem_append_left _ ha)).1; rw [List.mem_singleton.1 hb] at this; omega
      · have := (J.vals a (List.mem_append_right _ hb)).2.2; rw [hr a ha] at this; cases this
      · have := rv_range (hr a ha); rw [List.mem_singleton.1 hb] at this; omega

theorem cod_inj {ns ms : List Int} (h1 : ∀ v ∈ ns, -1000 ≤ v ∧ v ≤ 1000) (h2 : ∀ v ∈ ms, -1000 ≤ v ∧ v ≤ 1000) (e : cod ns = cod ms) : ns = ms := by
  have := congrArg txt e
  rw [txt_cod, txt_cod] at this
  exact text_all _ _ h1 h2 this

theorem show_c : ∀ f n, ∀ c ∈ showNatAux f n, c.toNat % 32 ≠ 0 ∧ c.toNat < 1000 := by
  have hd : ∀ k, (digit k).toNat % 32 ≠ 0 ∧ (digit k).toNat < 1000 := by intro k; unfold digit; split <;> decide
  intro f; induction f with
  | zero => intro n c h; simp [showNatAux] at h; subst h; exact hd _
  | succ f ih =>
    intro n c h; simp only [showNatAux] at h; split at h
    · simp at h; subst h; exact hd _
    · rcases List.mem_append.1 h with h | h
      · exact ih _ c h
      · simp at h; subst h; exact hd _
theorem okc_text (xs : List Int) : Okc (text xs) := by
  intro c h
  obtain ⟨y, _, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h
  · cases y with
    | ofNat n => exact show_c _ _ c h
    | negSucc n =>
      rcases List.mem_cons.1 h with e | e
      · subst e; decide
      · exact show_c _ _ c e
  · simp at h; subst h; decide

/-- `상` 을 만나기 전에 o 를 찍었을 때, 그 뒤의 입력들 -/
def Jt.fz (J : Jt p c neg A C) (hL : libOk L = true) (o : List Char) (ho : o.length ≤ 1) : Fz where
  Z := fun z => ∃ ns ∈ L, z = cod ns
  R := text (C ++ [-1000])
  Ans := fun z T => ∃ ns ∈ L, z = cod ns ∧ Accept (nms A C neg ns) (o ++ T)
  ch := by rintro _ ⟨ns, h, rfl⟩; exact (libOk_1 hL h).2.2.1
  sg := by
    rintro z T _ ⟨ns, h, rfl, ha⟩
    obtain ⟨v, hv⟩ := acc ha
    obtain ⟨r, e⟩ := srt_head (l := nms A C neg ns) (m := -1000) (mem_nms.2 (.inr (.inr rfl))) (fun v h' => ((J.valid hL h).2.2.1 v h').1)
    rw [e, text_cons', show showInt (-1000) = ['-', '1', '0', '0', '0'] by decide] at hv
    rcases o with _ | ⟨c, _ | ⟨c', o⟩⟩
    · rcases T with _ | ⟨a, T⟩
      · unfold nlv at hv; split at hv <;> simp at hv
      · simp at hv; exact ⟨a, T, rfl, .inl hv.1⟩
    · rcases T with _ | ⟨a, T⟩
      · unfold nlv at hv; split at hv <;> simp at hv
      · simp at hv; exact ⟨a, T, rfl, .inr hv.2.1⟩
    · simp at ho
  dif := by
    rintro z z' T _ _ hne ⟨ns, h, rfl, ha⟩ ⟨ms, h', rfl, ha'⟩
    have hne : ns ≠ ms := fun e => hne (by rw [e])
    obtain ⟨v, h1, h2⟩ := libOk_2 hL h h' hne neg
    have l1 := (libOk_1 hL h).1; have l2 := (libOk_1 hL h').1
    have := accept_mem ha ha' (J.valid hL h).2.2.1 (J.valid hL h').2.2.1 (by rw [nms_len l1, nms_len l2]) v (mem_nms.2 (.inr (.inl h1)))
    have hr := sgn_rv (libOk_1 hL h).2.1 neg v h1
    rcases mem_nms.1 this with h | h | h
    · have := (J.vals v h).2.2; rw [hr] at this; cases this
    · exact h2 h
    · have := rv_range hr; omega

end Aheui
#print axioms Aheui.feed_of
