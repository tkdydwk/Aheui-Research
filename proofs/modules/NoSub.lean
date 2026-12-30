import Choose
/-! # `타` 를 쓰는 7자 풀이는 없다
  고른 입력들(`Joint`)로 `Fam` 을 만들어 `empty_false` 에 넣는다. 탐색의 결론 `Walked` 는 여기서 가정이고, `Walks.lean` 의 `walks_fin` 이 그것이다. -/
namespace Aheui

/-! ### 출력이 같으면 수의 모임도 같다 -/

theorem mem_ins' {x y : Int} : ∀ {l}, x ∈ insertSorted y l ↔ x = y ∨ x ∈ l := by
  intro l; induction l with
  | nil => simp [insertSorted]
  | cons a l ih =>
    unfold insertSorted; split
    · simp
    · rw [List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
theorem mem_srt {x : Int} : ∀ {l}, x ∈ sort l ↔ x ∈ l := by
  intro l; induction l with
  | nil => simp [sort]
  | cons a l ih => unfold sort; rw [mem_ins', ih, List.mem_cons]
theorem len_ins (y : Int) : ∀ l, (insertSorted y l).length = l.length + 1 := by
  intro l; induction l with
  | nil => rfl
  | cons a l ih => unfold insertSorted; split <;> simp [ih]
theorem len_srt : ∀ l, (sort l).length = l.length := by
  intro l; induction l with
  | nil => rfl
  | cons a l ih => unfold sort; rw [len_ins, ih]; rfl
/-- 가장 작은 수가 맨 앞에 온다 -/
theorem srt_head {m : Int} : ∀ {l}, m ∈ l → (∀ x ∈ l, m ≤ x) → ∃ r, sort l = m :: r := by
  intro l; induction l with
  | nil => intro h; cases h
  | cons a l ih =>
    intro h hm
    unfold sort
    by_cases hl : m ∈ l
    · obtain ⟨r, e⟩ := ih hl (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      rw [e]; unfold insertSorted
      split
      · have := hm a (by simp); have e : a = m := by omega
        subst e; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · have e : m = a := by rcases List.mem_cons.1 h with h | h; exact h; exact absurd h hl
      subst e
      cases hs : sort l with
      | nil => exact ⟨[], rfl⟩
      | cons b r =>
        have : m ≤ b := hm b (List.mem_cons_of_mem _ (mem_srt.1 (by rw [hs]; simp)))
        unfold insertSorted; rw [if_pos this]; exact ⟨_, rfl⟩

theorem nl_text : ∀ l, nl (text l) = l.length := by
  intro l; induction l with
  | nil => rfl
  | cons a l ih =>
    rw [text_cons', nl_append, nl_showInt]
    show 0 + nl (['\n'] ++ text l) = _
    rw [nl_append, ih, show nl ['\n'] = 1 from rfl, List.length_cons]; omega

theorem nl_zero {l : List Char} (h : nl l = 0) : '\n' ∉ l := List.count_eq_zero.1 h
theorem split_nl : ∀ {a b r r' : List Char}, '\n' ∉ a → '\n' ∉ b → a ++ '\n' :: r = b ++ '\n' :: r' → a = b ∧ r = r' := by
  intro a; induction a with
  | nil =>
    intro b r r' _ hb h
    cases b with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | cons c b => exact absurd (by rw [← (List.cons.inj h).1]; simp) hb
  | cons c a ih =>
    intro b r r' ha hb h
    cases b with
    | nil => exact absurd (by rw [(List.cons.inj h).1]; simp) ha
    | cons c' b =>
      obtain ⟨e1, e2⟩ := List.cons.inj h
      obtain ⟨e3, e4⟩ := ih (fun h => ha (List.mem_cons_of_mem _ h)) (fun h => hb (List.mem_cons_of_mem _ h)) e2
      exact ⟨by rw [e1, e3], e4⟩

/-- 수의 표기를 되읽는다 -/
def back (l : List Char) : Int := match l with
  | '-' :: l => -(l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat)
  | l => (l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0 : Nat)
theorem back_show {v : Int} (h1 : -1000 ≤ v) (h2 : v ≤ 1000) : back (showInt v) = v := by
  have key : ∀ i : Nat, i < 2001 → back (showInt ((i : Int) - 1000)) = (i : Int) - 1000 := by decide +kernel
  have := key (v + 1000).toNat (by omega)
  rw [show ((v + 1000).toNat : Int) - 1000 = v by omega] at this; exact this

theorem text_all : ∀ l l' : List Int, (∀ v ∈ l, -1000 ≤ v ∧ v ≤ 1000) → (∀ v ∈ l', -1000 ≤ v ∧ v ≤ 1000) → text l = text l' → l = l' := by
  intro l; induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons a l' => have := congrArg nl h; rw [nl_text, nl_text] at this; cases this
  | cons a l ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => have := congrArg nl h; rw [nl_text, nl_text] at this; cases this
    | cons b l' =>
      rw [text_cons', text_cons'] at h
      obtain ⟨e1, e2⟩ := split_nl (nl_zero (nl_showInt a)) (nl_zero (nl_showInt b)) h
      have ha := h1 a (by simp); have hb := h2 b (by simp)
      have : a = b := by rw [← back_show ha.1 ha.2, ← back_show hb.1 hb.2, e1]
      rw [this, ih l' (fun v h => h1 v (List.mem_cons_of_mem _ h)) (fun v h => h2 v (List.mem_cons_of_mem _ h)) e2]

/-- 두 입력에 같은 출력이 옳으면 수의 모임이 같다 -/
theorem accept_mem {xs ys T} (h1 : Accept xs T) (h2 : Accept ys T) (hx : ∀ v ∈ xs, -1000 ≤ v ∧ v ≤ 1000) (hy : ∀ v ∈ ys, -1000 ≤ v ∧ v ≤ 1000)
    (hl : xs.length = ys.length) : ∀ v, v ∈ xs → v ∈ ys := by
  obtain ⟨a, ha⟩ := acc h1
  obtain ⟨b, hb⟩ := acc h2
  have e : a = b := by
    have n1 := congrArg nl ha
    have n2 := congrArg nl hb
    rw [nl_append, nl_text, len_srt] at n1 n2
    cases a <;> cases b <;> simp only [nlv, if_true, Bool.false_eq_true, if_false] at n1 n2 ⊢ <;>
      rw [show nl ['\n'] = 1 from rfl, show nl [] = 0 from rfl] at * <;> omega
  subst e
  have := text_all _ _ (fun v h => hx v (mem_srt.1 h)) (fun v h => hy v (mem_srt.1 h)) (ha.symm.trans hb)
  intro v hv
  exact mem_srt.1 (this ▸ mem_srt.2 hv)

theorem chr_eq {v : Int} {c : Char} (hc : c ≠ '\uFFFD') (h : chr v = c) : v = c.toNat := by
  unfold chr at h; split at h
  · rename_i hv
    have : (Char.ofNat v.toNat).toNat = c.toNat := by rw [h]
    rw [toNat_ofNat hv.2] at this
    omega
  · exact absurd h.symm hc

/-! ### 고른 입력들 -/

variable {src : List Char} {p : List Char} {r0 : Nat} {A C : List Int}

def nums (A C : List Int) (r0 : Nat) (x : Nat → Int) : List Int := A ++ mid x r0 ++ (C ++ [-1000])

theorem mem_nums {x v} : v ∈ nums A C r0 x ↔ v ∈ A ++ C ∨ v ∈ mid x r0 ∨ v = -1000 := by
  unfold nums; simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h | h) | h | h) <;> simp [h]
  · rintro ((h | h) | h | h) <;> simp [h]

/-- 가운데의 수: 자유 숫자로 된 세 자리 수이거나, `-` 까지 읽은 경우의 −1, −3 -/
theorem mem_mid {x v} (h : v ∈ mid x r0) : (r0 = 4 ∧ v = -(x 4 - 48)) ∨ ∃ m < 5, (r0 = 4 → 1 ≤ m) ∧ v = num x m := by
  unfold mid headN at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · split at h
    · exact .inl ⟨by assumption, h⟩
    · exact .inr ⟨0, by decide, fun h' => absurd h' (by assumption), h⟩
  · exact .inr ⟨1, by decide, fun _ => by decide, h⟩
  · exact .inr ⟨2, by decide, fun _ => by decide, h⟩
  · exact .inr ⟨3, by decide, fun _ => by decide, h⟩
  · exact .inr ⟨4, by decide, fun _ => by decide, h⟩
theorem mid_mem {x m} (h : m < 5) (h' : r0 = 4 → 1 ≤ m) : num x m ∈ mid x r0 := by
  unfold mid headN
  match m, h with
  | 0, _ => rw [if_neg (fun e => by have := h' e; omega)]; simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp
  | 4, _ => simp

theorem x4 {x} (hx : On low x) : x 4 = 49 ∨ x 4 = 51 := by have := hx 4; have := low_vals.2.2.1; omega

theorem Joint.valid (J : Joint p r0 A C) {x} (hx : On low x) : Valid (nums A C r0 x) := by
  have rng : ∀ v ∈ nums A C r0 x, -1000 ≤ v ∧ v ≤ 1000 := fun v hv => by
    rcases mem_nums.1 hv with h | h | h
    · have := J.vals v h; omega
    · rcases mem_mid h with ⟨_, h⟩ | ⟨m, _, _, h⟩
      · have := x4 hx; omega
      · have := num_range hx m; omega
    · omega
  have hl := J.len
  refine ⟨by simp [nums, mid]; omega, by simp [nums, mid]; omega, rng, ?_⟩
  have nd := List.nodup_append.1 J.nd
  have hr : Res (-1000) = false := by decide
  -- 가운데의 수는 다른 수와 겹치지 않는다
  have out : ∀ v ∈ mid x r0, v ∉ A ++ C ∧ v ≠ -1000 := fun v h => by
    rcases mem_mid h with ⟨h4, h⟩ | ⟨m, _, _, h⟩
    · have := x4 hx
      refine ⟨fun hm => ?_, by omega⟩
      rcases (J.vals v hm).2.2.2 h4 with h' | h' <;> have := h'.1 <;> have := h'.2 <;> omega
    · have := num_range hx m
      refine ⟨fun hm => ?_, by omega⟩
      have h1 := (J.vals v hm).2.2.1
      rw [h, num_res hx] at h1; cases h1
  have ndm : (mid x r0).Nodup := by
    have ne : ∀ {a b}, a < 5 → b < 5 → a ≠ b → num x a ≠ num x b := fun ha hb hab e => hab (num_inj hx hx ha hb e).1
    have n0 : ∀ b, 1 ≤ b → b < 5 → headN x r0 ≠ num x b := fun b h1 h2 => by
      unfold headN; split
      · have := x4 hx; have := num_range hx b; omega
      · exact ne (by decide) h2 (by omega)
    unfold mid
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨n0 1 (by decide) (by decide), n0 2 (by decide) (by decide), n0 3 (by decide) (by decide), n0 4 (by decide) (by decide)⟩,
      ⟨ne (by decide) (by decide) (by decide), ne (by decide) (by decide) (by decide), ne (by decide) (by decide) (by decide)⟩,
      ⟨ne (by decide) (by decide) (by decide), ne (by decide) (by decide) (by decide)⟩, ne (by decide) (by decide) (by decide)⟩
  unfold nums
  rw [List.nodup_append]
  refine ⟨List.nodup_append.2 ⟨nd.1, ndm, fun a ha b hb e => (out b hb).1 (e ▸ List.mem_append_left _ ha)⟩,
    List.nodup_append.2 ⟨nd.2.1, by simp, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
  · have := (J.vals a (List.mem_append_right _ ha)).1; rw [List.mem_singleton.1 hb] at e; omega
  · subst e
    rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
    · exact nd.2.2 a ha a hb rfl
    · have := (J.vals a (List.mem_append_left _ ha)).1; rw [List.mem_singleton.1 hb] at this; omega
    · exact (out a ha).1 (List.mem_append_right _ hb)
    · exact (out a ha).2 (List.mem_singleton.1 hb)

theorem nums_len (x) : (nums A C r0 x).length = A.length + C.length + 6 := by simp [nums, mid]; omega

/-- 정답이 같으면 자유 숫자도 모두 같다 -/
theorem Joint.det (J : Joint p r0 A C) {x x' T} (hx : On low x) (hx' : On low x') (h : Accept (nums A C r0 x) T) (h' : Accept (nums A C r0 x') T) :
    ∀ i, Free i → r0 ≤ i → i ≤ 20 → x i = x' i := by
  intro i hi h1 h2
  have mem := accept_mem h h' (J.valid hx).2.2.1 (J.valid hx').2.2.1 (by rw [nums_len, nums_len])
  have big : ∀ m < 5, (r0 = 4 → 1 ≤ m) → x (4*m+2) = x' (4*m+2) ∧ x (4*m+3) = x' (4*m+3) ∧ x (4*m+4) = x' (4*m+4) := fun m hm h4 => by
    have rg := num_range hx m
    rcases mem_nums.1 (mem _ (mem_nums.2 (.inr (.inl (mid_mem hm h4))))) with h | h | h
    · have h1 := (J.vals _ h).2.2.1; rw [num_res hx] at h1; cases h1
    · rcases mem_mid h with ⟨_, h⟩ | ⟨m', hm', _, h⟩
      · have := x4 hx'; omega
      · exact (num_inj hx hx' hm hm' h).2
    · omega
  unfold Free at hi
  by_cases h4 : r0 = 4 ∧ i = 4
  · obtain ⟨h4, rfl⟩ := h4
    have hm : -(x 4 - 48) ∈ mid x r0 := by unfold mid headN; rw [if_pos h4]; simp
    have a4 := x4 hx
    rcases mem_nums.1 (mem _ (mem_nums.2 (.inr (.inl hm)))) with h | h | h
    · rcases (J.vals _ h).2.2.2 h4 with h' | h' <;> have := h'.1 <;> have := h'.2 <;> omega
    · rcases mem_mid h with ⟨_, h⟩ | ⟨m', hm', _, h⟩
      · omega
      · have := num_range hx' m'; omega
    · omega
  · have b := big ((i - 2) / 4) (by omega) (fun h => by omega)
    have : i = 4 * ((i-2)/4) + 2 ∨ i = 4 * ((i-2)/4) + 3 ∨ i = 4 * ((i-2)/4) + 4 := by omega
    rcases this with e | e | e
    · rw [e]; exact b.1
    · rw [e]; exact b.2.1
    · rw [e]; exact b.2.2

/-- 정답은 `-1000` 으로 시작한다 -/
theorem Joint.head (J : Joint p r0 A C) {x T} (hx : On low x) (h : Accept (nums A C r0 x) T) : ∃ r, T = '-' :: '1' :: r := by
  obtain ⟨v, hv⟩ := acc h
  obtain ⟨r, e⟩ := srt_head (l := nums A C r0 x) (m := -1000) (mem_nums.2 (.inr (.inr rfl))) (fun v h => ((J.valid hx).2.2.1 v h).1)
  rw [e, text_cons', show showInt (-1000) = ['-', '1', '0', '0', '0'] by decide] at hv
  rcases T with _ | ⟨a, _ | ⟨b, T⟩⟩
  · unfold nlv at hv; split at hv <;> simp at hv
  · unfold nlv at hv; split at hv <;> simp at hv
  · simp at hv; exact ⟨T, by rw [hv.1, hv.2.1]⟩

/-- `상` 을 만나기 전에 o 를 찍었을 때, 그 뒤의 입력들 -/
def Joint.fam (J : Joint p r0 A C) (o : List Char) (ho : o.length ≤ 1) : Fam r0 where
  small := by have := J.r4; omega
  lo := low
  hlo := low_or
  e := if o = [] then 45 else 49
  odd := by split <;> decide
  I := Ip (text (C ++ [-1000]))
  Good := fun x T => Accept (nums A C r0 x) (o ++ T)
  read := fun x hx i _ hi => ⟨_, ip_step _ _ hi, cc_val hx i⟩
  tail := fun x x' _ _ i _ _ h => ip_tail _ h
  first := fun x T hx h => by
    obtain ⟨r, e⟩ := J.head hx h
    rcases o with _ | ⟨c, _ | ⟨c', o⟩⟩
    · have e : T = '-' :: '1' :: r := e
      exact ⟨_, _, e, fun v hv => by rw [if_pos rfl]; exact chr_eq (by decide) hv⟩
    · have e : T = '1' :: r := (List.cons.inj e).2
      exact ⟨_, _, e, fun v hv => by rw [if_neg (by simp)]; exact chr_eq (by decide) hv⟩
    · simp at ho
  det := fun x x' T hx hx' h h' => J.det hx hx' h h'

/-- **`타` 를 쓰는 7자 풀이는 없다.** 탐색의 결론 `Walked` 를 가정한다. 걸음 제한은 없다. -/
theorem no_sub_of (hW : Walked) (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : ¬ Uses src .sub := by
  classical
  intro hs
  have B := shp_of h h7 (.inr rfl) hs
  obtain ⟨a, ha, ⟨o, k, y, hy, hsuf, ho, k1, k2, hR, hz⟩, hres⟩ := early_spare h (Nat.le_trans h7 (by decide)) B.okay
  obtain ⟨p, o2, e1, hp⟩ := rch_prefix B.okay hR
  have e1 : p ++ y = hd9 ++ text (bl 444 0 a) := by
    rw [inp1, inp_split ha, ← List.append_assoc p] at e1
    exact (List.append_cancel_right e1).symm
  -- 앞부분의 출력은 한 글자 이하이다
  have ho2 : o2.length ≤ 1 := by
    obtain ⟨n, T, e, _⟩ := solve_veval h B.okay _ (valid_ba a 1000 (.inl rfl))
    rw [inp1, inp_split ha] at e
    obtain ⟨m, T', f1, f2⟩ := hz _ _ _ e
    rw [← e1, List.append_assoc] at e
    obtain ⟨m', T2, f3, f4⟩ := hp _ _ _ e
    have := veval_det _ _ _ _ _ _ _ _ f1 f3
    subst this
    rw [← List.append_cancel_right (f2.symm.trans f4)]; exact ho
  obtain ⟨r0, A, C, J⟩ := cont_of ha hres hy e1
  let F := J.fam o2 ho2
  have run : ∀ x, ∃ n, On low x → ∃ T, veval wrap64 (rows src) n k 21 [] (F.I x r0) = some T ∧ F.Good x T := fun x => by
    by_cases hx : On low x
    · obtain ⟨n, T, e, hacc⟩ := solve_veval h B.okay _ (J.valid hx)
      have e2 : inputText (nums A C r0 x) = p ++ Ip (text (C ++ [-1000])) x r0 := (J.eq x hx).symm
      rw [e2] at e
      obtain ⟨m, T', f1, f2⟩ := hp _ _ _ e
      refine ⟨m, fun _ => ⟨T', f1, ?_⟩⟩
      show Accept _ (o2 ++ T')
      rw [← f2]; exact hacc
    · exact ⟨0, fun h => absurd h hx⟩
  obtain ⟨N, hN⟩ := Classical.axiomOfChoice run
  have r4 := J.r4
  refine empty_false hW B (4 - r0) r0 F N k (by omega) (by omega) (by omega) fun x hx => ?_
  obtain ⟨T, f1, f2⟩ := hN x hx
  exact ⟨N x, T, Nat.le_refl _, f1, f2⟩

/-- **7자 이하의 풀이는 `다` 를 쓰는 코드뿐이다.** -/
theorem seven_add_only (hW : Walked) (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : Uses src .add := by
  obtain ⟨o, ho, h1, _⟩ := seven_only h h7
  rcases ho with e | e
  · subst e; exact h1 _ (by simp)
  · subst e; exact absurd (h1 _ (by simp)) (no_sub_of hW h h7)

end Aheui
#print axioms Aheui.no_sub_of
#print axioms Aheui.seven_add_only
