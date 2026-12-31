import Tight
import Trash
/-! # 산술이 `타` 뿐이고 서로 다른 값이 읽은 글자보다 많아지지 않으면 풀이가 없다
  입력은 `near_sel` 의 앞부분, 자리마다 2 를 고를 수 있는 세 자리 수 100개(`num`), 채움 수, 맨 뒤의 두 수(-1000 과 11, 또는 -600 과 100)의 차례이다.
  가운데의 100개에는 자유로운 글자가 300개, 상수(줄바꿈)가 100개뿐이다. -/
namespace Aheui.Wall

/-! ### 자유로운 세 자리 수 -/

/-- m 번째 수. 세 자리가 저마다 두 값 가운데 하나이다. -/
def num (m : Nat) (a b c : Bool) : Int := 100 * (2 + 2 * (m / 25 : Nat) + bit a) + 10 * (2 * (m / 5 % 5 : Nat) + bit b) + (2 * (m % 5 : Nat) + bit c)
def dg (m d : Nat) : Int := if d = 0 then 50 + 2 * (m / 25 : Nat) else if d = 1 then 48 + 2 * (m / 5 % 5 : Nat) else 48 + 2 * (m % 5 : Nat)
theorem num_ok : ∀ m < 100, ∀ a b c, (showInt (num m a b c)).length = 3 ∧ rdc (showInt (num m a b c) ++ ['\n']) 0 = dg m 0 + bit a ∧ rdc (showInt (num m a b c) ++ ['\n']) 1 = dg m 1 + bit b ∧
    rdc (showInt (num m a b c) ++ ['\n']) 2 = dg m 2 + bit c ∧ rdc (showInt (num m a b c) ++ ['\n']) 3 = 10 := by decide +kernel
theorem num_rng {m a b c} (h : m < 100) : 200 ≤ num m a b c ∧ num m a b c ≤ 999 := by
  have := bit_rng a; have := bit_rng b; have := bit_rng c; unfold num; omega
theorem num_inj {m a b c m' a' b' c'} (h : m < 100) (h' : m' < 100) (e : num m a b c = num m' a' b' c') : m = m' ∧ a = a' ∧ b = b' ∧ c = c' := by
  have bi : ∀ {x x' : Bool}, bit x = bit x' → x = x' := fun {x x'} => by cases x <;> cases x' <;> decide
  have := bit_rng a; have := bit_rng b; have := bit_rng c; have := bit_rng a'; have := bit_rng b'; have := bit_rng c'
  unfold num at e
  exact ⟨by omega, bi (by omega), bi (by omega), bi (by omega)⟩

/-- 자리 s 부터의 글자로 정해지는 수 100개 -/
def reg (s : Nat) (y : Nat → Bool) : List Int := (List.range 100).map fun m => num m (y (s + 4*m)) (y (s + 4*m + 1)) (y (s + 4*m + 2))
theorem reg_mem {s y v} : v ∈ reg s y ↔ ∃ m < 100, v = num m (y (s + 4*m)) (y (s + 4*m + 1)) (y (s + 4*m + 2)) := by
  simp [reg, eq_comm]
theorem reg_nd {s y} : (reg s y).Nodup := by
  unfold reg List.Nodup; rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := 100))
  intro a b ha hb h e
  exact h (num_inj (List.mem_range.1 ha) (List.mem_range.1 hb) e).1

/-- 길이가 4 인 줄을 이은 것 -/
theorem four {f : Nat → List Char} : ∀ n, (∀ m < n, (f m).length = 4) → ((List.range n).flatMap f).length = 4 * n ∧ ∀ m d, m < n → d < 4 → ((List.range n).flatMap f)[4*m+d]? = (f m)[d]? := by
  intro n; induction n with
  | zero => intro _; exact ⟨rfl, fun m d h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun m hm => h m (by omega)
    have hn := h n (by omega)
    rw [List.range_succ, List.flatMap_append, show List.flatMap f [n] = f n by simp]
    refine ⟨by rw [List.length_append, h1, hn]; omega, fun m d hm hd => ?_⟩
    by_cases e : m = n
    · subst e; rw [List.getElem?_append_right (by omega), h1, show 4*m+d-4*m = d by omega]
    · rw [List.getElem?_append_left (by omega)]; exact h2 m d (by omega) hd
theorem rdc_get {a b : List Char} {i i'} (h : a[i]? = b[i']?) : rdc a i = rdc b i' := by unfold rdc; rw [h]
theorem reg_txt {s y} : (text (reg s y)).length = 400 ∧ ∀ m d, m < 100 → d < 4 → rdc (text (reg s y)) (4*m+d) = if d = 3 then 10 else dg m d + bit (y (s + 4*m + d)) := by
  have e : text (reg s y) = (List.range 100).flatMap fun m => showInt (num m (y (s + 4*m)) (y (s + 4*m + 1)) (y (s + 4*m + 2))) ++ ['\n'] := by
    simp [text, reg, List.flatMap_map]
  obtain ⟨h1, h2⟩ := four (f := fun m => showInt (num m (y (s + 4*m)) (y (s + 4*m + 1)) (y (s + 4*m + 2))) ++ ['\n']) 100 fun m hm => by
    have := (num_ok m hm (y (s + 4*m)) (y (s + 4*m + 1)) (y (s + 4*m + 2))).1; simp [this]
  rw [e]
  refine ⟨h1, fun m d hm hd => ?_⟩
  rw [rdc_get (h2 m d hm hd)]
  obtain ⟨_, a, b, c, z⟩ := num_ok m hm (y (s + 4*m)) (y (s + 4*m + 1)) (y (s + 4*m + 2))
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact z

/-! ### 입력 -/

/-- 채움 수 -/
def pad : List Int := (((List.range 1118).map fun n : Nat => (199 : Int) - n).filter fun v => decide (v ≠ 11 ∧ v ≠ 100 ∧ v ≠ -600)).take 799
theorem pad_ok : pad.length = 799 ∧ ∀ v ∈ pad, -918 ≤ v ∧ v ≤ 199 ∧ v ≠ 11 ∧ v ≠ 100 ∧ v ≠ -600 := by decide +kernel
theorem pad_nd : pad.Nodup := by
  unfold pad; refine List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist List.filter_sublist ?_)
  unfold List.Nodup; rw [List.pairwise_map]
  exact List.Pairwise.imp (by intro a b h e; omega) (List.nodup_range (n := 1118))
def tl (e : Bool) : List Int := if e then [-1000, 11] else [-600, 100]

/-- 입력으로 넣는 수. A 는 `상` 을 지날 때까지 읽은 수이다. -/
def xsW (A : List Int) (s : Nat) (y : Nat → Bool) (e : Bool) : List Int := A ++ (reg s y ++ (pad.take (799 - A.length) ++ tl e))

/-- `near_sel` 의 앞부분이 갖추는 성질 -/
structure Pre (A : List Int) : Prop where
  len : A.length ≤ 40
  rng : ∀ v ∈ A, -999 ≤ v ∧ v ≤ -919
  nd : A.Nodup
variable {A : List Int} {s : Nat} {y : Nat → Bool} {e : Bool}

theorem xsW_len (h : Pre A) : (xsW A s y e).length = 901 := by
  have := h.len; have := pad_ok.1
  unfold xsW reg tl; cases e <;> simp <;> omega
theorem xsW_mem {v} : v ∈ xsW A s y e → v ∈ A ∨ v ∈ reg s y ∨ (-918 ≤ v ∧ v ≤ 199 ∧ v ≠ 11 ∧ v ≠ 100 ∧ v ≠ -600) ∨ v ∈ tl e := fun h => by
  rcases List.mem_append.1 h with h | h
  · exact .inl h
  rcases List.mem_append.1 h with h | h
  · exact .inr (.inl h)
  rcases List.mem_append.1 h with h | h
  · exact .inr (.inr (.inl (pad_ok.2 v (List.mem_of_mem_take h))))
  · exact .inr (.inr (.inr h))
theorem reg_rng {v} (h : v ∈ reg s y) : 200 ≤ v ∧ v ≤ 999 := by obtain ⟨m, hm, rfl⟩ := reg_mem.1 h; exact num_rng hm
theorem tl_mem {v} (h : v ∈ tl e) : v = -1000 ∨ v = 11 ∨ v = -600 ∨ v = 100 := by
  cases e <;> simp [tl] at h <;> rcases h with h | h <;> simp [h]
theorem xsW_valid (h : Pre A) : Valid (xsW A s y e) := by
  refine ⟨by rw [xsW_len h]; omega, by rw [xsW_len h]; omega, fun v hv => ?_, ?_⟩
  · rcases xsW_mem hv with q | q | q | q
    · have := h.rng v q; omega
    · have := reg_rng q; omega
    · omega
    · have := tl_mem q; omega
  · unfold xsW
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨h.nd, ⟨reg_nd, ⟨pad_nd.sublist (List.take_sublist _ _), by cases e <;> decide, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩, fun a ha b hb e => ?_⟩
    · have := pad_ok.2 a (List.mem_of_mem_take ha); have := tl_mem hb; omega
    · have := reg_rng ha
      rcases List.mem_append.1 hb with hb | hb
      · have := pad_ok.2 b (List.mem_of_mem_take hb); omega
      · have := tl_mem hb; omega
    · have := h.rng a ha
      rcases List.mem_append.1 hb with hb | hb
      · have := reg_rng hb; omega
      rcases List.mem_append.1 hb with hb | hb
      · have := pad_ok.2 b (List.mem_of_mem_take hb); omega
      · have := tl_mem hb; omega

/-- `상` 뒤의 입력. rl 은 읽던 줄의 나머지이다. -/
def inpW (A : List Int) (rl : List Char) (y : Nat → Bool) (e : Bool) : List Char := rl ++ (text (reg rl.length y) ++ (text (pad.take (799 - A.length)) ++ text (tl e)))
theorem xsW_inp (h : Pre A) {c rl : List Char} (hc : c ++ rl = hd9 ++ text A) : inputText (xsW A rl.length y e) = c ++ inpW A rl y e := by
  have s : showNat 901 = ['9', '0', '1'] := by decide
  unfold inputText inpW; rw [xsW_len h, s, ← List.append_assoc c, hc]
  simp [xsW, text_app, hd9]

theorem neg_two : ∀ n : Nat, n < 1000 → 599 < n → ∃ d r, showInt (-(n : Int)) = '-' :: d :: r ∧ d ≠ '1' ∧ 2 ≤ r.length := by
  have : ∀ n : Nat, n < 1000 → 599 < n → (showInt (-(n : Int))).take 1 = ['-'] ∧ (showInt (-(n : Int))).length = 4 ∧ ((showInt (-(n : Int))).drop 1).take 1 ≠ ['1'] := by decide +kernel
  intro n h h'
  obtain ⟨a, b, c⟩ := this n h h'
  generalize showInt (-(n : Int)) = l at a b c
  rcases l with _ | ⟨x, _ | ⟨z, l⟩⟩
  · simp at b
  · simp at b
  · simp at a b c; exact ⟨z, l, by rw [a], c, by omega⟩

/-- 이 입력은 `Fam` 이다. -/
noncomputable def famW (A : List Int) (rl : List Char) (h : Pre A) (hr : ∀ x ∈ rl, x.toNat ≤ 57) : Fam where
  inp := inpW A rl
  Ac y e T := Accept (xsW A rl.length y e) T
  Fr i := rl.length ≤ i ∧ i < rl.length + 400 ∧ (i - rl.length) % 4 ≠ 3
  i1 := rl.length + 400
  v i := dg ((i - rl.length) / 4) ((i - rl.length) % 4)
  kk i := if i < rl.length then rdc rl i else 10
  free := fun {i} hi => by
    obtain ⟨h1, h2, h3⟩ := hi
    refine ⟨h2, by unfold dg; split <;> (try split) <;> omega, by unfold dg; split <;> (try split) <;> omega, fun y e => ?_⟩
    have q := reg_txt (s := rl.length) (y := y)
    have : (inpW A rl y e)[i]? = (text (reg rl.length y))[4 * ((i - rl.length) / 4) + (i - rl.length) % 4]? := by
      unfold inpW; rw [List.getElem?_append_right h1, List.getElem?_append_left (by omega)]; congr 1; omega
    rw [rdc_get this, q.2 _ _ (by omega) (by omega), if_neg h3]; congr 3; omega
  con := fun {i} hi hf => by
    by_cases h1 : i < rl.length
    · simp only [if_pos h1]
      refine ⟨?_, ?_, fun y e => rdc_get (by unfold inpW; rw [List.getElem?_append_left h1])⟩
      · unfold rdc; rw [List.getElem?_eq_getElem h1]; simp only; omega
      · unfold rdc; rw [List.getElem?_eq_getElem h1]; have := hr _ (List.getElem_mem h1); simp only; omega
    · simp only [if_neg h1]
      refine ⟨by omega, by omega, fun y e => ?_⟩
      have h3 : (i - rl.length) % 4 = 3 := Classical.byContradiction fun h => hf ⟨by omega, hi, h⟩
      have q := reg_txt (s := rl.length) (y := y)
      have : (inpW A rl y e)[i]? = (text (reg rl.length y))[4 * ((i - rl.length) / 4) + (i - rl.length) % 4]? := by
        unfold inpW; rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]; congr 1; omega
      rw [rdc_get this, q.2 _ _ (by omega) (by omega), if_pos h3]
  late := fun {i} hi y y' e => by
    have q := (reg_txt (s := rl.length) (y := y)).1
    have q' := (reg_txt (s := rl.length) (y := y')).1
    refine rdc_get ?_
    unfold inpW
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega : (text (reg rl.length y)).length ≤ _), List.getElem?_append_right (by omega : rl.length ≤ i), List.getElem?_append_right (by omega : (text (reg rl.length y')).length ≤ _), q, q']
  apart := fun {y y' e T} a a' i hi => by
    obtain ⟨h1, h2, h3⟩ := hi
    have hm : (i - rl.length) / 4 < 100 := by omega
    have := accept_mem a a' (xsW_valid h).2.2.1 (xsW_valid h).2.2.1 (by rw [xsW_len h, xsW_len h]) _
      (List.mem_append_right _ (List.mem_append_left _ (reg_mem.2 ⟨_, hm, rfl⟩)))
    have r := num_rng (a := y (rl.length + 4*((i - rl.length) / 4))) (b := y (rl.length + 4*((i - rl.length) / 4) + 1)) (c := y (rl.length + 4*((i - rl.length) / 4) + 2)) hm
    have : num ((i - rl.length) / 4) (y (rl.length + 4*((i - rl.length) / 4))) (y (rl.length + 4*((i - rl.length) / 4) + 1)) (y (rl.length + 4*((i - rl.length) / 4) + 2)) ∈ reg rl.length y' := by
      rcases xsW_mem this with q | q | q | q
      · have := h.rng _ q; omega
      · exact q
      · omega
      · have := tl_mem q; omega
    obtain ⟨m, m1, m2⟩ := reg_mem.1 this
    obtain ⟨rfl, b1, b2, b3⟩ := num_inj hm m1 m2
    have : (i - rl.length) % 4 = 0 ∨ (i - rl.length) % 4 = 1 ∨ (i - rl.length) % 4 = 2 := by omega
    rcases this with d | d | d
    · rwa [show rl.length + 4*((i - rl.length) / 4) = i by omega] at b1
    · rwa [show rl.length + 4*((i - rl.length) / 4) + 1 = i by omega] at b2
    · rwa [show rl.length + 4*((i - rl.length) / 4) + 2 = i by omega] at b3
  one := fun {y T} a => by
    have hm : (-1000 : Int) ∈ xsW A rl.length y true := by simp [xsW, tl]
    obtain ⟨x, v, r, h1, h2, h4⟩ := acc_min a (fun h => by rw [h] at hm; cases hm)
    have := h2 _ hm
    have := (xsW_valid h).2.2.1 x h1
    rw [show x = -1000 by omega, show showInt (-1000) = ['-', '1', '0', '0', '0'] by decide] at h4
    exact cut_two h4 (by simp)
  two := fun {y T} a => by
    have hm : (-600 : Int) ∈ xsW A rl.length y false := by simp [xsW, tl]
    obtain ⟨x, v, r, h1, h2, h4⟩ := acc_min a (fun h => by rw [h] at hm; cases hm)
    have := h2 _ hm
    have : -999 ≤ x := by
      rcases xsW_mem h1 with q | q | q | q
      · exact (h.rng x q).1
      · have := reg_rng q; omega
      · omega
      · simp [tl] at q; omega
    obtain ⟨d, q, hq, hd, hl⟩ := neg_two x.natAbs (by omega) (by omega)
    rw [show -(x.natAbs : Int) = x by omega] at hq
    rw [hq] at h4
    obtain ⟨r', hr'⟩ := cut_two h4 (by simp; omega)
    exact ⟨d, r', hr', hd⟩

/-! ### 합치기 -/

/-- c 가 줄 가운데에서 끝나면 그 줄만 마저 읽는다. -/
theorem line_cut {c : List Char} : ∀ {L : List Int} {r}, (∀ v ∈ L, -999 ≤ v ∧ v ≤ -919) → c ++ r = text L → ∃ A rl, A <+: L ∧ c ++ rl = text A ∧ rl.length ≤ 5 ∧ ∀ x ∈ rl, x.toNat ≤ 57 := by
  have ch : ∀ n : Nat, n < 1000 → 918 < n → (showInt (-(n : Int))).length = 4 ∧ ∀ x ∈ showInt (-(n : Int)), x.toNat ≤ 57 := by decide +kernel
  suffices ∀ (L : List Int) c r, (∀ v ∈ L, -999 ≤ v ∧ v ≤ -919) → c ++ r = text L → ∃ A rl, A <+: L ∧ c ++ rl = text A ∧ rl.length ≤ 5 ∧ ∀ x ∈ rl, x.toNat ≤ 57 from fun {L r} => this L c r
  intro L; induction L with
  | nil =>
    intro c r _ h
    have : c = [] := (List.append_eq_nil_iff.1 (h.trans rfl)).1
    subst this; exact ⟨[], [], List.prefix_refl _, rfl, by simp, fun _ h => by cases h⟩
  | cons v L ih =>
    intro c r hv h
    have h1 := hv v (List.mem_cons_self ..)
    obtain ⟨l1, l2⟩ := ch v.natAbs (by omega) (by omega)
    rw [show -(v.natAbs : Int) = v by omega] at l1 l2
    rw [text_cons', show showInt v ++ '\n' :: text L = (showInt v ++ ['\n']) ++ text L by simp] at h
    rcases List.append_eq_append_iff.1 h with ⟨t, t1, t2⟩ | ⟨t, t1, t2⟩
    · refine ⟨[v], t, ⟨L, rfl⟩, by rw [← t1]; simp [text], ?_, fun x hx => ?_⟩
      · have := congrArg List.length t1; simp [l1] at this; omega
      · have : x ∈ showInt v ++ ['\n'] := by rw [t1]; exact List.mem_append_right _ hx
        rcases List.mem_append.1 this with q | q
        · exact l2 x q
        · rw [List.mem_singleton.1 q]; decide
    · obtain ⟨A, rl, a1, a2, a3, a4⟩ := ih t r (fun x hx => hv x (List.mem_cons_of_mem _ hx)) t2.symm
      refine ⟨v :: A, rl, ?_, ?_, a3, a4⟩
      · obtain ⟨z, rfl⟩ := a1; exact ⟨z, rfl⟩
      · rw [t1, List.append_assoc, a2, text_cons']; simp

theorem head_cut {c r : List Char} {L} (hv : ∀ v ∈ L, -999 ≤ v ∧ v ≤ -919) (h : c ++ r = hd9 ++ text L) : ∃ A rl, A <+: L ∧ c ++ rl = hd9 ++ text A ∧ rl.length ≤ 5 ∧ ∀ x ∈ rl, x.toNat ≤ 57 := by
  rcases List.append_eq_append_iff.1 h with ⟨t, t1, t2⟩ | ⟨t, t1, t2⟩
  · refine ⟨[], t, ⟨L, rfl⟩, by rw [← t1]; simp [text], ?_, fun x hx => ?_⟩
    · have := congrArg List.length t1; simp [hd9] at this; omega
    · have : x ∈ hd9 := by rw [t1]; exact List.mem_append_right _ hx
      simp [hd9] at this; rcases this with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨A, rl, a1, a2, a3, a4⟩ := line_cut hv t2.symm
    exact ⟨A, rl, a1, by rw [t1, List.append_assoc, a2], a3, a4⟩

variable {src : List Char}

/-- src 는 어떤 풀이에서 싸 를 `마` 로 바꾼 것이다. 싸 가 없는 풀이는 바꿀 것이 없으므로 그 자신이다(`Solves.m`). -/
def SolM (src : List Char) : Prop := ∃ s0, Solves wrap64 s0 ∧ src = s0.map (Trash.tr 0)
theorem Solves.m (h : Solves wrap64 src) {A} (hok : ∀ k, Okq A (fetch (rows src) k)) : SolM src := by
  refine ⟨src, h, ?_⟩
  have : ∀ c ∈ src, Trash.tr 0 c = c := fun c hc => by
    refine if_neg fun hm => ?_
    obtain ⟨p, ch, a, b⟩ := hasop_of_uses (src := src) (o := .mov 0) (by decide) ⟨c, hc, hm⟩
    have := hok ⟨p.1, p.2, .up, 1⟩
    unfold fetch at this; simp only [a, b] at this
    rcases this with (e | e | e | e | e | e | e | e | ⟨_, e⟩) | e <;> first | (cases e; done) | (simp [arith] at e)
  exact ((List.map_congr_left this).trans (List.map_id src)).symm
/-- 큐를 고른 뒤에는 싸 와 `마` 가 같다. -/
theorem veval_tr {s0 : List Char} {A} (hok : ∀ k, Okn A (fetch (rows s0) k)) : ∀ n k l i, veval wrap64 (rows (s0.map (Trash.tr 0))) n k 21 l i = veval wrap64 (rows s0) n k 21 l i := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k l i
    have e1 : vexec wrap64 (fetch (rows (s0.map (Trash.tr 0))) k) 21 l i = vexec wrap64 (fetch (rows s0) k) 21 l i := by
      rw [Trash.fetch_tr]; split
      · rename_i e; rw [e]; cases l <;> rfl
      · rfl
    simp only [veval, e1]
    cases e : vexec wrap64 (fetch (rows s0) k) 21 l i with
    | halt => rfl
    | stuck => rfl
    | ok f o s l' i' =>
      obtain rfl : s = 21 := by
        rcases hok k with h | h
        · exact st_21 h e
        · rw [h] at e; cases l <;> cases e <;> rfl
      simp only [Trash.next_tr, ih]
theorem reach_tr {s0 : List Char} {k} (h : Reach (rows s0) k) : Reach (rows (s0.map (Trash.tr 0))) k := by
  induction h with
  | st => exact .st
  | go _ hp ih =>
    rw [← Trash.next_tr 0]; refine .go ih ?_
    rw [Trash.fetch_tr]; split
    · exact ⟨by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩
    · exact hp

/-- **산술이 `타` 뿐이고, 큐에 있는 서로 다른 값이 읽은 글자보다 많아지지 않으면 풀이가 없다.** `ㅊ` 의 수와 모음, 배치에 조건이 없고, 한글은 2^20 자까지 된다. -/
theorem no_room (h : SolM src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okq [.sub] (fetch (rows src) k)) {B Φ} (K : Room (rows src) B Φ) (hB : B ≤ 130) : False := by
  obtain ⟨s0, h, rfl⟩ := h
  rw [Trash.count_tr] at hc
  have hok0 : ∀ k, Okn [.sub] (fetch (rows s0) k) := fun k => by
    have := hok k; rw [Trash.fetch_tr] at this
    split at this
    · rename_i e; rw [e]; exact .inl (by unfold Okay; simp)
    · exact this.imp (fun h => h.up) id
  obtain ⟨a, c, o, k, r, _, hcr, _, hrk, hcut⟩ := near_seln h hc hok0
  have hv : ∀ v ∈ bl 20 0 a, -999 ≤ v ∧ v ≤ -919 := fun v hv => by
    have a1 := (bl_mem 20 0 a (by omega) v hv).1; have b := bl_up 20 0 a v hv
    have h0 : bs 0 = -999 := by decide
    have h1 : bs (0 + 20) = -919 := by decide
    omega
  obtain ⟨A, rl, h1, h2, h3, h4⟩ := head_cut hv hcr
  have pA : Pre A := ⟨by have := h1.length_le; rw [bl_len] at this; exact this, fun v hv' => hv v (h1.subset hv'), ((bl_pw 20 0 a (by omega)).imp fun h => by omega : (bl 20 0 a).Nodup).sublist h1.sublist⟩
  have R : Runs (famW A rl pA h4) (rows (s0.map (Trash.tr 0))) (fun _ => none) k 0 [] 0 o := fun y _ e => by
    obtain ⟨n, T, a1, a2⟩ := solve_vevaln h hok0 _ (xsW_valid (s := rl.length) (y := y) (e := e) pA)
    rw [xsW_inp pA h2] at a1
    obtain ⟨m, T', b1, rfl⟩ := hcut _ n T a1
    exact ⟨m, T', by rw [veval_tr hok0]; exact b1, a2⟩
  have u0 : U (fun _ => none) fun _ => false := fun _ _ h => by cases h
  have ho : o.length ≤ 1 := by
    obtain ⟨_, T, _, a2⟩ := R _ u0 true
    obtain ⟨_, T', _, b2⟩ := R _ u0 false
    obtain ⟨r1, q1⟩ := (famW A rl pA h4).one a2
    obtain ⟨d, r2, q2, q3⟩ := (famW A rl pA h4).two b2
    rcases o with _ | ⟨x, _ | ⟨z, o⟩⟩
    · simp
    · simp
    · simp only [List.cons_append, List.cons.injEq] at q1 q2; exact absurd (q2.2.1.symm.trans q1.2.1) q3
  have F1 : ∀ i, (famW A rl pA h4).Fr i ↔ rl.length ≤ i ∧ i < rl.length + 400 ∧ (i - rl.length) % 4 ≠ 3 := fun i => Iff.rfl
  have cnt : ∀ i, i ≤ rl.length + 400 → cf (famW A rl pA h4) i = (i - rl.length) - (i - rl.length) / 4 ∧ ms (famW A rl pA h4) i ≤ 57 * min i rl.length + 10 * ((i - rl.length) / 4) := by
    intro i; induction i with
    | zero => intro _; simp [cf, ms]
    | succ i ih =>
      intro hi
      obtain ⟨a, b⟩ := ih (by omega)
      simp only [cf, ms]
      by_cases hf : (famW A rl pA h4).Fr i
      · rw [if_pos hf, if_pos hf]; have := (F1 i).1 hf; omega
      · rw [if_neg hf, if_neg hf]
        have k1 := (famW A rl pA h4).con (i := i) hi hf
        have hf' : ¬ (rl.length ≤ i ∧ i < rl.length + 400 ∧ (i - rl.length) % 4 ≠ 3) := fun h => hf ((F1 i).2 h)
        by_cases h1 : i < rl.length
        · omega
        · have : (famW A rl pA h4).kk i = 10 := if_neg h1
          omega
  obtain ⟨n, T, e, _⟩ := R _ u0 true
  refine ph1 hok K hB (W := famW A rl pA h4) (show rl.length + 400 ≤ 405 by omega) ((cnt _ (Nat.le_refl _)).1.trans (by omega)) (fun i hi => by have hi : i ≤ rl.length + 400 := hi; have := (cnt i hi).2; omega) 1000 n _ k 0 [] 0 o _ true T 0 rfl (Nat.zero_le _) (reach_tr hrk)
    ⟨fun _ => rfl, (fun _ _ _ h => by cases h), List.Pairwise.nil, fun i => ⟨(fun h => by cases h), fun h => absurd h.2.1 (Nat.not_lt_zero _)⟩, fun _ h => absurd rfl h, fun _ h => by cases h⟩ R ho (fun _ h => by cases h) (Nat.zero_le _) rfl (.st (reach_tr hrk))
    (fun ha => ?_) u0 e
  have := (K.rs _ (.st (reach_tr hrk)) ha).2 rfl
  simp only [List.length_nil]; omega

/-! ### 자리만 보는 조건 -/

/-- **큐가 읽은 글자 수보다 빨리 자라지 않는다.** ψ 는 이 자리부터 (큐의 길이) − (읽은 글자 수) 가 더 늘 수 있는 양이다.
  `ㅊ` 은 양쪽 다 본다. 둘째 글자를 찍기 전에 서로 다른 두 값이 `타` 에서 만날 수 있는 자리에서만 따진다. `Flat` 은 `밯` 도 늘리는 것으로 친다. -/
structure Slow1 (g : List (List Char)) (B : Int) (ψ : Nat → Ctl → Int) : Prop where
  le : ∀ b k, 0 ≤ ψ b k ∧ ψ b k ≤ B
  go : ∀ b k f, Reach g k → fetch g k ≠ .halt → (f = false → fetch g k = .br) → b ≤ 1 → (∃ j c, Alive g ⟨if fetch g k = .printChr then b+1 else b, next g k f, j, c⟩) →
    ψ (if fetch g k = .printChr then b+1 else b) (next g k f) + (if fetch g k = .dup then 1 else 0) ≤ ψ b k + (if fetch g k = .pop ∨ fetch g k = .br ∨ fetch g k = .sub ∨ fetch g k = .printChr then 1 else 0)

theorem Sl.reach {g x y u} (h : Sl g x y u) (hr : Reach g x.k) : Reach g y.k := by
  have p : ∀ {o}, o ≠ .halt → Pass o true := fun h => ⟨h, fun h => nomatch h⟩
  have q : ∀ c, Pass .br c := fun c => ⟨by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩
  cases h with
  | st h => exact .go hr (p (by rcases h with h | h | h <;> rw [h] <;> decide))
  | br h => exact .go hr (by rw [h]; exact q _)
  | b0 h => exact .go hr (by rw [h]; exact q _)
  | du h => exact .go hr (p (by rw [h]; decide))
  | po h => exact .go hr (p (by rw [h]; decide))
  | p0 h => exact .go hr (p (by rw [h]; decide))
  | pr h => exact .go hr (p (by rw [h]; decide))
  | r0 h => exact .go hr (p (by rw [h]; decide))
  | a2 h => exact .go hr (p (by rw [h]; decide))
  | a1 h => exact .go hr (p (by rw [h]; decide))
  | a0 h => exact .go hr (p (by rw [h]; decide))
theorem Vis.reach {g x} (h : Vis g x) : Reach g x.k := by
  induction h with
  | st h => exact h
  | go _ s ih => exact s.reach ih
theorem Sl.b_le {g x y u} (h : Sl g x y u) : x.b ≤ y.b := by cases h <;> simp
theorem Alive.b_le {g x} (h : Alive g x) : x.b ≤ 1 := by
  induction h with
  | here _ h => exact h
  | go s _ ih => exact Nat.le_trans s.b_le ih

theorem Slow1.room {g B ψ} (K : Slow1 g B ψ) : Room g B fun x => ψ x.b x.k + x.j where
  rs x _ _ := by have := K.le x.b x.k; exact ⟨by omega, fun h => by omega⟩
  go x y u hv hs ha := by
    have hr := hv.reach
    have hb := Nat.le_trans hs.b_le ha.b_le
    have K' := fun f h1 h2 => K.go x.b x.k f hr h1 h2 hb
    cases hs with
    | st h =>
      rcases h with h | h | h <;>
      · have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | br h => have := K' _ (by rw [h]; decide) (fun _ => h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | b0 h => have := K' _ (by rw [h]; decide) (fun _ => h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | du h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | po h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | p0 h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | pr h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | r0 h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | a2 h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | a1 h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega
    | a0 h => have := K' true (by rw [h]; decide) (fun h => nomatch h) ⟨_, _, by simpa [h] using ha⟩; simp [h] at this; simp only; omega

/-- **산술이 `타` 뿐이고 큐가 읽은 글자 수보다 빨리 자라지 않으면 풀이가 없다.** -/
theorem no_slow (h : SolM src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okq [.sub] (fetch (rows src) k)) {B ψ} (K : Slow1 (rows src) B ψ) (hB : B ≤ 130) : False :=
  no_room h hc hok K.room hB

end Aheui.Wall
#print axioms Aheui.Wall.no_room
#print axioms Aheui.Wall.no_slow
