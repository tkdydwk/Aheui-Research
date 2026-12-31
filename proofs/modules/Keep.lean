/-! # 낱말 하나를 되풀이해 숫자를 지키려면 (`타`)
  큐의 원소를 숫자(`true`)와 상수(`false`)로만 본다. `타` 로는 사본끼리 빼면 상수가 되고, 숫자와 이웃한 상수를 빼면 숫자가 뒤로 간다.
  마지막 사본을 버리거나, 마지막 두 사본끼리 빼거나, 숫자 둘을 빼면 숫자를 잃는다.
  낱말 하나를 되풀이하면서 숫자를 잃지 않으려면, 한 바퀴에 `타` a 번, `ㅃ` d 번, `ㅊ` b 번, `밯` r 번이라 할 때 2a ≥ r + 4 이고 2d ≥ 2a + 2b + r 이다.
  (큐의 맨 앞이 나아가지 않는 낱말, 곧 d ≥ 2a + b 는 따로 둔다. 실제 코드에서는 끝나지 않으므로 `Lap.lean` 의 `no_still` 이 없앤다.) 배치에 조건이 없다. -/
namespace Keep

inductive Cm where | dup | br | sub | rd
  deriving DecidableEq

/-- `l` 은 지금까지 큐에 들어온 것 모두이고 앞의 h 개는 이미 처리했다. 큐는 `l.drop h` 이고, 맨 앞 원소의 사본이 m 개다. g 는 읽은 글자 수. -/
structure St where
  h : Nat
  m : Nat
  g : Nat
  l : List Bool

/-- 한 명령. 숫자를 잃거나 큐가 모자라면 `none`. κ 는 읽는 글자가 숫자인지이다. -/
def step (κ : Nat → Bool) (c : Cm) (s : St) : Option St :=
  match c with
  | .rd => some { s with g := s.g + 1, l := s.l ++ [κ s.g] }
  | .dup => if s.h < s.l.length then some { s with m := s.m + 1 } else none
  | .br => match s.l[s.h]? with
    | none => none
    | some x => if 2 ≤ s.m then some { s with m := s.m - 1 } else if x then none else some { s with h := s.h + 1 }
  | .sub => match s.l[s.h]? with
    | none => none
    | some x => if 3 ≤ s.m then some { s with m := s.m - 2, l := s.l ++ [false] }
      else if s.m = 2 then (if x then none else some { s with h := s.h + 1, m := 1, l := s.l ++ [false] })
      else match s.l[s.h + 1]? with
        | none => none
        | some y => if x && y then none else some { s with h := s.h + 2, l := s.l ++ [x || y] }

def run (κ : Nat → Bool) : List Cm → St → Option St
  | [], s => some s
  | c :: z, s => match step κ c s with | none => none | some s' => run κ z s'

/-! ### 세는 것 -/

/-- 앞의 n 개 가운데 숫자의 수 -/
def nf (l : List Bool) (n : Nat) : Nat := (l.take n).count true
/-- 처음 j 글자 가운데 숫자의 수 -/
def nk (κ : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 => nk κ j + (if κ j then 1 else 0)

theorem nf_app (l l' : List Bool) {n} (h : n ≤ l.length) : nf (l ++ l') n = nf l n := by
  unfold nf; rw [List.take_append_of_le_length h]
theorem nf_all (l : List Bool) {n} (h : l.length ≤ n) : nf l n = l.count true := by
  unfold nf; rw [List.take_of_length_le h]
theorem nf_succ {l : List Bool} {n x} (h : l[n]? = some x) : nf l (n+1) = nf l n + (if x then 1 else 0) := by
  unfold nf; rw [List.take_add_one, h, List.count_append]; cases x <;> rfl
theorem nf_mono (l : List Bool) {n m} (h : n ≤ m) : nf l n ≤ nf l m := by
  unfold nf; exact List.Sublist.count_le _ (List.take_sublist_take_left h)
theorem nf_le (l : List Bool) (n : Nat) : nf l n ≤ l.count true := List.Sublist.count_le _ (List.take_sublist _ _)
theorem nf_len (l : List Bool) (n : Nat) : nf l n ≤ n := Nat.le_trans List.count_le_length (by rw [List.length_take]; omega)
theorem lt_of_get {l : List Bool} {n x} (h : l[n]? = some x) : n < l.length := by
  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.1 h; exact h

/-- 사본 수 − 처리한 수 의 변화 -/
def dl : Cm → Int | .dup => 1 | .br => -1 | .sub => -2 | .rd => 0
def pu : Cm → Nat | .sub => 1 | .rd => 1 | _ => 0

structure Wf (s : St) : Prop where
  m : 1 ≤ s.m
  h : s.h ≤ s.l.length

/-- 한 명령이 지키는 것 -/
structure Stp (κ : Nat → Bool) (s s' : St) (δ : Int) (p r : Nat) : Prop where
  wf : Wf s'
  mh : (s'.m : Int) - s'.h = s.m - s.h + δ
  hh : s.h ≤ s'.h
  len : s'.l.length = s.l.length + p
  app : ∃ t, s'.l = s.l ++ t
  g : s'.g = s.g + r
  alive : (s'.l.count true : Int) - nf s'.l s'.h = s.l.count true - nf s.l s.h + (nk κ s'.g - nk κ s.g : Int)
  half : 2 * nf s'.l s'.h + s.h ≤ 2 * nf s.l s.h + s'.h
  one : s'.h ≤ s.h + 1 → nf s'.l s'.h = nf s.l s.h

theorem step_m {κ c s s'} (w : Wf s) (h : step κ c s = some s') : (s'.m : Int) = max (s.m + dl c) 1 := by
  have := w.m
  cases c <;> simp only [step, dl] at h ⊢
  · split at h <;> cases h; simp only; omega
  · split at h
    · cases h
    · split at h
      · cases h; simp only; omega
      · split at h <;> cases h; simp only; omega
  · split at h
    · cases h
    · split at h
      · cases h; simp only; omega
      · split at h
        · split at h <;> cases h; simp only; omega
        · split at h
          · cases h
          · split at h <;> cases h; simp only; omega
  · cases h; simp only; omega

theorem step_ok {κ c s s'} (w : Wf s) (h : step κ c s = some s') : Stp κ s s' (dl c) (pu c) (if c = .rd then 1 else 0) := by
  have wm := w.m
  have wh := w.h
  cases c with
  | rd =>
    simp only [step] at h; cases h
    have e : nf (s.l ++ [κ s.g]) s.h = nf s.l s.h := nf_app _ _ wh
    refine ⟨⟨wm, by simp; omega⟩, by simp [dl], Nat.le_refl _, by simp [pu], ⟨_, rfl⟩, by simp, ?_, by simp only [e]; omega, fun _ => e⟩
    simp only [e, List.count_append, nk]
    cases κ s.g <;> simp <;> omega
  | dup =>
    simp only [step] at h
    split at h <;> cases h
    exact ⟨⟨by simp, wh⟩, by simp only [dl]; omega, Nat.le_refl _, by simp [pu], ⟨[], by simp⟩, by simp, by simp, by simp, fun _ => rfl⟩
  | br =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i x hx
      have hl := lt_of_get hx
      split at h
      · cases h
        exact ⟨⟨by simp only; omega, wh⟩, by simp only [dl]; omega, Nat.le_refl _, by simp [pu], ⟨[], by simp⟩, by simp, by simp, by simp, fun _ => rfl⟩
      · split at h <;> cases h
        rename_i hx0
        have e := nf_succ hx; simp only [hx0, Bool.false_eq_true, if_false, Nat.add_zero] at e
        exact ⟨⟨wm, hl⟩, by simp only [dl]; omega, by simp, by simp [pu], ⟨[], by simp⟩, by simp, by simp only [e]; simp, by simp only [e]; omega, fun _ => e⟩
  | sub =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i x hx
      have hl := lt_of_get hx
      split at h
      · cases h
        have e : nf (s.l ++ [false]) s.h = nf s.l s.h := nf_app _ _ wh
        exact ⟨⟨by simp only; omega, by simp; omega⟩, by simp only [dl]; omega, Nat.le_refl _, by simp [pu], ⟨_, rfl⟩, by simp, by simp only [e, List.count_append]; simp, by simp only [e]; omega, fun _ => e⟩
      · split at h
        · split at h <;> cases h
          rename_i hx0
          have e := nf_succ hx; simp only [hx0, Bool.false_eq_true, if_false, Nat.add_zero] at e
          have e : nf (s.l ++ [false]) (s.h+1) = nf s.l s.h := by rw [nf_app _ _ hl]; exact e
          exact ⟨⟨by simp, by simp; omega⟩, by simp only [dl]; omega, by simp, by simp [pu], ⟨_, rfl⟩, by simp, by simp only [e, List.count_append]; simp, by simp only [e]; omega, fun _ => e⟩
        · split at h
          · cases h
          · rename_i y hy
            have hl2 := lt_of_get hy
            split at h <;> cases h
            rename_i hxy
            have e1 := nf_succ hx
            have e2 := nf_succ hy
            have e : nf (s.l ++ [x || y]) (s.h+2) = nf s.l s.h + (if x || y then 1 else 0) := by
              rw [nf_app _ _ (by omega), show s.h + 2 = s.h + 1 + 1 from rfl, e2, e1]
              cases x <;> cases y <;> simp at hxy ⊢
            refine ⟨⟨wm, by simp; omega⟩, by simp only [dl]; omega, by simp, by simp [pu], ⟨_, rfl⟩, by simp, ?_, ?_, fun h => absurd h (by simp only; omega)⟩
            · simp only [e, List.count_append]; cases x || y <;> simp <;> omega
            · simp only [e]; split <;> omega

/-- 큐가 비면 사본 수는 1 로 적는다. -/
theorem step_e {κ c s s'} (w : Wf s) (h : step κ c s = some s') : s'.m = 1 ∨ s'.h < s'.l.length := by
  have := w.h; have := w.m
  cases c with
  | rd => simp only [step] at h; cases h; right; simp; omega
  | dup => simp only [step] at h; split at h <;> cases h; right; assumption
  | br =>
    simp only [step] at h; split at h
    · cases h
    · rename_i hx; have := lt_of_get hx
      split at h
      · cases h; right; exact this
      · split at h <;> cases h; left; simp only; omega
  | sub =>
    simp only [step] at h; split at h
    · cases h
    · rename_i hx; have := lt_of_get hx
      split at h
      · cases h; right; simp; omega
      · split at h
        · split at h <;> cases h; left; rfl
        · split at h
          · cases h
          · rename_i hy; have := lt_of_get hy
            split at h <;> cases h; right; simp; omega

theorem Stp.trans {κ s s' s'' δ δ' p p' r r'} (a : Stp κ s s' δ p r) (b : Stp κ s' s'' δ' p' r') : Stp κ s s'' (δ + δ') (p + p') (r + r') := by
  obtain ⟨t, ht⟩ := a.app
  obtain ⟨t', ht'⟩ := b.app
  refine ⟨b.wf, by have := a.mh; have := b.mh; omega, Nat.le_trans a.hh b.hh, by have := a.len; have := b.len; omega, ⟨t ++ t', by rw [ht', ht, List.append_assoc]⟩, by have := a.g; have := b.g; omega,
    by have := a.alive; have := b.alive; omega, by have := a.half; have := b.half; omega, fun h => ?_⟩
  have := a.hh; have := b.hh
  rw [b.one (by omega), a.one (by omega)]

/-- 낱말에서 센 것 -/
def dls : List Cm → Int | [] => 0 | c :: z => dl c + dls z
def pus : List Cm → Nat | [] => 0 | c :: z => pu c + pus z
def rds : List Cm → Nat | [] => 0 | c :: z => (if c = .rd then 1 else 0) + rds z

theorem run_ok {κ} : ∀ z {s s'}, Wf s → run κ z s = some s' → Stp κ s s' (dls z) (pus z) (rds z) := by
  intro z; induction z with
  | nil => intro s s' w h; cases h; exact ⟨w, by simp [dls], Nat.le_refl _, rfl, ⟨[], by simp⟩, rfl, by simp, by omega, fun _ => rfl⟩
  | cons c z ih =>
    intro s s' w h
    unfold run at h
    split at h
    · cases h
    · rename_i s1 h1
      have a := step_ok w h1
      exact a.trans (ih a.wf h)

/-- 한 낱말 뒤의 사본 수는 `max (m + δ) k` 이다. -/
theorem run_m {κ} : ∀ z, ∃ k : Int, 1 ≤ k ∧ ∀ s s', Wf s → run κ z s = some s' → (s'.m : Int) = max (s.m + dls z) k := by
  intro z; induction z with
  | nil => exact ⟨1, by omega, fun s s' w h => by cases h; have := w.m; simp only [dls]; omega⟩
  | cons c z ih =>
    obtain ⟨k, h1, h2⟩ := ih
    refine ⟨max (1 + dls z) k, by omega, fun s s' w h => ?_⟩
    unfold run at h
    split at h
    · cases h
    · rename_i s1 e
      have a := h2 _ _ (step_ok w e).wf h
      have b := step_m w e
      simp only [dls]; omega

/-! ### 세는 법은 글자 수로 정해진다 -/

theorem dls_eq : ∀ z, dls z = (z.count .dup : Int) - z.count .br - 2 * z.count .sub := by
  intro z; induction z with
  | nil => rfl
  | cons c z ih => rw [dls, ih]; cases c <;> simp [dl] <;> omega
theorem pus_eq : ∀ z, pus z = z.count .sub + z.count .rd := by
  intro z; induction z with
  | nil => rfl
  | cons c z ih => rw [pus, ih]; cases c <;> simp [pu] <;> omega
theorem rds_eq : ∀ z, rds z = z.count .rd := by
  intro z; induction z with
  | nil => rfl
  | cons c z ih => rw [rds, ih]; cases c <;> simp <;> omega

/-! ### 되풀이 -/

/-- 한 걸음에 많아야 둘을 처리하므로, 정한 자리에 거의 맞게 멈출 수 있다. -/
theorem stop_at {κ X} : ∀ z {s s'}, Wf s → run κ z s = some s' → s.h ≤ X → X ≤ s'.h → ∃ z1 s1, run κ z1 s = some s1 ∧ X ≤ s1.h ∧ s1.h ≤ X + 1 := by
  intro z; induction z with
  | nil => intro s s' w h h1 h2; exact ⟨[], s, rfl, by cases h; exact h2, by omega⟩
  | cons c z ih =>
    intro s s' w h h1 h2
    unfold run at h
    split at h
    · cases h
    · rename_i s1 e
      by_cases hx : X ≤ s1.h
      · by_cases h0 : X ≤ s.h
        · exact ⟨[], s, rfl, h0, by omega⟩
        · refine ⟨[c], s1, by simp only [run, e], hx, ?_⟩
          have : s1.h ≤ s.h + 2 := by
            cases c <;> simp only [step] at e <;> repeat' split at e
            all_goals first | cases e; simp only; omega | cases e
          omega
      · obtain ⟨z1, s2, a1, a2⟩ := ih (step_ok w e).wf h (by omega) h2
        exact ⟨c :: z1, s2, by simp only [run, e]; exact a1, a2⟩

variable {κ : Nat → Bool} {z : List Cm} {S : Nat → St} {M : Nat}

/-- 낱말 z 를 M 번 되풀이하는 동안 숫자를 잃지 않는다. 읽는 글자는 넷 가운데 셋이 숫자이다. -/
structure Laps (κ : Nat → Bool) (z : List Cm) (M : Nat) (S : Nat → St) : Prop where
  wf : Wf (S 0)
  lap : ∀ k, k < M → run κ z (S k) = some (S (k+1))
  dig : ∀ j, 3 * j + 4 * nk κ (S 0).g ≤ 4 * nk κ ((S 0).g + j) + 3

theorem Laps.ok (K : Laps κ z M S) : ∀ k, k ≤ M → Wf (S k) := by
  intro k; induction k with
  | zero => intro _; exact K.wf
  | succ k ih => intro h; exact (run_ok z (ih (by omega)) (K.lap k (by omega))).wf

/-- k 바퀴 뒤의 상태 -/
theorem Laps.at (K : Laps κ z M S) (i) : ∀ k, i + k ≤ M → Stp κ (S i) (S (i+k)) (dls z * k) (pus z * k) (rds z * k) := by
  intro k; induction k with
  | zero => intro h; exact ⟨K.ok i h, by simp, Nat.le_refl _, rfl, ⟨[], by simp⟩, rfl, by simp, by simp, fun _ => rfl⟩
  | succ k ih =>
    intro h
    have ih := ih (by omega)
    have := ih.trans (run_ok z ih.wf (K.lap (i+k) (by omega)))
    rw [show dls z * ((k+1 : Nat) : Int) = dls z * k + dls z by push_cast; rw [Int.mul_add, Int.mul_one], Nat.mul_succ, Nat.mul_succ]
    exact this
theorem Laps.at0 (K : Laps κ z M S) (k) (h : k ≤ M) : Stp κ (S 0) (S k) (dls z * k) (pus z * k) (rds z * k) := by
  have := K.at 0 k (by omega); rwa [Nat.zero_add] at this

/-- 살아 있는 숫자는 읽은 만큼 는다. -/
theorem Laps.alive (K : Laps κ z M S) (k) (h : k ≤ M) : (3 * (rds z * k : Nat) : Int) ≤ 4 * ((S k).l.count true - nf (S k).l (S k).h) + 3 := by
  have a := K.at0 k h
  have h1 := a.alive; have h2 := a.g
  have h3 := K.dig (rds z * k); have h5 := nf_le (S 0).l (S 0).h
  rw [← h2] at h3; omega

/-- 나중의 기록에서 앞부분의 숫자 수는 그대로다. -/
theorem app_nf {l l' : List Bool} (h : ∃ t, l' = l ++ t) : nf l' l.length = l.count true := by
  obtain ⟨t, rfl⟩ := h
  rw [nf_app _ _ (Nat.le_refl _), nf_all _ (Nat.le_refl _)]

/-- **한 바퀴에 원소 하나만 처리하면 모든 원소가 혼자 처리되어, 숫자와 합칠 이웃이 없다.** -/
theorem Laps.two (K : Laps κ z M S) (hr : 1 ≤ rds z) (hd : dls z = -1) (hM : (S 0).l.length - (S 0).h + (S 0).m + pus z * ((S 0).m + 2) ≤ M) : False := by
  obtain ⟨k0, hk0, hk⟩ := run_m (κ := κ) z
  have hm : ∀ k : Nat, k + 1 ≤ M → ((S (k+1)).m : Int) ≤ max (((S 0).m : Int) - (k+1)) k0 ∧ k0 ≤ (S (k+1)).m := by
    intro k; induction k with
    | zero => intro h; have := hk _ _ (K.ok 0 (by omega)) (K.lap 0 (by omega)); rw [hd] at this; rw [this]; omega
    | succ k ih => intro h; have := hk _ _ (K.ok _ (by omega)) (K.lap (k+1) (by omega)); have := ih (by omega); push_cast; omega
  have m0 := K.wf.m; have h0 := K.wf.h
  have hs : ∀ i, (S 0).m + i ≤ M → nf (S ((S 0).m+i)).l (S ((S 0).m+i)).h = nf (S (S 0).m).l (S (S 0).m).h := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro h
      have a := run_ok z (K.ok _ (by omega)) (K.lap ((S 0).m+i) (by omega))
      have m1 := hm ((S 0).m + i) (by omega); have m2 := hm ((S 0).m - 1 + i) (by omega)
      rw [show (S 0).m - 1 + i + 1 = (S 0).m + i by omega] at m2
      have := a.mh
      rw [← ih (by omega)]; exact a.one (by rw [hd] at this; push_cast at m1 m2; omega)
  generalize hk2 : (S 0).m + 2 = k2 at hM
  generalize hk3 : (S 0).l.length - (S 0).h + (S 0).m + pus z * k2 = k3 at hM
  have hP : k2 ≤ k3 := by
    have : 1 ≤ pus z := by rw [rds_eq] at hr; rw [pus_eq]; omega
    have := Nat.mul_le_mul_right k2 this; omega
  have hz := K.alive k2 (by omega)
  have := Nat.mul_le_mul_right k2 hr
  have a2 := K.at0 k2 (by omega)
  have a3 := K.at0 k3 hM
  have a := K.at k2 (k3-k2) (by omega)
  rw [show k2 + (k3 - k2) = k3 by omega] at a
  have b1 := a3.mh; have b2 := a2.len; have b3 := a3.wf.m
  rw [hd] at b1
  have e1 := app_nf a.app
  have e2 := nf_mono (S k3).l (show (S k2).l.length ≤ (S k3).h by omega)
  have e3 := hs (k3 - (S 0).m) (by omega); rw [show (S 0).m + (k3 - (S 0).m) = k3 by omega] at e3
  have e4 := hs 2 (by omega); rw [hk2] at e4
  omega

/-- **숫자는 처리한 원소의 절반 이하이므로 큐가 그만큼 빨리 자라야 한다.** -/
theorem Laps.dens (K : Laps κ z M S) (hr : 1 ≤ rds z) (hd : dls z ≤ -2) (hM : (S 0).l.length - (S 0).h + (S 0).m + pus z * ((S 0).l.length - (S 0).h + (S 0).m + 2) + 2 ≤ M) :
    (3 * rds z : Int) ≤ 2 * (pus z + dls z) := by
  apply Classical.byContradiction; intro hn
  have m0 := K.wf.m; have h0 := K.wf.h
  generalize hq : (S 0).l.length - (S 0).h + (S 0).m = q at hM
  generalize hk1 : 2 * (q + 2) = k1
  have e : pus z * k1 = 2 * (pus z * (q + 2)) := by rw [← hk1, Nat.mul_left_comm]
  have hP : q + 2 ≤ pus z * (q + 2) := by
    have : 1 ≤ pus z := by rw [rds_eq] at hr; rw [pus_eq]; omega
    have := Nat.mul_le_mul_right (q+2) this; omega
  have hlin : ∀ k : Nat, dls z * (k : Int) ≤ -2 * (k : Int) := fun k => Int.mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg k)
  -- k1 바퀴 뒤의 큐가 모두 처리되는 때
  have hx : ∃ j s1, k1 ≤ j ∧ j ≤ M ∧ (∃ z1, run κ z1 (S j) = some s1) ∧ (S k1).l.length ≤ s1.h ∧ s1.h ≤ (S k1).l.length + 1 := by
    by_cases hk : k1 ≤ M
    · have a1 := (K.at0 k1 hk)
      have aM := K.at0 M (Nat.le_refl _)
      have b1 := aM.mh; have b2 := a1.len; have b3 := aM.wf.m; have b4 := hlin M
      have hbig : (S k1).l.length ≤ (S M).h := by omega
      have go : ∀ i, k1 + i ≤ M → (S k1).l.length ≤ (S (k1+i)).h → ∃ j s1, k1 ≤ j ∧ j ≤ M ∧ (∃ z1, run κ z1 (S j) = some s1) ∧ (S k1).l.length ≤ s1.h ∧ s1.h ≤ (S k1).l.length + 1 := by
        intro i; induction i with
        | zero => intro _ h; exact ⟨k1, S k1, Nat.le_refl _, hk, ⟨[], rfl⟩, h, by have := a1.wf.h; omega⟩
        | succ i ih =>
          intro hi h
          by_cases hc : (S k1).l.length ≤ (S (k1+i)).h
          · exact ih (by omega) hc
          · obtain ⟨z1, s1, c1, c2, c3⟩ := stop_at z (K.ok _ (by omega)) (K.lap (k1+i) (by omega)) (Nat.le_of_not_le hc) h
            exact ⟨k1+i, s1, by omega, by omega, ⟨z1, c1⟩, c2, c3⟩
      exact go (M - k1) (by omega) (by rwa [show k1 + (M - k1) = M by omega])
    · omega
  obtain ⟨j, s1, j1, j2, ⟨z1, c1⟩, c2, c3⟩ := hx
  have a1 := K.at0 k1 (by omega)
  have a := K.at k1 (j - k1) (by omega)
  rw [show k1 + (j - k1) = j by omega] at a
  have a := a.trans (run_ok z1 a.wf c1)
  have e1 := app_nf a.app
  have e2 := nf_mono s1.l c2
  have hz := K.alive k1 (by omega)
  have b1 := a1.mh; have b2 := a1.len; have b3 := a1.wf.m; have b4 := a.half
  have hc : (2 * (pus z + dls z) - 3 * rds z) * (k1 : Int) ≤ -1 * (k1 : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg k1)
  have hc2 : (2 * (pus z + dls z) - 3 * rds z) * (k1 : Int) = 2 * (pus z * k1 : Nat) + 2 * (dls z * k1) - 3 * (rds z * k1 : Nat) := by
    push_cast; rw [Int.sub_mul, Int.mul_assoc, Int.add_mul, Int.mul_add, Int.mul_assoc]
  rw [hc2] at hc
  omega

/-! ### 맨 앞이 나아가지 않는 낱말 -/

/-- 맨 앞 원소의 사본만으로 낱말을 마칠 수 있으면, 그 뒤의 사본 수. 큐의 나머지는 보지 않는다. -/
def still : List Cm → Nat → Option Nat
  | [], m => some m
  | .rd :: z, m => still z m
  | .dup :: z, m => still z (m+1)
  | .br :: z, m => if 2 ≤ m then still z (m-1) else none
  | .sub :: z, m => if 3 ≤ m then still z (m-2) else none
theorem run_still {κ} : ∀ z {s s'}, Wf s → run κ z s = some s' → s'.h = s.h → still z s.m = some s'.m := by
  intro z; induction z with
  | nil => intro s s' _ h _; cases h; rfl
  | cons c z ih =>
    intro s s' w h hh
    unfold run at h
    split at h
    · cases h
    · rename_i s1 e
      have a := step_ok w e
      have b := (run_ok z a.wf h).hh; have a' := a.hh
      have r := ih a.wf h (by omega)
      cases c <;> simp only [step] at e <;> (try unfold still) <;> repeat' split at e
      all_goals first
        | cases e; done
        | (cases e; simp only at r a' b hh ⊢; first | exact r | (rw [if_pos (by omega)]; exact r) | (exfalso; omega))
theorem still_add : ∀ z {m m'} e, still z m = some m' → still z (m+e) = some (m'+e) := by
  intro z; induction z with
  | nil => intro m m' e h; cases h; rfl
  | cons c z ih =>
    intro m m' e h
    cases c <;> unfold still at h ⊢
    · rw [show m + e + 1 = m + 1 + e by omega]; exact ih e h
    · split at h
      · rw [if_pos (by omega), show m + e - 1 = m - 1 + e by omega]; exact ih e h
      · cases h
    · split at h
      · rw [if_pos (by omega), show m + e - 2 = m - 2 + e by omega]; exact ih e h
      · cases h
    · exact ih e h
/-- 한 바퀴에 사본이 줄지 않으면, 둘째 바퀴부터 맨 앞이 그대로이다. -/
theorem second {κ z s0 s1 s2} (w : Wf s0) (h1 : run κ z s0 = some s1) (h2 : run κ z s1 = some s2) (hd : 0 ≤ dls z) :
    s2.h = s1.h ∧ ∃ e, still z s1.m = some (s1.m + e) := by
  obtain ⟨k0, _, hk⟩ := run_m (κ := κ) z
  have a := run_ok z w h1
  have b := run_ok z a.wf h2
  have m1 := hk _ _ w h1; have m2 := hk _ _ a.wf h2; have := b.mh
  have hh : s2.h = s1.h := by omega
  refine ⟨hh, s2.m - s1.m, ?_⟩
  rw [run_still z a.wf h2 hh]; congr 1; omega

/-- **숫자를 지키려면.** 낱말 z 를 되풀이하는 동안 숫자를 잃지 않으면, 한 바퀴에 맨 앞이 나아가지 않거나(`ㅃ` ≥ `ㅊ` + 2`타`),
  `타` 는 2 + (`밯`)/2 번 이상, `ㅃ` 은 (`타`) + (`ㅊ`) + (`밯`)/2 번 이상이다.
  처음에 큐에 든 값이 q 개(맨 앞 사본 포함), 한 바퀴에 넣는 값이 P 개이면 q + P(q+2) + 2 바퀴만 보면 된다. -/
theorem keep_needs (K : Laps κ z M S) (hr : 1 ≤ z.count .rd)
    (hM : (S 0).l.length - (S 0).h + (S 0).m + (z.count .sub + z.count .rd) * ((S 0).l.length - (S 0).h + (S 0).m + 2) + 2 ≤ M) :
    z.count .br + 2 * z.count .sub ≤ z.count .dup ∨
    z.count .rd + 4 ≤ 2 * z.count .sub ∧ 2 * z.count .sub + 2 * z.count .br + z.count .rd ≤ 2 * z.count .dup := by
  have h0 : 1 ≤ rds z := by rw [rds_eq]; exact hr
  rw [← pus_eq] at hM
  by_cases h1 : dls z ≤ -2
  · have h2 := K.dens h0 h1 hM
    rw [dls_eq] at h1 h2; rw [pus_eq, rds_eq] at h2
    push_cast at h2; omega
  · by_cases h2 : dls z = -1
    · have := Nat.mul_le_mul_left (pus z) (show (S 0).m + 2 ≤ (S 0).l.length - (S 0).h + (S 0).m + 2 by omega)
      exact (K.two h0 h2 (by omega)).elim
    · rw [dls_eq] at h1 h2; omega

end Keep
#print axioms Keep.keep_needs
