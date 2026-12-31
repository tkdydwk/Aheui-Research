import Odd
import Fork
/-! # `타` 만 쓰는 풀이의 되풀이
  자릿수가 모두 홀수인 입력을 한꺼번에 돌린다. 큐의 값은 상수(짝수)이거나 ±x + c (홀수)이므로 `ㅊ` 의 방향은 입력과 상관없고,
  큐는 `Keep` 의 기계 그대로 움직인다. 숫자를 잃으면 답이 다른 두 입력이 같은 상태가 되어 모순이다. -/
namespace Aheui
open Keep (Cm)
variable {src : List Char} {g : List (List Char)} {k : Ctl} {D : List Dat} {s : Keep.St}

def isF : Dat → Bool | .con _ => false | .fr .. => true
abbrev inY (y : Nat → Nat) (i : Nat) : List Char := (inputText (ysOf y)).drop i
/-- 실제 큐 -/
def Qy (y : Nat → Nat) (m : Nat) : List Dat → List Int
  | [] => []
  | a :: r => List.replicate m (a.val (lt' y)) ++ r.map (Dat.val (lt' y))

/-- 큐에 있는 값들의 꼴. D 는 지금까지 큐에 들어온 것 모두이다. -/
structure Rep0 (D : List Dat) (s : Keep.St) : Prop where
  l : s.l = D.map isF
  wf : Keep.Wf s
  e : s.m = 1 ∨ s.h < s.l.length
  fine : ∀ d ∈ D, d.Fine
  nd : (ids (D.drop s.h)).Nodup
  lt : ∀ i ∈ ids (D.drop s.h), i < s.g ∧ kd i = true
/-- 큐에 숫자가 둘 이상 있을 때 -/
structure Rep (D : List Dat) (s : Keep.St) : Prop extends Rep0 D s where
  two : Keep.nf s.l s.h + 2 ≤ s.l.count true
  g3 : 3 ≤ s.g
/-- 어느 입력이든 지금 상태에서 끝까지 가서 옳은 답을 낸다. -/
def RunY (g : List (List Char)) (k : Ctl) (D : List Dat) (s : Keep.St) : Prop :=
  ∀ y, Yy y → ∃ n T, veval wrap64 g n k 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = some T ∧ Accept (ysOf y) T
/-- 자릿수가 모두 홀수인 입력을 모두 함께 돌려 자리 k, 큐의 꼴 s 에 왔다. 큐에는 숫자가 둘 이상 있다. -/
def Sym (g : List (List Char)) (k : Ctl) (s : Keep.St) : Prop := ∃ D, Rep D s ∧ RunY g k D s

/-! ### 잃으면 모순 -/

theorem in_same {y y' i} (h : Yy y) (h' : Yy y') (e : ∀ k, i ≤ k → lt' y k = lt' y' k) : inY y i = inY y' i := by
  unfold inY; rw [ys_inp h, ys_inp h']
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
  have := e (i+n) (by omega)
  unfold lt' at this
  exact Char.ext (UInt32.toNat_inj.1 (by have : (lc y (i+n)).toNat = (lc y' (i+n)).toNat := by omega
                                         exact this))
theorem clashY (R : RunY g k D s) {y y'} (ha : Apart y y') (hi : ∀ j, s.g ≤ j → lt' y j = lt' y' j) {f L} (e : vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = .ok f [] 21 L (inY y s.g))
    (e' : vexec wrap64 (fetch g k) 21 (Qy y' s.m (D.drop s.h)) (inY y' s.g) = .ok f [] 21 L (inY y' s.g)) : False := by
  obtain ⟨n, T, a1, a2⟩ := R y ha.1
  obtain ⟨n', T', b1, b2⟩ := R y' ha.2.1
  obtain ⟨m, _, a3⟩ := vstep' a1 e
  obtain ⟨m', _, b3⟩ := vstep' b1 e'
  rw [in_same ha.1 ha.2.1 hi] at a3
  have := veval_det _ _ _ _ _ _ _ _ a3 b3; subst this
  exact ha.no a2 b2
theorem val_same {d : Dat} {x x'} (h : ∀ i, d.id = some i → x i = x' i) : d.val x = d.val x' := by
  cases d with | con c => rfl | fr i p c => show wrap64 _ = wrap64 _; rw [h i rfl]
theorem maps_same {L : List Dat} {x x'} (h : ∀ i ∈ ids L, x i = x' i) : L.map (Dat.val x) = L.map (Dat.val x') :=
  List.map_congr_left fun d hd => val_same fun i hi => h i (mem_ids.2 ⟨d, hd, hi⟩)
theorem RunY.next (R : RunY g k D s) {f D' s'} (e : ∀ y, Yy y → vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = .ok f [] 21 (Qy y s'.m (D'.drop s'.h)) (inY y s'.g)) :
    RunY g (Aheui.next g k f) D' s' := fun y hy => by
  obtain ⟨n, T, a1, a2⟩ := R y hy
  obtain ⟨m, _, a3⟩ := vstep' a1 (e y hy)
  exact ⟨m, T, a3, a2⟩

/-! ### 명령 하나 -/

theorem Rep.len (H : Rep D s) : s.h + 2 ≤ D.length := by
  have h1 := H.two
  have h2 : (s.l.drop s.h).count true + Keep.nf s.l s.h = s.l.count true := by
    unfold Keep.nf; rw [Nat.add_comm, ← List.count_append, List.take_append_drop]
  have h3 : (s.l.drop s.h).count true ≤ (s.l.drop s.h).length := List.count_le_length
  rw [List.length_drop, H.l, List.length_map] at h3
  rw [H.l] at h1 h2; omega
theorem Rep0.shape (H : Rep0 D s) (hl : s.h + 2 ≤ D.length) : ∃ a b r, D.drop s.h = a :: b :: r ∧ s.l[s.h]? = some (isF a) ∧ s.l[s.h+1]? = some (isF b) := by
  have e1 : D.drop s.h = D[s.h] :: D.drop (s.h+1) := List.drop_eq_getElem_cons (by omega)
  have e2 : D.drop (s.h+1) = D[s.h+1] :: D.drop (s.h+1+1) := List.drop_eq_getElem_cons (by omega)
  exact ⟨_, _, _, by rw [e1, e2], by rw [H.l, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl, by rw [H.l, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl⟩

theorem Rep0.mk' (H : Rep0 D s) {c s' D'} (e : Keep.step kd c s = some s') (l : s'.l = D'.map isF) (fine : ∀ d ∈ D', d.Fine) (nd : (ids (D'.drop s'.h)).Nodup)
    (lt : ∀ i ∈ ids (D'.drop s'.h), i < s'.g ∧ kd i = true) : Rep0 D' s' :=
  ⟨l, (Keep.step_ok H.wf e).wf, Keep.step_e H.wf e, fine, nd, lt⟩
theorem nk_mono {a b} (h : a ≤ b) : Keep.nk kd a ≤ Keep.nk kd b := by
  obtain ⟨c, rfl⟩ := Nat.le.dest h
  induction c with
  | zero => exact Nat.le_refl _
  | succ c ih => exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
theorem Rep.run (H : Rep D s) {z s' D'} (e : Keep.run kd z s = some s') (H' : Rep0 D' s') : Rep D' s' := by
  have K := Keep.run_ok z H.wf e
  have h1 := K.alive; have h2 := H.two; have h3 := K.g; have := H.g3
  have h4 := nk_mono (show s.g ≤ s'.g by omega)
  exact ⟨H', by omega, by omega⟩

theorem nd_snoc {L : List Dat} {v : Dat} (h : (ids L).Nodup) (hv : ∀ i, v.id = some i → i ∉ ids L) : (ids (L ++ [v])).Nodup := by
  rw [ids_app, List.nodup_append]
  refine ⟨h, by cases v <;> simp [ids, Dat.id], fun a ha b hb e => ?_⟩
  exact hv b (ids_one.1 hb) (e ▸ ha)
theorem drop_snoc (D : List Dat) (v) {n} (h : n ≤ D.length) : (D ++ [v]).drop n = D.drop n ++ [v] := List.drop_append_of_le_length h

def cm : Op → List Cm
  | .dup => [.dup] | .br => [.br] | .pop => [.br] | .sub => [.sub] | .readChr => [.rd] | _ => []

theorem run1 {κ c s s'} (h : Keep.step κ c s = some s') : Keep.run κ [c] s = some s' := by simp only [Keep.run, h]

theorem Qy_con (y m a L) : Qy y (m+1) (a :: L) = a.val (lt' y) :: (List.replicate m (a.val (lt' y)) ++ L.map (Dat.val (lt' y))) := rfl
theorem Qy_one (y : Nat → Nat) (L) : Qy y 1 L = L.map (Dat.val (lt' y)) := by cases L <;> rfl
theorem Qy_snoc (y m a L v) : Qy y m (a :: L ++ [v]) = Qy y m (a :: L) ++ [v.val (lt' y)] := by
  show _ ++ List.map _ (L ++ [v]) = (_ ++ _) ++ _; rw [List.map_append, List.append_assoc]; rfl

/-- 맨 앞의 숫자 하나를 잃으면 모순이다. -/
theorem lose1 (H : Rep0 D s) (R : RunY g k D s) {i p c L} (hD : D.drop s.h = .fr i p c :: L) (hg : s.g < 355) {F : List Int → List Int} {f}
    (e : ∀ y, Yy y → vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = .ok f [] 21 (F (L.map (Dat.val (lt' y)))) (inY y s.g)) : False := by
  have h1 := H.lt i (by rw [hD]; exact List.mem_cons_self ..)
  have h2 := H.nd; rw [hD, ids_fr, List.nodup_cons] at h2
  obtain ⟨y, y', a1, a2⟩ := one_apart h1.2 (by omega)
  have e1 := e y a1.1
  rw [maps_same (x := lt' y) (x' := lt' y') (fun j hj => a2 j (fun h => h2.1 (h ▸ hj)))] at e1
  exact clashY R a1 (fun j hj => a2 j (by omega)) e1 (e y' a1.2.1)

/-- 맨 앞의 두 숫자를 합치면 모순이다. -/
theorem lose2 (H : Rep0 D s) (R : RunY g k D s) {i p c j q d r} (hD : D.drop s.h = .fr i p c :: .fr j q d :: r) (hg : s.g < 355) (hm : s.m = 1) (ho : fetch g k = .sub) : False := by
  have h1 := H.lt i (by rw [hD]; exact List.mem_cons_self ..)
  have h1' := H.lt j (by rw [hD]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h2 := H.nd; rw [hD, ids_fr, ids_fr, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at h2
  have hp : (Dat.fr i p c).Fine := H.fine _ (List.mem_of_mem_drop (hD ▸ List.mem_cons_self ..))
  have hp := hp.1
  have hq : (Dat.fr j q d).Fine := H.fine _ (List.mem_of_mem_drop (hD ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hq := hq.1
  obtain ⟨y, y', a1, a3, a2⟩ := two_apart h1.2 h1'.2 (by omega) (by omega) h2.1.1 (q := - p * q) (by rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide)
  have e : ∀ y, Yy y → vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) =
      .ok true [] 21 (r.map (Dat.val (lt' y)) ++ [wrap64 (wrap64 (q * lt' y j + d) - wrap64 (p * lt' y i + c))]) (inY y s.g) := fun y _ => by rw [ho, hD, hm]; rfl
  have e1 := e y a1.1
  rw [maps_same (x := lt' y) (x' := lt' y') (fun j' hj => a2 j' (fun h => h2.1.2 (h ▸ hj)) (fun h => h2.2.1 (h ▸ hj))),
    show wrap64 (wrap64 (q * lt' y j + d) - wrap64 (p * lt' y i + c)) = wrap64 (wrap64 (q * lt' y' j + d) - wrap64 (p * lt' y' i + c)) by
      rw [wrap_l, wrap_r, wrap_l, wrap_r]; congr 1
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp at a3 ⊢ <;> omega] at e1
  exact clashY R a1 (fun j hj => a2 j (by omega) (by omega)) e1 (e y' a1.2.1)

/-- 끝나거나 처음 찍으면 틀린다. -/
theorem no_halt (R : RunY g k D s) : fetch g k ≠ .halt := by
  obtain ⟨y, y', hy, _, _, f1, _⟩ := first_two 0
  obtain ⟨n, T, a1, a2⟩ := R y hy
  obtain ⟨t, rfl⟩ := f1 T a2
  intro h
  cases n with
  | zero => cases a1
  | succ n => simp only [veval, h, vexec] at a1; cases a1
theorem no_print0 (H : Rep0 D s) (R : RunY g k D s) {a L} (hD : D.drop s.h = a :: L) : fetch g k ≠ .printChr := by
  have hm := H.wf.m
  obtain ⟨m, hm⟩ : ∃ m, s.m = m + 1 := ⟨s.m - 1, by omega⟩
  obtain ⟨y, y', hy, hy', e, f1, f2⟩ := first_two (a.id.getD 0)
  obtain ⟨n, T, a1, a2⟩ := R y hy
  obtain ⟨n', T', b1, b2⟩ := R y' hy'
  obtain ⟨t, rfl⟩ := f1 T a2
  obtain ⟨t', rfl⟩ := f2 T' b2
  intro h
  rw [hD, hm] at a1 b1
  obtain ⟨_, u, _, a3⟩ := vstep a1 (by rw [h]; rfl)
  obtain ⟨_, u', _, b3⟩ := vstep b1 (by rw [h]; rfl)
  have : a.val (lt' y) = a.val (lt' y') := val_same fun i hi => by rw [hi] at e; exact e
  rw [this] at a3
  simp only [List.cons_append, List.cons.injEq] at a3 b3
  exact absurd (a3.1.trans b3.1.symm) (by decide)
theorem no_print (H : Rep D s) (R : RunY g k D s) : fetch g k ≠ .printChr ∧ fetch g k ≠ .halt := by
  obtain ⟨a, b, r, hD, _⟩ := H.shape H.len
  exact ⟨no_print0 H.toRep0 R hD, no_halt R⟩

/-! ### 한 걸음 -/

/-- 어느 입력에서나 명령 하나로 s 에서 s' 이 되고 f 쪽으로 나간다. 그동안 큐에 들어온 것은 D 로 시작한다. -/
def SymE (g : List (List Char)) (D : List Dat) (k : Ctl) (f : Bool) (s s' : Keep.St) : Prop := ∃ D', D <+: D' ∧ Rep0 D' s' ∧
  ∀ y, Yy y → vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = .ok f [] 21 (Qy y s'.m (D'.drop s'.h)) (inY y s'.g)

/-- 그동안 큐에 들어온 것이 D 로 시작한다. -/
def SymX (g : List (List Char)) (D : List Dat) (k : Ctl) (s : Keep.St) : Prop := ∃ D', D <+: D' ∧ Rep D' s ∧ RunY g k D' s

theorem sym_step0 (hok : Okay [.sub] (fetch g k)) (H : Rep0 D s) (R : RunY g k D s) (hne : s.h < D.length) (hsub : fetch g k = .sub → s.m = 1 → s.h + 2 ≤ D.length) (hg : s.g < 355) :
    ∃ f s', Keep.run kd (cm (fetch g k)) s = some s' ∧ SymE g D k f s s' ∧ (fetch g k ≠ .br → f = true) ∧ (fetch g k ≠ .printChr ∧ fetch g k ≠ .halt) ∧
      (fetch g k = .br → ∀ a, D[s.h]? = some a → ∀ y, Yy y → decide (a.val (lt' y) ≠ 0) = f) := by
  obtain ⟨a, L, hD, l0⟩ : ∃ a L, D.drop s.h = a :: L ∧ s.l[s.h]? = some (isF a) :=
    ⟨D[s.h], _, List.drop_eq_getElem_cons hne, by rw [H.l, List.getElem?_map, List.getElem?_eq_getElem hne]; rfl⟩
  have hm := H.wf.m
  have hDh : D[s.h]? = some a := by have := congrArg (·[0]?) hD; simpa using this
  have np : fetch g k ≠ .printChr ∧ fetch g k ≠ .halt := ⟨no_print0 H R hD, no_halt R⟩
  have hin : D.drop (s.h+1) = L := by rw [← List.drop_drop, hD]; rfl
  have fa : a.Fine := H.fine _ (List.mem_of_mem_drop (hD ▸ List.mem_cons_self ..))
  have nd := H.nd; rw [hD] at nd
  have hlt := H.lt; rw [hD] at hlt
  have nd1 : (ids L).Nodup := nodup_tail nd
  have sub1 : ∀ i ∈ ids L, i ∈ ids (a :: L) := fun i hi => by
    rw [mem_ids] at hi ⊢; obtain ⟨d, h1, h2⟩ := hi; exact ⟨d, List.mem_cons_of_mem _ h1, h2⟩
  have same : ∀ {f}, (∀ y, Yy y → vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = .ok f [] 21 (Qy y s.m (D.drop s.h)) (inY y s.g)) → SymE g D k f s s :=
    fun e => ⟨D, List.prefix_rfl, H, e⟩
  -- 버리기 (`ㅊ`, `마`)
  have drop1 : ∀ f, (∀ y, Yy y → ∀ v l, Qy y s.m (D.drop s.h) = v :: l → v = a.val (lt' y) → vexec wrap64 (fetch g k) 21 (v :: l) (inY y s.g) = .ok f [] 21 l (inY y s.g)) →
      ∃ s', Keep.run kd [.br] s = some s' ∧ SymE g D k f s s' := fun f e => by
    by_cases h2 : 2 ≤ s.m
    · obtain ⟨m, h2⟩ : ∃ m, s.m = m + 2 := ⟨s.m - 2, by omega⟩
      have st : Keep.step kd .br s = some { s with m := m + 1 } := by simp only [Keep.step, l0]; rw [if_pos (by omega), h2]; rfl
      refine ⟨_, run1 st, D, List.prefix_rfl, H.mk' st H.l H.fine H.nd H.lt, fun y hy => ?_⟩
      have q : Qy y s.m (D.drop s.h) = a.val (lt' y) :: Qy y (m+1) (D.drop s.h) := by rw [hD, h2]; rfl
      rw [q]; exact e y hy _ _ q rfl
    · have h2 : s.m = 1 := by omega
      have q : ∀ y, Qy y s.m (D.drop s.h) = a.val (lt' y) :: L.map (Dat.val (lt' y)) := fun y => by rw [hD, h2]; rfl
      cases a with
      | fr i p c => exact (lose1 H R hD hg (F := id) (fun y hy => by rw [q]; exact e y hy _ _ (q y) rfl)).elim
      | con c =>
        have st : Keep.step kd .br s = some { s with h := s.h + 1 } := by simp only [Keep.step, l0]; rw [if_neg (by omega)]; rfl
        refine ⟨_, run1 st, D, List.prefix_rfl, H.mk' st H.l H.fine (by show (ids (D.drop (s.h+1))).Nodup; rw [hin]; exact nd1) (by show ∀ i ∈ ids (D.drop (s.h+1)), _; rw [hin]; exact fun i hi => hlt i (sub1 i hi)), fun y hy => ?_⟩
        show _ = VEff.ok f [] 21 (Qy y s.m (D.drop (s.h+1))) _
        rw [q, hin, h2, Qy_one]; exact e y hy _ _ (q y) rfl
  have pushD : ∀ v, D.map isF ++ [isF v] = (D ++ [v]).map isF := fun _ => by rw [List.map_append]; rfl
  have fineD : ∀ {v : Dat}, v.Fine → ∀ d ∈ D ++ [v], d.Fine := fun hv d hd => by
    rcases List.mem_append.1 hd with h | h
    · exact H.fine d h
    · rw [List.mem_singleton.1 h]; exact hv
  rcases hok with e | e | e | e | e | e | e | e | ⟨e, _⟩
  · exact ⟨true, s, by rw [e]; rfl, same (fun y hy => by rw [e]; rfl), fun _ => rfl, np, by rw [e]; exact fun h => by cases h⟩
  · exact absurd e np.2
  · exact absurd e np.1
  · obtain ⟨s', a1, a2⟩ := drop1 true (fun y hy v l _ _ => by rw [e]; rfl)
    exact ⟨true, s', by rw [e]; exact a1, a2, fun _ => rfl, np, by rw [e]; exact fun h => by cases h⟩
  · -- ㅊ
    obtain ⟨f, hf⟩ : ∃ f, ∀ y, Yy y → decide (a.val (lt' y) ≠ 0) = f := by
      cases a with
      | con c => exact ⟨decide (c ≠ 0), fun _ _ => rfl⟩
      | fr i p c => exact ⟨true, fun y hy => decide_eq_true (fr_ne (lt_odd hy (hlt i (List.mem_cons_self ..)).2) fa)⟩
    obtain ⟨s', a1, a2⟩ := drop1 f (fun y hy v l _ hv => by rw [e]; show VEff.ok (decide (v ≠ 0)) _ _ _ _ = _; rw [hv, hf y hy])
    exact ⟨f, s', by rw [e]; exact a1, a2, fun h => absurd e h, np, fun _ a' ha y hy => by rw [hDh] at ha; cases ha; exact hf y hy⟩
  · -- 밯
    have st : Keep.step kd .rd s = some { s with g := s.g + 1, l := s.l ++ [kd s.g] } := rfl
    have hF : isF (rdY s.g) = kd s.g := by unfold rdY; cases kd s.g <;> rfl
    have hid : ∀ i, (rdY s.g).id = some i → i = s.g ∧ kd i = true := fun i hi => by
      unfold rdY at hi; split at hi
      · rename_i h; cases hi; exact ⟨rfl, h⟩
      · cases hi
    have hd' : (D ++ [rdY s.g]).drop s.h = D.drop s.h ++ [rdY s.g] := drop_snoc D _ (by omega)
    refine ⟨true, _, by rw [e]; exact run1 st, ⟨D ++ [rdY s.g], List.prefix_append .., H.mk' st (by show s.l ++ _ = _; rw [H.l, ← hF]; exact pushD _) (fineD ?_) ?_ ?_, fun y hy => ?_⟩, fun _ => rfl, np, by rw [e]; exact fun h => by cases h⟩
    · unfold rdY; split
      · exact ⟨.inl rfl, by decide⟩
      · show (if s.g < 2 then (56:Int) else 10) % 2 = 0; split <;> decide
    · show (ids ((D ++ [rdY s.g]).drop s.h)).Nodup
      rw [hd']; exact nd_snoc H.nd fun i hi hm => by have := (H.lt i hm).1; have := (hid i hi).1; omega
    · show ∀ i ∈ ids ((D ++ [rdY s.g]).drop s.h), i < s.g + 1 ∧ _
      rw [hd', ids_app]; intro i hi
      rcases List.mem_append.1 hi with h | h
      · have := H.lt i h; exact ⟨by omega, this.2⟩
      · have := hid i (ids_one.1 h); exact ⟨by omega, this.2⟩
    · show _ = VEff.ok true [] 21 (Qy y s.m ((D ++ [rdY s.g]).drop s.h)) (inY y (s.g+1))
      rw [e, hd', hD, Qy_snoc, rdY_val hy]; unfold inY; rw [ys_read hy hg]; rfl
  · -- ㅃ
    have st : Keep.step kd .dup s = some { s with m := s.m + 1 } := by simp only [Keep.step]; rw [if_pos (by rw [H.l, List.length_map]; omega)]
    obtain ⟨m, h2⟩ : ∃ m, s.m = m + 1 := ⟨s.m - 1, by omega⟩
    exact ⟨true, _, by rw [e]; exact run1 st, ⟨D, List.prefix_rfl, H.mk' st H.l H.fine H.nd H.lt, fun y hy => by
      show _ = VEff.ok true [] 21 (Qy y (s.m+1) (D.drop s.h)) _
      rw [e, hD, h2]; rfl⟩, fun _ => rfl, np, by rw [e]; exact fun h => by cases h⟩
  · exact ⟨true, s, by rw [e]; rfl, same (fun y hy => by rw [e]; rfl), fun _ => rfl, np, by rw [e]; exact fun h => by cases h⟩
  · -- 타
    have e : fetch g k = .sub := by simpa using e
    rw [e]
    have zero : ∀ v : Int, wrap64 (v - v) = 0 := fun v => by rw [Int.sub_self]; rfl
    by_cases h3 : 3 ≤ s.m
    · obtain ⟨m, h3⟩ : ∃ m, s.m = m + 3 := ⟨s.m - 3, by omega⟩
      have st : Keep.step kd .sub s = some { s with m := m + 1, l := s.l ++ [false] } := by simp only [Keep.step, l0]; rw [if_pos (by omega), h3]; rfl
      have hd' : (D ++ [Dat.con 0]).drop s.h = D.drop s.h ++ [Dat.con 0] := drop_snoc D _ (by omega)
      have hi' : ids (D.drop s.h ++ [Dat.con 0]) = ids (D.drop s.h) := by rw [ids_app]; exact List.append_nil _
      refine ⟨true, _, run1 st, ⟨D ++ [Dat.con 0], List.prefix_append .., H.mk' st (by show s.l ++ _ = _; rw [H.l]; exact pushD (.con 0)) (fineD (v := .con 0) (show (0:Int) % 2 = 0 by decide))
        (by show (ids ((D ++ [Dat.con 0]).drop s.h)).Nodup; rw [hd', hi']; exact H.nd) (by show ∀ i ∈ ids ((D ++ [Dat.con 0]).drop s.h), _; rw [hd', hi']; exact H.lt), fun y hy => ?_⟩, fun _ => rfl, ⟨by decide, by decide⟩, fun h => by cases h⟩
      show _ = VEff.ok true [] 21 (Qy y (m+1) ((D ++ [Dat.con 0]).drop s.h)) _
      rw [e, hd', hD, h3, Qy_snoc]
      show VEff.ok true [] 21 (Qy y (m+1) (a :: L) ++ [wrap64 (a.val (lt' y) - a.val (lt' y))]) _ = _
      rw [zero]; rfl
    · by_cases h2 : s.m = 2
      · have q : ∀ y, vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = .ok true [] 21 (L.map (Dat.val (lt' y)) ++ [0]) (inY y s.g) := fun y => by
          rw [e, hD, h2]
          show VEff.ok true [] 21 (L.map (Dat.val (lt' y)) ++ [wrap64 (a.val (lt' y) - a.val (lt' y))]) _ = _
          rw [zero]
        cases a with
        | fr i p c => exact (lose1 H R hD hg (F := (· ++ [0])) (fun y _ => q y)).elim
        | con c =>
          have st : Keep.step kd .sub s = some { s with h := s.h + 1, m := 1, l := s.l ++ [false] } := by simp only [Keep.step, l0]; rw [if_neg (by omega), if_pos h2]; rfl
          have hd' : (D ++ [Dat.con 0]).drop (s.h+1) = L ++ [Dat.con 0] := by rw [drop_snoc D _ (by omega), hin]
          have hi' : ids (L ++ [Dat.con 0]) = ids L := by rw [ids_app]; exact List.append_nil _
          refine ⟨true, _, run1 st, ⟨D ++ [Dat.con 0], List.prefix_append .., H.mk' st (by show s.l ++ _ = _; rw [H.l]; exact pushD (.con 0)) (fineD (v := .con 0) (show (0:Int) % 2 = 0 by decide))
            (by show (ids ((D ++ [Dat.con 0]).drop (s.h+1))).Nodup; rw [hd', hi']; exact nd1) (by show ∀ i ∈ ids ((D ++ [Dat.con 0]).drop (s.h+1)), _; rw [hd', hi']; exact fun i hi => hlt i (sub1 i hi)), fun y hy => ?_⟩, fun _ => rfl, ⟨by decide, by decide⟩, fun h => by cases h⟩
          show _ = VEff.ok true [] 21 (Qy y 1 ((D ++ [Dat.con 0]).drop (s.h+1))) _
          rw [q, hd', Qy_one, List.map_append]; rfl
      · have h1 : s.m = 1 := by omega
        obtain ⟨b, r, rfl, l1⟩ : ∃ b r, L = b :: r ∧ s.l[s.h+1]? = some (isF b) := by
          obtain ⟨a', b, r, h1', _, h3'⟩ := H.shape (hsub e h1)
          rw [hD] at h1'; cases h1'; exact ⟨b, r, rfl, h3'⟩
        have hlen := hsub e h1
        have hin2 : D.drop (s.h+2) = r := by rw [← List.drop_drop, hD]; rfl
        have fb : b.Fine := H.fine _ (List.mem_of_mem_drop (hD ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        have sub2 : ∀ i ∈ ids r, i ∈ ids (b :: r) := fun i hi => by
          rw [mem_ids] at hi ⊢; obtain ⟨d, h1, h2⟩ := hi; exact ⟨d, List.mem_cons_of_mem _ h1, h2⟩
        -- 둘을 합친 값 v
        have go : ∀ v : Dat, isF v = (isF a || isF b) → (isF a && isF b) = false → v.Fine → (∀ i, v.id = some i → i ∈ ids (a :: b :: r) ∧ i ∉ ids r) →
            (∀ y, wrap64 (b.val (lt' y) - a.val (lt' y)) = v.val (lt' y)) →
            ∃ f s', Keep.run kd (cm .sub) s = some s' ∧ SymE g D k f s s' ∧ (Op.sub ≠ .br → f = true) ∧ (Op.sub ≠ .printChr ∧ Op.sub ≠ .halt) ∧
              (Op.sub = .br → ∀ a, D[s.h]? = some a → ∀ y, Yy y → decide (a.val (lt' y) ≠ 0) = f) := fun v v1 v2 v3 v4 v5 => by
          have st : Keep.step kd .sub s = some { s with h := s.h + 2, l := s.l ++ [isF a || isF b] } := by simp only [Keep.step, l0, l1]; rw [if_neg (by omega), if_neg h2, v2]; rfl
          have hd' : (D ++ [v]).drop (s.h+2) = r ++ [v] := by rw [drop_snoc D _ (by omega), hin2]
          refine ⟨true, _, run1 st, ⟨D ++ [v], List.prefix_append .., H.mk' st (by show s.l ++ _ = _; rw [H.l, ← v1]; exact pushD _) (fineD v3)
            (by show (ids ((D ++ [v]).drop (s.h+2))).Nodup; rw [hd']; exact nd_snoc (nodup_tail nd1) fun i hi => (v4 i hi).2)
            (by
              show ∀ i ∈ ids ((D ++ [v]).drop (s.h+2)), _
              rw [hd', ids_app]; intro i hi
              rcases List.mem_append.1 hi with h | h
              · exact hlt i (sub1 i (sub2 i h))
              · exact hlt i (v4 i (ids_one.1 h)).1), fun y hy => ?_⟩, fun _ => rfl, ⟨by decide, by decide⟩, fun h => by cases h⟩
          show _ = VEff.ok true [] 21 (Qy y s.m ((D ++ [v]).drop (s.h+2))) _
          rw [e, hd', hD, h1, Qy_one, Qy_one, List.map_append]
          show VEff.ok true [] 21 (r.map (Dat.val (lt' y)) ++ [wrap64 (b.val (lt' y) - a.val (lt' y))]) _ = _
          rw [v5]; rfl
        cases a with
        | con c =>
          have fa : c % 2 = 0 := fa
          cases b with
          | con d =>
            have fb : d % 2 = 0 := fb
            exact go (.con (wrap64 (d - c))) rfl rfl (by show wrap64 (d - c) % 2 = 0; unfold wrap64; omega) (fun i hi => by cases hi) (fun y => rfl)
          | fr j q d =>
            refine go (.fr j q (d - c)) rfl rfl ⟨fb.1, by have := fb.2; omega⟩ (fun i hi => ?_) (fun y => ?_)
            · cases hi; exact ⟨List.mem_cons_self .., (List.nodup_cons.1 nd1).1⟩
            · show wrap64 (wrap64 _ - c) = wrap64 _; rw [wrap_r]; congr 1; omega
        | fr i p c =>
          cases b with
          | con d =>
            have fb : d % 2 = 0 := fb
            refine go (.fr i (-p) (d - c)) rfl rfl ⟨by have := fa.1; omega, by have := fa.2; omega⟩ (fun i hi => ?_) (fun y => ?_)
            · cases hi; exact ⟨List.mem_cons_self .., (List.nodup_cons.1 nd).1⟩
            · show wrap64 (d - wrap64 _) = wrap64 _; rw [wrap_l]; congr 1; rw [Int.neg_mul]; omega
          | fr j q d => exact (lose2 H R hD hg h1 e).elim

theorem sym_step (hok : Okay [.sub] (fetch g k)) (H : Rep D s) (R : RunY g k D s) (hg : s.g < 355) :
    ∃ f s', Keep.run kd (cm (fetch g k)) s = some s' ∧ SymX g D (next g k f) s' ∧ (fetch g k ≠ .br → f = true) ∧ (fetch g k ≠ .printChr ∧ fetch g k ≠ .halt) ∧
      (fetch g k = .br → ∀ a, D[s.h]? = some a → ∀ y, Yy y → decide (a.val (lt' y) ≠ 0) = f) := by
  obtain ⟨f, s', a1, ⟨D', p, H', E⟩, a2⟩ := sym_step0 hok H.toRep0 R (by have := H.len; omega) (fun _ _ => H.len) hg
  exact ⟨f, s', a1, ⟨D', p, H.run a1 H', R.next E⟩, a2⟩

/-! ### 낱말 하나 -/

theorem krun_app {κ s'} : ∀ {z s}, Keep.run κ z s = some s' → ∀ z', Keep.run κ (z ++ z') s = Keep.run κ z' s' := by
  intro z; induction z with
  | nil => intro s h z'; cases h; rfl
  | cons c z ih =>
    intro s h z'
    simp only [List.cons_append, Keep.run] at h ⊢
    split at h
    · cases h
    · exact ih h z'

/-- `ㅊ` 에서 늘 b 쪽으로 나갈 때, k 에서 n 걸음 동안의 명령 -/
def wd (g : List (List Char)) (b : Bool) (k : Ctl) : Nat → List Cm
  | 0 => []
  | n+1 => wd g b k n ++ cm (fetch g (itb g b n k))

/-- 읽을 글자가 남아 있는 한 정해진 길을 그대로 가거나, 어느 `ㅊ` 에서 반대쪽으로 나간다. 맨 앞이 그대로인 동안 `ㅊ` 은 그 값만 본다. -/
theorem sym_walk (hok : ∀ k, Okay [.sub] (fetch g k)) (b : Bool) (H : Rep D s) (R : RunY g k D s) : ∀ n, s.g + (wd g b k n).count .rd ≤ 354 →
    (∃ s', Keep.run kd (wd g b k n) s = some s' ∧ SymX g D (itb g b n k) s' ∧ (∀ j, j < n → fetch g (itb g b j k) ≠ .printChr ∧ fetch g (itb g b j k) ≠ .halt) ∧
      (s'.h = s.h → ∀ a, D[s.h]? = some a → ∀ y, Yy y → ∀ j, j < n → fetch g (itb g b j k) = .br → decide (a.val (lt' y) ≠ 0) = b)) ∨
    ∃ j, j < n ∧ fetch g (itb g b j k) = .br ∧ ∃ s', Sym g (next g (itb g b j k) !b) s' ∧ s'.g ≤ s.g + (wd g b k n).count .rd := by
  intro n; induction n with
  | zero => intro _; exact .inl ⟨s, rfl, ⟨D, List.prefix_rfl, H, R⟩, fun j h => absurd h (by omega), fun _ _ _ _ _ j h => absurd h (by omega)⟩
  | succ n ih =>
    intro hn
    simp only [wd, List.count_append] at hn
    rcases ih (by omega) with ⟨s1, a1, ⟨D1, p1, H1, R1⟩, a3, a4⟩ | ⟨j, h1, h2, s1, h3, h4⟩
    · have K := Keep.run_ok _ H.wf a1
      have e1 := K.g; rw [Keep.rds_eq] at e1
      obtain ⟨f, s2, b1, ⟨D2, p2, H2, R2⟩, b3, b4, b5⟩ := sym_step (hok _) H1 R1 (by omega)
      have K2 := Keep.run_ok _ K.wf b1
      have e2 := K2.g; rw [Keep.rds_eq] at e2
      by_cases hb : fetch g (itb g b n k) = .br ∧ f ≠ b
      · right; refine ⟨n, by omega, hb.1, s2, ?_, by simp only [wd, List.count_append]; omega⟩
        rw [show (!b) = f by have := hb.2; cases f <;> cases b <;> simp at this ⊢]; exact ⟨D2, H2, R2⟩
      · left
        have hf : fetch g (itb g b n k) = .br → f = b := fun h => Classical.byContradiction fun h' => hb ⟨h, h'⟩
        refine ⟨s2, by simp only [wd]; rw [krun_app a1]; exact b1, ⟨D2, p1.trans p2, H2, ?_⟩, fun j hj => ?_, fun hh a ha y hy j hj hr => ?_⟩
        · show RunY g (nxb g b _) D2 s2; unfold nxb
          by_cases h : fetch g (itb g b n k) = .br
          · rw [if_pos h]; exact hf h ▸ R2
          · rw [if_neg h]; exact b3 h ▸ R2
        · by_cases h : j = n
          · subst h; exact b4
          · exact a3 j (by omega)
        · have := K.hh; have := K2.hh
          have h1 : s1.h = s.h := by omega
          by_cases h : j = n
          · subst h; rw [← hf hr]
            refine b5 hr a ?_ y hy
            obtain ⟨t, rfl⟩ := p1
            obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.1 ha
            rw [h1, List.getElem?_append_left hl]; exact ha
          · exact a4 h1 a ha y hy j (by omega) hr
    · right; exact ⟨j, by omega, h2, s1, h3, by simp only [wd, List.count_append]; omega⟩

theorem cm_rd (o : Op) : (cm o).count .rd = if o = .readChr then 1 else 0 := by cases o <;> rfl
theorem itb_go {b n} : ∀ {m}, m ≤ n → (∀ j, j < n → fetch g (go g j k) ≠ .br) → itb g b m k = go g m k := by
  intro m; induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro hm h
    show nxb g b (itb g b m k) = next g (go g m k) true
    rw [ih (by omega) h]; unfold nxb; rw [if_neg (h m (by omega))]
theorem go_eq {a c} (h : go g a k = go g c k) : ∀ j, go g (a + j) k = go g (c + j) k := by
  intro j; induction j with
  | zero => exact h
  | succ j ih => show next g (go g (a+j) k) true = next g (go g (c+j) k) true; rw [ih]
theorem go_s (h : k.s ≤ 2) : ∀ n, (go g n k).s ≤ 2 := by
  intro n; induction n with
  | zero => exact h
  | succ n ih => exact next_s ih

/-- 곧장 찍는 길에서는 같은 자리에 다시 서지 않으므로 (글자 수)·12 개보다 많이 읽지 못한다. -/
theorem hits_reads {k : Ctl} {b n} (hs : k.s ≤ 2) (h1 : fetch (rows src) (go (rows src) n k) = .printChr) (h2 : ∀ j, j < n → fetch (rows src) (go (rows src) j k) ≠ .br ∧ ¬ fetch (rows src) (go (rows src) j k) = .printChr) :
    (wd (rows src) b k n).count .rd ≤ hangulCount src * (4 * 3) := by
  let L : Nat → List Ctl := fun m => ((List.range m).filter fun j => decide (fetch (rows src) (go (rows src) j k) = .readChr)).map fun j => go (rows src) j k
  have e : ∀ m, m ≤ n → (wd (rows src) b k m).count .rd = (L m).length := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [wd, L, List.range_succ, List.filter_append, List.map_append, List.length_append, List.count_append]
      rw [ih (by omega), itb_go (n := n) (by omega) (fun j hj => (h2 j hj).1)]
      congr 1
      rw [cm_rd]; by_cases hr : fetch (rows src) (go (rows src) m k) = .readChr <;> simp [hr]
  rw [e n (Nat.le_refl _)]
  refine (card_lk src).len _ ?_ fun x hx => ?_
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine ((List.pairwise_lt_range (n := n)).filter _).imp_of_mem fun {a c} ha hc hac he => ?_
    have hc := List.mem_range.1 (List.mem_filter.1 hc).1
    have := go_eq he (n - c)
    rw [show c + (n - c) = n by omega] at this
    exact (h2 (a + (n - c)) (by omega)).2 (this ▸ h1)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact ⟨by rw [of_decide_eq_true (List.mem_filter.1 hj).2]; decide, go_s hs j⟩

/-- 읽을 글자가 넉넉히 남았을 때 곧장 찍는 길로 들어서면 틀린다. -/
theorem no_exit (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) {k s} (S : Sym (rows src) k s) (hs : k.s ≤ 2) (hg : s.g + hangulCount src * (4 * 3) ≤ 354)
    (h : Hits (rows src) (fun k => fetch (rows src) k = .printChr) k) : False := by
  obtain ⟨n, h1, h2⟩ := h
  have hr := hits_reads (b := true) hs h1 h2
  obtain ⟨D0, H0, R0⟩ := S
  rcases sym_walk hok true H0 R0 n (by omega) with ⟨s', _, ⟨D, _, H, R⟩, _⟩ | ⟨j, a1, a2, _⟩
  · rw [itb_go (n := n) (Nat.le_refl _) (fun j hj => (h2 j hj).1)] at R
    exact (no_print H R).1 h1
  · rw [itb_go (n := n) (by omega) (fun j hj => (h2 j hj).1)] at a2
    exact (h2 j a1).1 a2

theorem itb_s {b} (h : k.s ≤ 2) : ∀ n, (itb g b n k).s ≤ 2 := by
  intro n; induction n with
  | zero => exact h
  | succ n ih => exact next_s ih

/-! ### 맨 앞이 그대로면 끝나지 않는다 -/

/-- 맨 앞의 사본만으로 할 수 있는 명령 하나. 남은 큐와 입력이 무엇이든 같은 쪽으로 간다. -/
theorem still_step {o v m m' b} (hok : Okay [.sub] o) (hp : o ≠ .printChr ∧ o ≠ .halt) (hb : o = .br → decide (v ≠ (0:Int)) = b) (h1 : 1 ≤ m) (h : Keep.still (cm o) m = some m') (r J) :
    1 ≤ m' ∧ ∃ r' J', vexec wrap64 o 21 (List.replicate m v ++ r) J = .ok (if o = .br then b else true) [] 21 (List.replicate m' v ++ r') J' := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases hok with e | e | e | e | e | e | e | e | ⟨e, _⟩
  · subst e; cases h; exact ⟨h1, r, J, rfl⟩
  · exact absurd e hp.2
  · exact absurd e hp.1
  · subst e; simp only [cm, Keep.still] at h; split at h
    · cases h; exact ⟨by omega, r, J, rfl⟩
    · cases h
  · subst e; simp only [cm, Keep.still] at h; split at h
    · cases h; refine ⟨by omega, r, J, ?_⟩
      show VEff.ok (decide (v ≠ 0)) _ _ _ _ = _; rw [hb rfl, if_pos rfl]; rfl
    · cases h
  · subst e; cases h
    cases J with
    | nil => exact ⟨h1, r ++ [-1], [], by rw [← List.append_assoc]; rfl⟩
    | cons c J => exact ⟨h1, r ++ [(c.toNat : Int)], J, by rw [← List.append_assoc]; rfl⟩
  · subst e; cases h; exact ⟨by omega, r, J, rfl⟩
  · subst e; cases h; exact ⟨h1, r, J, rfl⟩
  · have e : o = .sub := by simpa using e
    subst e; simp only [cm, Keep.still] at h; split at h
    · obtain ⟨n, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
      cases h; exact ⟨by omega, r ++ [wrap64 (v - v)], J, by rw [← List.append_assoc]; rfl⟩
    · cases h
theorem still_app : ∀ {z m m'} z', Keep.still (z ++ z') m = some m' → ∃ m1, Keep.still z m = some m1 ∧ Keep.still z' m1 = some m' := by
  intro z; induction z with
  | nil => intro m m' z' h; exact ⟨m, rfl, h⟩
  | cons c z ih =>
    intro m m' z' h
    cases c <;> simp only [List.cons_append, Keep.still] at h ⊢
    · exact ih z' h
    · split at h
      · rename_i hc; rw [if_pos hc]; exact ih z' h
      · cases h
    · split at h
      · rename_i hc; rw [if_pos hc]; exact ih z' h
      · cases h
    · exact ih z' h
theorem still_walk (hok : ∀ k, Okay [.sub] (fetch g k)) {b v} {T : List Char} : ∀ n, (∀ j, j < n → fetch g (itb g b j k) ≠ .printChr ∧ fetch g (itb g b j k) ≠ .halt) →
    (∀ j, j < n → fetch g (itb g b j k) = .br → decide (v ≠ (0:Int)) = b) → ∀ {N m m' r J}, 1 ≤ m → Keep.still (wd g b k n) m = some m' → veval wrap64 g N k 21 (List.replicate m v ++ r) J = some T →
    1 ≤ m' ∧ ∃ N' r' J', N' + n ≤ N ∧ veval wrap64 g N' (itb g b n k) 21 (List.replicate m' v ++ r') J' = some T := by
  intro n; induction n with
  | zero => intro _ _ N m m' r J h1 h2 h3; cases h2; exact ⟨h1, N, r, J, Nat.le_refl _, h3⟩
  | succ n ih =>
    intro hp hb N m m' r J h1 h2 h3
    obtain ⟨m1, a1, a2⟩ := still_app _ h2
    obtain ⟨b1, N1, r1, J1, b2, b3⟩ := ih (fun j hj => hp j (by omega)) (fun j hj => hb j (by omega)) h1 a1 h3
    obtain ⟨c1, r2, J2, c2⟩ := still_step (hok _) (hp n (by omega)) (hb n (by omega)) b1 a2 r1 J1
    obtain ⟨N2, d1, d2⟩ := vstep' b3 c2
    exact ⟨c1, N2, r2, J2, by omega, d2⟩

/-- 한 바퀴에 사본이 줄지 않으면 `ㅊ` 은 늘 같은 값만 보고, 입력이 끝나도 같은 길을 영원히 돈다. -/
theorem no_still (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) {b k s0 s1 n z} (hE : ∀ k', fetch (rows src) k' = .br → Hits (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k' !b))
    (w : Keep.Wf s0) (h0 : Keep.run kd z s0 = some s1) (S : Sym (rows src) k s1) (hs : k.s ≤ 2) (hret : itb (rows src) b n k = k) (hz : wd (rows src) b k n = z) (hn : 1 ≤ n)
    (hg : s1.g + z.count .rd + hangulCount src * (4 * 3) ≤ 354) (hd : 0 ≤ Keep.dls z) : False := by
  obtain ⟨D, H, R⟩ := S
  rcases sym_walk hok b H R n (by rw [hz]; omega) with ⟨s2, a1, _, a3, a4⟩ | ⟨i, _, b1, s', b2, b3⟩
  · rw [hz] at a1
    obtain ⟨hh, e, he⟩ := Keep.second w h0 a1 hd
    obtain ⟨a, c, r, hD, _⟩ := H.shape H.len
    have ha : D[s1.h]? = some a := by have := congrArg (·[0]?) hD; simpa using this
    obtain ⟨y, _, hy, _⟩ := first_two 0
    have hb := a4 hh a ha y hy
    obtain ⟨N, T, h1, _⟩ := R y hy
    rw [hD] at h1
    have loop : ∀ N x r J, veval wrap64 (rows src) N k 21 (List.replicate (s1.m + x) (a.val (lt' y)) ++ r) J = some T → False := by
      intro N; induction N using Nat.strongRecOn with
      | ind N ih =>
        intro x r J h
        obtain ⟨_, N', r', J', c1, c2⟩ := still_walk hok n a3 hb (by have := H.wf.m; omega) (by rw [hz]; exact Keep.still_add z x he) h
        rw [hret, show s1.m + e + x = s1.m + (e + x) by omega] at c2
        exact ih N' (by omega) _ _ _ c2
    exact loop N 0 _ _ h1
  · rw [hz] at b3
    exact no_exit hok b2 (next_s (itb_s hs i)) (by omega) (hE _ b1)

/-- **낱말 하나는 숫자를 잃는다 (`타`).** `ㅊ` 에서 b 의 반대쪽으로 나가면 곧장 찍고, b 쪽으로만 나가면 k 로 돌아온다고 하자. 그 한 바퀴의 명령이 z 이다.
  입력을 다 읽기 전에 M 바퀴를 돌 수 있다면, 한 바퀴에 `타`, `ㅃ` 이 많아야 한다.
  글자의 수나 배치, `ㅊ` 의 모음에 조건이 없다. -/
theorem lap_needs (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) {b k s n M} (hE : ∀ k', fetch (rows src) k' = .br → Hits (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k' !b))
    (S : Sym (rows src) k s) (hs : k.s ≤ 2) (hret : itb (rows src) b n k = k) {z} (hz : wd (rows src) b k n = z) (hr : 1 ≤ z.count .rd)
    (hM : s.l.length - s.h + s.m + (z.count .sub + z.count .rd) * (s.l.length - s.h + s.m + 2) + 2 ≤ M)
    (hg : s.g + z.count .rd * M + hangulCount src * (4 * 3) ≤ 354) :
    z.count .rd + 4 ≤ 2 * z.count .sub ∧ 2 * z.count .sub + 2 * z.count .br + z.count .rd ≤ 2 * z.count .dup := by
  let F : Nat → Keep.St := fun j => Nat.rec s (fun _ x => (Keep.run kd z x).getD x) j
  have key : ∀ j, j < M → Sym (rows src) k (F j) → (F j).g = s.g + z.count .rd * j → Keep.run kd z (F j) = some (F (j+1)) ∧ Sym (rows src) k (F (j+1)) ∧ (F (j+1)).g = s.g + z.count .rd * (j+1) := by
    intro j hj a1 a2
    have : z.count .rd * (j+1) ≤ z.count .rd * M := Nat.mul_le_mul_left _ hj
    rw [Nat.mul_succ] at this
    obtain ⟨D, H, R⟩ := a1
    rcases sym_walk hok b H R n (by rw [hz]; omega) with ⟨s', b1, ⟨D', _, b2⟩, _⟩ | ⟨i, _, b1, s', b2, b3⟩
    · rw [hz] at b1; rw [hret] at b2
      have b2 : Sym (rows src) k s' := ⟨D', b2⟩
      have e : F (j+1) = s' := by show (Keep.run kd z (F j)).getD (F j) = s'; rw [b1]; rfl
      have wf : Keep.Wf (F j) := H.wf
      have := (Keep.run_ok _ wf b1).g; rw [Keep.rds_eq] at this
      rw [e]; exact ⟨b1, b2, by rw [this, a2, Nat.mul_succ]; omega⟩
    · rw [hz] at b3
      exact (no_exit hok b2 (next_s (itb_s hs i)) (by omega) (hE _ b1)).elim
  have all : ∀ j, j ≤ M → Sym (rows src) k (F j) ∧ (F j).g = s.g + z.count .rd * j := by
    intro j; induction j with
    | zero => intro _; exact ⟨S, rfl⟩
    | succ j ih => intro h; have a := ih (by omega); exact (key j (by omega) a.1 a.2).2
  obtain ⟨D, H, _⟩ := S
  rcases Keep.keep_needs (S := F) ⟨H.wf, fun j hj => (key j hj (all j (by omega)).1 (all j (by omega)).2).1, fun j => kd_dig H.g3 j⟩ hr hM with h | h
  · exfalso
    have a := all (0+1) (by omega)
    have : z.count .rd * 2 ≤ z.count .rd * M := Nat.mul_le_mul_left _ (by omega)
    refine no_still hok hE H.wf (key 0 (by omega) (all 0 (by omega)).1 (all 0 (by omega)).2).1 a.1 hs hret hz ?_ (by rw [a.2]; omega) (by rw [Keep.dls_eq]; omega)
    cases n with
    | zero => rw [← hz] at hr; exact absurd hr (Nat.not_succ_le_zero 0)
    | succ n => omega
  · exact h

end Aheui
#print axioms Aheui.lap_needs
