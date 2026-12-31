import SubWord
/-! # 되풀이를 시작할 때의 큐는 길지 않다
  첫 숫자를 읽기 전에 `상` 을 지난다고 하자. 그 뒤로 명령이 뒤집히는 것은 큐에 값이 하나 이하일 때뿐이다.
  마지막으로 뒤집힌 때부터는 `ㅊ` 에서 늘 b 쪽으로 나가므로 길이 코드만으로 정해지고, 그동안 `밯` 과 `ㅃ` 으로 는 것보다 큐가 길 수 없다. -/
namespace Aheui
open Keep (Cm)
variable {src : List Char} {g : List (List Char)} {k : Ctl} {D : List Dat} {s : Keep.St} {b : Bool}

/-- 큐의 길이(맨 앞의 사본도 센다). 빈 큐도 1 로 센다. -/
def qs (s : Keep.St) : Nat := s.m + (s.l.length - s.h)
/-- 명령 z 로 큐가 많아야 이만큼 는다. -/
def gr (z : List Cm) : Nat := z.count .rd + z.count .dup
theorem gr_app (a b) : gr (a ++ b) = gr a + gr b := by unfold gr; rw [List.count_append, List.count_append]; omega
theorem qs_run {κ z s s'} (w : Keep.Wf s) (h : Keep.run κ z s = some s') : qs s' ≤ qs s + gr z := by
  have K := Keep.run_ok z w h
  have h1 := K.mh; have h2 := K.len; have h3 := K.wf.h; have h4 := w.h
  rw [Keep.dls_eq] at h1; rw [Keep.pus_eq] at h2
  unfold qs gr; omega

/-- 어느 큐에서나 한 걸음: 명령이 되거나, 값이 모자라 그대로 뒤집힌다. -/
theorem any_step (hok : Okay [.sub] (fetch g k)) (H : Rep0 D s) (R : RunY g k D s) (hg : s.g < 355) :
    ∃ f s' D', Rep0 D' s' ∧ (∀ y, Yy y → vexec wrap64 (fetch g k) 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = .ok f [] 21 (Qy y s'.m (D'.drop s'.h)) (inY y s'.g)) ∧
      ((Keep.run kd (cm (fetch g k)) s = some s' ∧ (fetch g k ≠ .br → f = true) ∧ fetch g k ≠ .printChr) ∨ (s' = s ∧ qs s ≤ 2)) := by
  have hl : s.l.length = D.length := by rw [H.l, List.length_map]
  have hw := H.wf.h
  by_cases hne : s.h < D.length
  · by_cases hs : fetch g k = .sub ∧ s.m = 1 ∧ D.length < s.h + 2
    · obtain ⟨a, ha⟩ : ∃ a, D.drop s.h = [a] := ⟨D[s.h], by rw [List.drop_eq_getElem_cons hne, List.drop_eq_nil_of_le (by omega)]⟩
      exact ⟨false, s, D, H, fun y _ => by rw [hs.1, ha, hs.2.1]; rfl, .inr ⟨rfl, by unfold qs; omega⟩⟩
    · obtain ⟨f, s', a1, ⟨D', _, a2, a3⟩, a4, a5, _⟩ := sym_step0 hok H R hne (fun h1 h2 => Classical.byContradiction fun h3 => hs ⟨h1, h2, by omega⟩) hg
      exact ⟨f, s', D', a2, a3, .inl ⟨a1, a4, a5.1⟩⟩
  · have hD : D.drop s.h = [] := List.drop_eq_nil_of_le (by omega)
    have hm : s.m = 1 := by have := H.e; omega
    have hq : qs s ≤ 2 := by unfold qs; omega
    rcases hok with e | e | e | e | e | e | e | e | ⟨e, _⟩
    · exact ⟨true, s, D, H, fun y _ => by rw [e]; rfl, .inl ⟨by rw [e]; rfl, fun _ => rfl, by rw [e]; decide⟩⟩
    · exact absurd e (no_halt R)
    · exact ⟨false, s, D, H, fun y _ => by rw [e, hD]; rfl, .inr ⟨rfl, hq⟩⟩
    · exact ⟨false, s, D, H, fun y _ => by rw [e, hD]; rfl, .inr ⟨rfl, hq⟩⟩
    · exact ⟨false, s, D, H, fun y _ => by rw [e, hD]; rfl, .inr ⟨rfl, hq⟩⟩
    · have st : Keep.step kd .rd s = some { s with g := s.g + 1, l := s.l ++ [kd s.g] } := rfl
      have hF : isF (rdY s.g) = kd s.g := by unfold rdY; cases kd s.g <;> rfl
      have hd' : (D ++ [rdY s.g]).drop s.h = [rdY s.g] := by rw [drop_snoc D _ (by omega), hD]; rfl
      refine ⟨true, _, D ++ [rdY s.g], H.mk' st (by show s.l ++ _ = _; rw [H.l, ← hF, List.map_append]; rfl) (fun d hd => ?_) ?_ ?_, fun y hy => ?_, .inl ⟨by rw [e]; exact run1 st, fun _ => rfl, by rw [e]; decide⟩⟩
      · rcases List.mem_append.1 hd with h | h
        · exact H.fine d h
        · rw [List.mem_singleton.1 h]; unfold rdY; split
          · exact ⟨.inl rfl, by decide⟩
          · show (if s.g < 2 then (56:Int) else 10) % 2 = 0; split <;> decide
      · show (ids ((D ++ [rdY s.g]).drop s.h)).Nodup
        rw [hd']; unfold rdY; split <;> simp [ids, Dat.id]
      · show ∀ i ∈ ids ((D ++ [rdY s.g]).drop s.h), i < s.g + 1 ∧ _
        rw [hd']; intro i hi
        have hi := ids_one.1 hi
        unfold rdY at hi; split at hi
        · rename_i h; cases hi; exact ⟨by omega, h⟩
        · cases hi
      · show _ = VEff.ok true [] 21 (Qy y s.m ((D ++ [rdY s.g]).drop s.h)) (inY y (s.g+1))
        rw [e, hd', hD, hm, Qy_one y [rdY s.g], List.map_singleton, rdY_val hy]; unfold inY; rw [ys_read hy hg]; rfl
    · exact ⟨false, s, D, H, fun y _ => by rw [e, hD]; rfl, .inr ⟨rfl, hq⟩⟩
    · exact ⟨true, s, D, H, fun y _ => by rw [e]; show VEff.ok true [] 21 (if 21 = 21 then _ else _) _ = _; rw [if_pos rfl], .inl ⟨by rw [e]; rfl, fun _ => rfl, by rw [e]; decide⟩⟩
    · have e : fetch g k = .sub := by simpa using e
      exact ⟨false, s, D, H, fun y _ => by rw [e, hD]; rfl, .inr ⟨rfl, hq⟩⟩

/-! ### 마지막으로 뒤집힌 때부터의 길 -/

theorem itb_add (n) : ∀ m, itb g b (n + m) k = itb g b m (itb g b n k) := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => show nxb g b (itb g b (n+m) k) = nxb g b _; rw [ih]
theorem wd_add (n) : ∀ m, wd g b k (n + m) = wd g b k n ++ wd g b (itb g b n k) m := by
  intro m; induction m with
  | zero => exact (List.append_nil _).symm
  | succ m ih => show wd g b k (n+m) ++ cm (fetch g (itb g b (n+m) k)) = _ ++ (_ ++ _); rw [ih, itb_add, List.append_assoc]

/-- k0 에서 b 쪽 길로 n 걸음 온 자리가 k 이다. 그동안 큐는 는 만큼보다 길지 않고, n 걸음 앞에서는 다섯 글자를 읽지 못했다. -/
structure From (g : List (List Char)) (b : Bool) (k0 : Ctl) (g0 n : Nat) (k : Ctl) (s : Keep.St) : Prop where
  s0 : k0.s ≤ 2
  at_ : itb g b n k0 = k
  q : qs s ≤ 2 + gr (wd g b k0 n)
  gg : s.g = g0 + (wd g b k0 n).count .rd
  ear : ∀ m, m < n → g0 + (wd g b k0 m).count .rd < 5

/-- 숫자를 잃지 않았다: 읽은 숫자가 모두 큐에 있다. -/
def Al (s : Keep.St) : Prop := s.l.count true = Keep.nf s.l s.h + Keep.nk kd s.g
theorem Al.run {z s s'} (w : Keep.Wf s) (h : Keep.run kd z s = some s') (a : Al s) : Al s' := by
  have := (Keep.run_ok z w h).alive; unfold Al at a ⊢; omega

/-- 다섯 글자를 읽는 때까지 간다. 그때 숫자 둘이 큐에 있다. -/
theorem reach (hok : ∀ k, Okay [.sub] (fetch g k)) (hE : ∀ k', fetch g k' = .br → Hits g (fun k => fetch g k = .printChr) (next g k' !b)) {y} (hy : Yy y) {T} :
    ∀ N k D s, Rep0 D s → RunY g k D s → Al s → s.g ≤ 5 → k.s ≤ 2 → ((∃ k0 g0 n, From g b k0 g0 n k s) ∨ Hits g (fun k => fetch g k = .printChr) k) →
    veval wrap64 g N k 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = some T →
    ∃ k s, Sym g k s ∧ s.g = 5 ∧ k.s ≤ 2 ∧ ((∃ k0 g0 n, From g b k0 g0 n k s) ∨ Hits g (fun k => fetch g k = .printChr) k) := by
  intro N; induction N with
  | zero => intro k D s _ _ _ _ _ _ h; cases h
  | succ N ih =>
    intro k D s H R A hg ks I h
    by_cases h5 : s.g = 5
    · have : Keep.nk kd 5 = 2 := by decide
      have a : s.l.count true = _ := A
      exact ⟨k, s, ⟨D, ⟨H, by rw [h5] at a; omega, by omega⟩, R⟩, h5, ks, I⟩
    · obtain ⟨f, s', D', H', E, c⟩ := any_step (hok k) H R (by omega)
      have h' : veval wrap64 g N (next g k f) 21 (Qy y s'.m (D'.drop s'.h)) (inY y s'.g) = some T := by
        obtain ⟨T', a1, a2⟩ := veval_ok (E y hy) h; rw [a1, a2]; rfl
      rcases c with ⟨c1, c2, c3⟩ | ⟨rfl, c2⟩
      · have K := Keep.run_ok _ H.wf c1
        have hg' := K.g; rw [Keep.rds_eq, cm_rd] at hg'
        refine ih _ D' s' H' (R.next E) (A.run H.wf c1) (by split at hg' <;> omega) (next_s ks) ?_ h'
        rcases I with ⟨k0, g0, n, F⟩ | ⟨m, m1, m2⟩
        · by_cases hf : fetch g k = .br ∧ f ≠ b
          · right; rw [show f = !b by have := hf.2; cases f <;> cases b <;> simp at this ⊢]; exact hE k hf.1
          · left; refine ⟨k0, g0, n+1, F.s0, ?_, ?_, ?_, fun m hm => ?_⟩
            · show nxb g b (itb g b n k0) = _; rw [F.at_]; unfold nxb
              by_cases hb : fetch g k = .br
              · rw [if_pos hb]; congr 1; exact Classical.byContradiction fun h => hf ⟨hb, fun e => h e.symm⟩
              · rw [if_neg hb, c2 hb]
            · have := qs_run H.wf c1; have := F.q
              show _ ≤ 2 + gr (wd g b k0 n ++ cm (fetch g (itb g b n k0))); rw [F.at_, gr_app]; omega
            · show _ = g0 + (wd g b k0 n ++ cm (fetch g (itb g b n k0))).count .rd
              rw [F.at_, List.count_append, cm_rd]; have := F.gg; omega
            · by_cases h : m = n
              · subst h; have := F.gg; omega
              · exact F.ear m (by omega)
        · right
          cases m with
          | zero => exact absurd m1 c3
          | succ m =>
            have h0 := (m2 0 (by omega)).1
            rw [c2 h0]
            have sh : ∀ j, go g j (next g k true) = go g (j+1) k := by
              intro j; induction j with
              | zero => rfl
              | succ j ih => show next g (go g j _) true = next g (go g (j+1) k) true; rw [ih]
            exact ⟨m, by rw [sh]; exact m1, fun j hj => by rw [sh]; exact m2 (j+1) (by omega)⟩
      · refine ih _ D' _ H' (R.next E) A hg (next_s ks) (.inl ⟨next g k f, _, 0, next_s ks, rfl, by show qs _ ≤ 2 + 0; omega, rfl, fun m hm => absurd hm (by omega)⟩) h'

/-! ### 되풀이가 있다 -/

/-- 읽을 글자가 남아 있으면 정해진 길을 따라 또 읽는다. -/
theorem next_read (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (hE : ∀ k', fetch (rows src) k' = .br → Hits (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k' !b)) {y} (hy : Yy y) {T} :
    ∀ N k D s, Rep D s → RunY (rows src) k D s → k.s ≤ 2 → s.g + hangulCount src * (4 * 3) ≤ 354 → veval wrap64 (rows src) N k 21 (Qy y s.m (D.drop s.h)) (inY y s.g) = some T →
    ∃ v, (wd (rows src) b k v).count .rd = 0 ∧ fetch (rows src) (itb (rows src) b v k) = .readChr := by
  intro N; induction N with
  | zero => intro k D s _ _ _ _ h; cases h
  | succ N ih =>
    intro k D s H R ks hg h
    by_cases hr : fetch (rows src) k = .readChr
    · exact ⟨0, rfl, hr⟩
    · obtain ⟨f, s', a1, ⟨D', _, H', E⟩, a2, _⟩ := sym_step0 (hok k) H.toRep0 R (by have := H.len; omega) (fun _ _ => H.len) (by omega)
      have hg' := (Keep.run_ok _ H.wf a1).g; rw [Keep.rds_eq, cm_rd, if_neg hr] at hg'
      have H'' := H.run a1 H'
      have hf : next (rows src) k f = nxb (rows src) b k := by
        unfold nxb
        by_cases hb : fetch (rows src) k = .br
        · rw [if_pos hb]; congr 1
          apply Classical.byContradiction; intro hne
          refine no_exit hok (k := next (rows src) k f) ⟨D', H'', R.next E⟩ (next_s ks) (by omega) ?_
          rw [show f = !b by cases f <;> cases b <;> simp at hne ⊢]; exact hE k hb
        · rw [if_neg hb, a2 hb]
      obtain ⟨T', b1, rfl⟩ := veval_ok (E y hy) h
      obtain ⟨v, v1, v2⟩ := ih _ D' s' H'' (R.next E) (next_s ks) (by omega) b1
      rw [hf] at v1 v2
      have e1 : itb (rows src) b (1+v) k = itb (rows src) b v (nxb (rows src) b k) := itb_add 1 v
      have e2 : wd (rows src) b k (1+v) = cm (fetch (rows src) k) ++ wd (rows src) b (nxb (rows src) b k) v := wd_add 1 v
      exact ⟨1+v, by rw [e2, List.count_append, v1, cm_rd, if_neg hr], by rw [e1]; exact v2⟩

theorem Sym.walk (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (hE : ∀ k', fetch (rows src) k' = .br → Hits (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k' !b))
    (S : Sym (rows src) k s) (ks : k.s ≤ 2) (n) (hg : s.g + (wd (rows src) b k n).count .rd + hangulCount src * (4 * 3) ≤ 354) :
    ∃ s', Sym (rows src) (itb (rows src) b n k) s' ∧ s'.g = s.g + (wd (rows src) b k n).count .rd ∧ qs s' ≤ qs s + gr (wd (rows src) b k n) := by
  obtain ⟨D, H, R⟩ := S
  rcases sym_walk hok b H R n (by omega) with ⟨s', a1, ⟨D', _, a2⟩, _⟩ | ⟨j, _, a2, s', a3, a4⟩
  · have := (Keep.run_ok _ H.wf a1).g; rw [Keep.rds_eq] at this
    exact ⟨s', ⟨D', a2⟩, this, qs_run H.wf a1⟩
  · exact (no_exit hok a3 (next_s (itb_s ks j)) (by omega) (hE _ a2)).elim

theorem visits (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (hE : ∀ k', fetch (rows src) k' = .br → Hits (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k' !b))
    (S : Sym (rows src) k s) (ks : k.s ≤ 2) : ∀ c, s.g + c + hangulCount src * (4 * 3) ≤ 354 →
    ∃ v, (wd (rows src) b k v).count .rd = c ∧ fetch (rows src) (itb (rows src) b v k) = .readChr := by
  have nr : ∀ {k s}, Sym (rows src) k s → k.s ≤ 2 → s.g + hangulCount src * (4 * 3) ≤ 354 → ∃ v, (wd (rows src) b k v).count .rd = 0 ∧ fetch (rows src) (itb (rows src) b v k) = .readChr := by
    intro k s S ks hg
    obtain ⟨D, H, R⟩ := S
    obtain ⟨y, _, hy, _⟩ := first_two 0
    obtain ⟨N, T, h, _⟩ := R y hy
    exact next_read hok hE hy N k D s H R ks hg h
  intro c; induction c with
  | zero => intro hg; exact nr S ks hg
  | succ c ih =>
    intro hg
    obtain ⟨v, v1, v2⟩ := ih (by omega)
    have e : (wd (rows src) b k (v+1)).count .rd = c + 1 := by show (_ ++ cm _).count .rd = _; rw [List.count_append, v1, v2]; rfl
    obtain ⟨s', a1, a2, _⟩ := S.walk hok hE ks (v+1) (by omega)
    obtain ⟨w, w1, w2⟩ := nr a1 (itb_s ks _) (by omega)
    exact ⟨v+1+w, by rw [wd_add, List.count_append, e, w1], by rw [itb_add]; exact w2⟩

theorem wd_mono {n m} (h : n ≤ m) : (wd g b k n).count .rd ≤ (wd g b k m).count .rd := by
  obtain ⟨j, rfl⟩ := Nat.le.dest h; rw [wd_add, List.count_append]; omega

/-- 읽는 되풀이가 있다. -/
theorem loops (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (hE : ∀ k', fetch (rows src) k' = .br → Hits (rows src) (fun k => fetch (rows src) k = .printChr) (next (rows src) k' !b))
    (S : Sym (rows src) k s) (ks : k.s ≤ 2) (hg : s.g + 2 * (hangulCount src * (4 * 3)) ≤ 354) :
    ∃ u n, itb (rows src) b n (itb (rows src) b u k) = itb (rows src) b u k ∧ 1 ≤ (wd (rows src) b (itb (rows src) b u k) n).count .rd := by
  classical
  let C := hangulCount src * (4 * 3)
  have hv := fun c (h : c ≤ C) => visits hok hE S ks c (by omega)
  let V : Nat → Nat := fun c => if h : c ≤ C then (hv c h).choose else 0
  have hV : ∀ c, c ≤ C → (wd (rows src) b k (V c)).count .rd = c ∧ fetch (rows src) (itb (rows src) b (V c) k) = .readChr := fun c h => by
    show (wd (rows src) b k (if h : c ≤ C then (hv c h).choose else 0)).count .rd = c ∧ fetch (rows src) (itb (rows src) b (if h : c ≤ C then (hv c h).choose else 0) k) = .readChr
    rw [dif_pos h]; exact (hv c h).choose_spec
  have : ∃ c c', c < c' ∧ c' ≤ C ∧ itb (rows src) b (V c) k = itb (rows src) b (V c') k := by
    apply Classical.byContradiction; intro hno
    have := (card_lk src).len ((List.range (C+1)).map fun c => itb (rows src) b (V c) k) (by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (List.pairwise_lt_range (n := C+1)).imp_of_mem fun {a c} _ hc hac he => hno ⟨a, c, hac, by have := List.mem_range.1 hc; omega, he⟩) (by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact ⟨by rw [(hV c (by have := List.mem_range.1 hc; omega)).2]; decide, itb_s ks _⟩)
    rw [List.length_map, List.length_range] at this
    exact absurd this (Nat.not_succ_le_self _)
  obtain ⟨c, c', h1, h2, h3⟩ := this
  have a := (hV c (by omega)).1; have a' := (hV c' h2).1
  have hlt : V c < V c' := by
    apply Classical.byContradiction; intro h
    have := wd_mono (g := rows src) (b := b) (k := k) (show V c' ≤ V c by omega); omega
  obtain ⟨n, hn⟩ := Nat.le.dest (Nat.le_of_lt hlt)
  refine ⟨V c, n, by rw [← itb_add, hn]; exact h3.symm, ?_⟩
  rw [← hn, wd_add, List.count_append, a] at a'; omega

/-! ### 합치기 -/

/-- 자릿수가 모두 홀수인 입력이면, 첫 숫자를 읽기 전에 아무것도 찍지 않고 `상` 을 지난다. -/
def Picks (g : List (List Char)) : Prop := ∃ k1 g0, g0 ≤ 3 ∧ ∀ y, Yy y → ∃ (t : Nat) (R : Nat → Conf), R 0 = (start, 0, [], inputText (ysOf y)) ∧
  (∀ n, n < t → qst g (R n) = some (R (n+1))) ∧ R t = (k1, 21, [], inY y g0)

theorem picks_run {A} (h : Solves wrap64 src) (hok : ∀ k, Okay A (fetch (rows src) k)) (hp : Picks (rows src)) :
    ∃ k1 g0, g0 ≤ 3 ∧ k1.s ≤ 2 ∧ RunY (rows src) k1 [] ⟨0, 1, g0, []⟩ := by
  obtain ⟨k1, g0, hg, hR⟩ := hp
  have key : ∀ y, Yy y → k1.s ≤ 2 ∧ ∃ n T, veval wrap64 (rows src) n k1 21 [] (inY y g0) = some T ∧ Accept (ysOf y) T := by
    intro y hy
    obtain ⟨t, R, r0, r1, r2⟩ := hR y hy
    obtain ⟨n, T, a1, a2⟩ := solve_veval h hok _ (ys_valid hy)
    have : ∀ j, j ≤ t → (R j).1.s ≤ 2 ∧ Out (rows src) (R j) T := by
      intro j; induction j with
      | zero => intro _; rw [r0]; exact ⟨show (1:Nat) ≤ 2 by decide, n, a1⟩
      | succ j ih =>
        intro hj
        obtain ⟨c1, m, c2⟩ := ih (by omega)
        obtain ⟨f, e1, e2⟩ := qst_inv (r1 j (by omega))
        obtain ⟨m', _, c3⟩ := vstep' c2 e1
        exact ⟨by rw [e2]; exact next_s c1, m', by rw [e2]; exact c3⟩
    obtain ⟨c1, m, c2⟩ := this t (Nat.le_refl _)
    rw [r2] at c1 c2
    exact ⟨c1, m, T, c2, a2⟩
  obtain ⟨y, _, hy, _⟩ := first_two 0
  exact ⟨k1, g0, hg, (key y hy).1, fun y hy => (key y hy).2⟩

/-- **시작할 때의 큐를 따지지 않는 꼴.** 한글 14자 이하이고 산술이 `타` 뿐이고 `ㅊ` 이 방향 모음을 가진 한 글자인 풀이가, 첫 숫자를 읽기 전에 `상` 을 지난다고 하자.
  그러면 자리 k0 과 방향 b 가 있어, k0 에서 b 쪽 길을 따라가면 앞 낱말 p 뒤에 읽는 되풀이 z 가 나온다.
  그런 p 와 z 가운데 글자가 넉넉한 것은 모두 `타` 와 `ㅃ` 이 많아야 한다. 큐에 관한 조건이 없다. -/
theorem sub_start (h : Solves wrap64 src) (hc : hangulCount src ≤ 14) (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (hd : OneDir (rows src)) (hp : Picks (rows src)) :
    ∃ b k0 g0, k0.s ≤ 2 ∧ g0 ≤ 5 ∧
      (∃ u n, 5 ≤ g0 + (wd (rows src) b k0 u).count .rd ∧ itb (rows src) b n (itb (rows src) b u k0) = itb (rows src) b u k0 ∧ 1 ≤ (wd (rows src) b (itb (rows src) b u k0) n).count .rd) ∧
      ∀ u n p z, wd (rows src) b k0 u = p → 5 ≤ g0 + p.count .rd → itb (rows src) b n (itb (rows src) b u k0) = itb (rows src) b u k0 → wd (rows src) b (itb (rows src) b u k0) n = z → 1 ≤ z.count .rd →
        g0 + p.count .rd + z.count .rd * (2 + gr p + (z.count .sub + z.count .rd) * (4 + gr p) + 2) + hangulCount src * (4 * 3) ≤ 354 →
        z.count .rd + 4 ≤ 2 * z.count .sub ∧ 2 * z.count .sub + 2 * z.count .br + z.count .rd ≤ 2 * z.count .dup := by
  have hok' : ∀ k, Okay arith (fetch (rows src) k) := fun k => by
    rcases hok k with e | e | e | e | e | e | e | e | ⟨_, e⟩ <;> unfold Okay <;> simp [e]
  obtain ⟨b, hE⟩ := one_exit h (by omega) hok' hd
  obtain ⟨k1, g1, hg1, ks1, R1⟩ := picks_run h hok hp
  obtain ⟨y, _, hy, _⟩ := first_two 0
  obtain ⟨N, T, hN, _⟩ := R1 y hy
  have H1 : Rep0 [] ⟨0, 1, g1, []⟩ := ⟨rfl, ⟨Nat.le_refl _, Nat.le_refl _⟩, .inl rfl, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h)⟩
  have A1 : Al ⟨0, 1, g1, []⟩ := by
    have : ∀ g < 4, Keep.nk kd g = 0 := by decide
    show 0 = 0 + Keep.nk kd g1; rw [this g1 (by omega)]
  obtain ⟨k, s, S, hg, ks, I⟩ := reach hok hE hy N k1 [] _ H1 R1 A1 (show g1 ≤ 5 by omega) ks1 (.inl ⟨k1, g1, 0, ks1, rfl, by show 1 + (0 - 0) ≤ 2 + 0; decide, rfl, fun m hm => absurd hm (by omega)⟩) hN
  rcases I with ⟨k0, g0, n0, F⟩ | I
  · have F1 := F.gg
    refine ⟨b, k0, g0, F.s0, by omega, ?_, fun u n p z hu h5 hret hz hr hb => ?_⟩
    · obtain ⟨u, n, a1, a2⟩ := loops hok hE S ks (by omega)
      refine ⟨n0 + u, n, by rw [wd_add, List.count_append]; omega, ?_, ?_⟩
      · rw [itb_add, F.at_]; exact a1
      · rw [itb_add, F.at_]; exact a2
    · have hle : n0 ≤ u := by
        apply Classical.byContradiction; intro hn
        have := F.ear u (by omega); rw [hu] at this; omega
      obtain ⟨v, rfl⟩ := Nat.le.dest hle
      rw [wd_add, F.at_] at hu
      have c1 : p.count .rd = (wd (rows src) b k0 n0).count .rd + (wd (rows src) b k v).count .rd := by rw [← hu, List.count_append]
      have c2 : gr p = gr (wd (rows src) b k0 n0) + gr (wd (rows src) b k v) := by rw [← hu, gr_app]
      obtain ⟨s', S', e1, e2⟩ := S.walk hok hE ks v (by omega)
      rw [itb_add, F.at_] at hret hz
      have hq : qs s' ≤ 2 + gr p := by have := F.q; omega
      have hm := Nat.mul_le_mul_left (z.count .sub + z.count .rd) (show qs s' + 2 ≤ 4 + gr p by omega)
      refine lap_needs hok hE S' (itb_s ks v) hret hz hr (M := 2 + gr p + (z.count .sub + z.count .rd) * (4 + gr p) + 2) ?_ (by omega)
      rw [show s'.l.length - s'.h + s'.m = qs s' by unfold qs; omega]; omega
  · exact (no_exit hok S ks (by omega) I).elim

end Aheui
#print axioms Aheui.sub_start
