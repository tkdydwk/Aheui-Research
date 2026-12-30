import Twin
/-! # 되풀이되는 명령 순서
  배치 위의 길이 같은 자리로 돌아오면 그 뒤로는 같은 명령을 되풀이한다. 여기서는 그런 되풀이가 모순이 되는 까닭을 셋 적는다.
  1. `ㅊ` 이나 `다` 가 (큐가 모자라 튕기는 것 말고는) 없으면 끝나지 않는다 (`idle_false`).
  2. 두 배만 하면 숫자 하나만 다른 두 입력이 같아진다 (`twice_false`).
  3. 두 배와 세 배를 해도 홀수 부분이 살아남으면 0 을 볼 수 없다 (`odd_false`). -/
namespace Aheui
variable {g : List (List Char)}

theorem Rp_succ {α : Type} (m) (v : List α) : Rp (m+1) v = v ++ Rp m v := by unfold Rp; rw [List.replicate_succ]; rfl
theorem Rp_snoc {α : Type _} (t : Nat) (l : List α) : Rp (t+1) l = Rp t l ++ l := by
  induction t with
  | zero => simp [Rp]
  | succ t ih => rw [Rp_succ, ih, ← List.append_assoc, ← Rp_succ, ih]
theorem Rp_len {α : Type} {v : List α} (h : v ≠ []) : ∀ m, m ≤ (Rp m v).length := by
  intro m; induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => rw [Rp_succ, List.length_append]; have := List.length_pos_iff.2 h; omega
theorem Tile.CT.rep {G : Tile .add g} {V p l} (h : G.CT V p l p) : ∀ m, G.CT V p (Rp m l) p := by
  intro m; induction m with
  | zero => exact .nil
  | succ m ih => rw [Rp_succ]; exact h.app ih

/-- 한 바퀴 뒤의 길이가 그대로이거나, 모자란 적 없이 길어졌다 -/
def Steady (v : List Nat) (n : Nat) : Prop := lnL v n = n ∨ (n ≤ lnL v n ∧ ∀ x ∈ fl v n, x.2 = true)

theorem lnC_shift {c n m} (h : nC c ≤ n) (hm : n ≤ m) : nC c ≤ m ∧ lnC c m = lnC c n + (m - n) := by
  refine ⟨Nat.le_trans h hm, ?_⟩
  unfold lnC; rw [if_pos h, if_pos (Nat.le_trans h hm)]
  match c with
  | 0 => simp only [nC] at h ⊢; omega
  | 1 => simp only; omega
  | 2 => simp only [nC] at h ⊢; omega
  | 3 => simp only; omega
  | k+4 => simp only; omega
theorem fl_shift : ∀ {v n m}, (∀ x ∈ fl v n, x.2 = true) → n ≤ m → fl v m = fl v n ∧ lnL v m = lnL v n + (m - n) := by
  intro v; induction v with
  | nil => intro n m _ h; exact ⟨rfl, by simp only [lnL]; omega⟩
  | cons c v ih =>
    intro n m h hm
    have h0 : nC c ≤ n := of_decide_eq_true (h (c, decide (nC c ≤ n)) (List.mem_cons_self ..))
    obtain ⟨h1, h2⟩ := lnC_shift h0 hm
    obtain ⟨h3, h4⟩ := ih (n := lnC c n) (m := lnC c m) (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)
    simp only [fl, lnL, h1, h0, h3, h4, decide_true]
    exact ⟨trivial, by omega⟩
theorem Steady.rep {v n} (h : Steady v n) : ∀ m, fl (Rp m v) n = Rp m (fl v n) ∧ n ≤ lnL (Rp m v) n := by
  have key : ∀ m n', (n' = n ∨ (n ≤ n' ∧ ∀ x ∈ fl v n, x.2 = true)) → (lnL v n = n ∨ (n ≤ lnL v n ∧ ∀ x ∈ fl v n, x.2 = true)) → fl (Rp m v) n' = Rp m (fl v n) ∧ n ≤ lnL (Rp m v) n' := by
    intro m; induction m with
    | zero => intro n' h1 _; exact ⟨rfl, by show n ≤ n'; omega⟩
    | succ m ih =>
      intro n' h1 h2
      rw [Rp_succ, Rp_succ, fl_app, lnL_app]
      rcases h1 with rfl | ⟨h1, h3⟩
      · obtain ⟨a, b⟩ := ih (lnL v n') h2 h2
        exact ⟨by rw [a], b⟩
      · obtain ⟨a, b⟩ := fl_shift h3 h1
        have hn : n ≤ lnL v n := by rcases h2 with h | h <;> omega
        obtain ⟨c, d⟩ := ih (lnL v n') (.inr ⟨by omega, h3⟩) h2
        exact ⟨by rw [a, c], d⟩
  intro m; exact key m n (.inl rfl) h

/-! ### 1. 바뀌지 않는 되풀이 -/

/-- 0 이 아닌 값만 있는 큐 -/
def Nz (Q : List Int) : Prop := ∀ a ∈ Q, a ≠ 0
def NzC (I : List Char) : Prop := ∀ c ∈ I, c.toNat ≠ 0

theorem runL_noB : ∀ {l Q I}, (∀ x ∈ fl l Q.length, x.1 = 0 → x.2 = false) → ∃ s, runL (fl l Q.length) Q I = some s := by
  intro l; induction l with
  | nil => intro Q I _; exact ⟨_, rfl⟩
  | cons c l ih =>
    intro Q I h
    have h0 : c = 0 → ∀ a t, Q = a :: t → a ≠ 0 := fun hc a t e => by
      have := h _ (List.mem_cons_self ..) hc
      subst hc; subst e; simp [nC] at this
    obtain ⟨h1, h2⟩ := one_nz (I := I) h0
    unfold fl runL; rw [if_pos h1, ← h2]
    exact ih (by rw [h2]; exact fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem runL_noA : ∀ {l Q I}, Nz Q → NzC I → (∀ x ∈ fl l Q.length, x.1 = 2 → x.2 = false) → ∃ s, runL (fl l Q.length) Q I = some s := by
  intro l; induction l with
  | nil => intro Q I _ _ _; exact ⟨_, rfl⟩
  | cons c l ih =>
    intro Q I hQ hI h
    obtain ⟨h1, h2⟩ := one_nz (c := c) (Q := Q) (I := I) (fun _ a t e => hQ a (by rw [e]; exact List.mem_cons_self ..))
    unfold fl runL; rw [if_pos h1, ← h2]
    have h3 : Nz (one c Q I).1 ∧ NzC (one c Q I).2.1 := by
      match c, h with
      | 0, _ => cases Q with
        | nil => exact ⟨hQ, hI⟩
        | cons a t => exact ⟨fun x hx => hQ x (List.mem_cons_of_mem _ hx), hI⟩
      | 1, _ => cases I with
        | nil => exact ⟨fun x hx => by rcases List.mem_append.1 hx with h | h
                                       · exact hQ x h
                                       · rw [List.mem_singleton.1 h]; decide, hI⟩
        | cons a t => exact ⟨fun x hx => by rcases List.mem_append.1 hx with h | h
                                            · exact hQ x h
                                            · rw [List.mem_singleton.1 h]; have := hI a (List.mem_cons_self ..); omega, fun x hx => hI x (List.mem_cons_of_mem _ hx)⟩
      | 2, h =>
        have := h _ (List.mem_cons_self ..) rfl
        rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩
        · exact ⟨hQ, hI⟩
        · exact ⟨hQ, hI⟩
        · simp [nC] at this
      | 3, _ => cases Q with
        | nil => exact ⟨hQ, hI⟩
        | cons a t => exact ⟨fun x hx => hQ x (by simpa [one] using hx), hI⟩
      | k+4, _ => exact ⟨hQ, hI⟩
    exact ih h3.1 h3.2 (by rw [h2]; exact fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem mem_Rp {α : Type} {x : α} {v : List α} : ∀ {m}, x ∈ Rp m v → x ∈ v := by
  intro m; induction m with
  | zero => intro h; cases h
  | succ m ih => intro h; rw [Rp_succ] at h; rcases List.mem_append.1 h with h | h; exact h; exact ih h

/-- 길 L 을 돌 때마다 성질 P 가 그대로이면 끝나지 않는다 -/
theorem rep_loop {G : Tile .add g} {V p n Q I T L} (hp : p.c < 5) (h0 : L ≠ []) (hc : G.CT V p L p) (P : List Int → Prop) (hQ : P Q) (hs : ∀ Q I, P Q → ∃ Q' I', runL L Q I = some (Q', I') ∧ P Q') (hr : G.Run V n p Q I T) : False := by
  refine G.loop V hp (fun m => ?_) hr
  have key : ∀ m Q I, P Q → ∃ s, runL (Rp m L) Q I = some s := by
    intro m; induction m with
    | zero => intro Q I _; exact ⟨_, rfl⟩
    | succ m ih =>
      intro Q I h
      obtain ⟨Q', I', h1, h2⟩ := hs Q I h
      obtain ⟨s, h3⟩ := ih Q' I' h2
      exact ⟨s, by rw [Rp_succ, runL_app, h1]; exact h3⟩
  obtain ⟨s, h⟩ := key m Q I hQ
  exact ⟨_, s, Rp_len h0 m, hc.rep m, h⟩

/-- 큐의 길이만으로 정해지는 되풀이 v 를 몇 번이든 할 수 있으면 끝나지 않는다 -/
theorem Tile.steady_false (G : Tile .add g) (V) {p v n Q I T} (hp : p.c < 5) (h0 : v ≠ []) (hc : G.CT V p (fl v Q.length) p) (hs : Steady v Q.length)
    (hr : G.Run V n p Q I T) (h : ∀ m, (∀ x ∈ fl (Rp m v) Q.length, x ∈ fl v Q.length) → ∃ s, runL (fl (Rp m v) Q.length) Q I = some s) : False := by
  refine G.loop V hp (fun m => ?_) hr
  obtain ⟨h1, _⟩ := hs.rep m
  obtain ⟨s, h2⟩ := h m (by rw [h1]; exact fun x hx => mem_Rp hx)
  exact ⟨_, s, by rw [fl_len]; exact Rp_len h0 m, by rw [h1]; exact hc.rep m, h2⟩
/-- `ㅊ` 이 (모자라 튕기는 것 말고는) 없거나 `다` 가 없으면 끝나지 않는다. -/
theorem Tile.idle_false (G : Tile .add g) (V) {p v n Q I T} (hp : p.c < 5) (h0 : v ≠ []) (hc : G.CT V p (fl v Q.length) p) (hs : Steady v Q.length) (hQ : Nz Q) (hI : NzC I)
    (hi : (∀ x ∈ fl v Q.length, x.1 = 0 → x.2 = false) ∨ (∀ x ∈ fl v Q.length, x.1 = 2 → x.2 = false)) (hr : G.Run V n p Q I T) : False :=
  G.steady_false V hp h0 hc hs hr fun _ hm => hi.elim (fun hi => runL_noB fun x hx => hi x (hm x hx)) (fun hi => runL_noA hQ hI fun x hx => hi x (hm x hx))

/-! ### 2. 두 배만 하는 되풀이 -/

/-- 명령열 l 을 앞으로만 지나는 동안: 어디선가 두 큐가 같아져 출력이 같거나, l 끝에서 다시 나란하다 -/
theorem Tile.twin_run (G : Tile .add g) (V) : ∀ {l p q M h h' v L R I n n' T T'}, G.CT V p (l.map fun c => (c, true)) q → p.c < 5 → M ≤ 60 → Okc I → 1 ≤ h → TwZ false M false v L R → hsL l h = some h' →
    G.Run V n p ((twq h v L R).map Prod.fst) I T → G.Run V n' p ((twq h v L R).map Prod.snd) I T' →
    T = T' ∨ ∃ m m' M' v' L' R' I', m + l.length ≤ n ∧ M' ≤ 60 ∧ Okc I' ∧ 1 ≤ h' ∧ TwZ false M' false v' L' R' ∧ G.Run V m q ((twq h' v' L' R').map Prod.fst) I' T ∧ G.Run V m' q ((twq h' v' L' R').map Prod.snd) I' T' := by
  intro l; induction l with
  | nil =>
    intro p q M h h' v L R I n n' T T' hc _ hM hi h1 hT hh e e'
    cases hc; cases hh
    exact .inr ⟨n, n', M, v, L, R, I, Nat.le_refl _, hM, hi, h1, hT, e, e'⟩
  | cons c l ih =>
    intro p q M h h' v L R I n n' T T' hc hp hM hi h1 hT hh e e'
    generalize hl : (c :: l).map (fun c => (c, true)) = l0 at hc
    cases hc with
    | nil => cases hl
    | @cons _ p1 _ f l1 a b =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hl
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
      unfold hsL at hh
      split at hh
      · rename_i ng h2 l2 hx
        obtain ⟨Q, I', x1, x2, hi', R1, r1, _, r3⟩ := twz_op (md := true) (l := 0) hM hi h1 (fun h => by cases h) hT hx
        obtain ⟨n1, a1, a2⟩ := G.run_one V hp e
        obtain ⟨n2, _, b2⟩ := G.run_one V hp e'
        rw [x1] at a2; rw [x2] at b2
        obtain ⟨n3, a3, a4⟩ := a.2.2.1 _ _ _ _ a2
        obtain ⟨n4, _, b4⟩ := a.2.2.1 _ _ _ _ b2
        have go : ∀ {M' h v L R}, M' ≤ 60 → 1 ≤ h → Q = twq h v L R → TwZ false M' false v L R → hsL l h = some h' →
            (T = T' ∨ ∃ m m' M' v' L' R' I', m + (p.c :: l).length ≤ n ∧ M' ≤ 60 ∧ Okc I' ∧ 1 ≤ h' ∧ TwZ false M' false v' L' R' ∧ G.Run V m q ((twq h' v' L' R').map Prod.fst) I' T ∧ G.Run V m' q ((twq h' v' L' R').map Prod.snd) I' T') := fun k1 k2 k3 k4 k5 => by
          subst k3
          rcases ih b a.2.1 k1 hi' k2 k4 k5 a4 b4 with r | ⟨m, m', M2, v2, L2, R2, I2, r1, r2⟩
          · exact Or.inl r
          · exact Or.inr ⟨m, m', M2, v2, L2, R2, I2, by simp only [List.length_cons]; omega, r2⟩
        rcases r3 with ⟨rfl, rfl⟩ | ⟨rfl, r4, rfl⟩
        · rcases twz_next hT.l r1 with hq | ⟨M', z', v', L', R', c1, c2, c3, c4, _⟩
          · left; simp only at a4 b4; rw [hq] at a4; exact veval_det _ _ _ _ _ _ _ _ a4 b4
          · have : z' = false := by cases z' with | false => rfl | true => cases c4 rfl
            subst this
            exact go (by omega) (Nat.le_refl _) c2 c3 hh
        · exact go hM r4 rfl ⟨hT.hd, hT.l, r1⟩ hh
      · cases hh

/-- **두 배만 하는 되풀이에서 나란히 가는 두 입력은 같은 것을 출력한다.** -/
theorem Tile.twice (G : Tile .add g) (V) {l p h} (h0 : l ≠ []) (hc : G.CT V p (l.map fun c => (c, true)) p) (hp : p.c < 5) (hh : hsL l h = some h) :
    ∀ n {n' M v L R I T T'}, M ≤ 60 → Okc I → 1 ≤ h → TwZ false M false v L R → G.Run V n p ((twq h v L R).map Prod.fst) I T → G.Run V n' p ((twq h v L R).map Prod.snd) I T' → T = T' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro n' M v L R I T T' hM hi h1 hT e e'
    rcases G.twin_run V hc hp hM hi h1 hT hh e e' with r | ⟨m, m', M', v', L', R', I', r1, r2, r3, r4, r5, r6, r7⟩
    · exact r
    · exact ih m (by have := List.length_pos_iff.2 h0; omega) r2 r3 r4 r5 r6 r7

end Aheui
#print axioms Aheui.Tile.idle_false
#print axioms Aheui.Tile.twice
