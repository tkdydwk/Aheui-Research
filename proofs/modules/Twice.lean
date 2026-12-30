import Trail
import Double
/-! # 되풀이되는 명령 순서
  배치 위의 길이 같은 자리로 돌아오면 그 뒤로는 같은 명령을 되풀이한다. 여기서는 그런 되풀이가 모순이 되는 까닭을 셋 적는다.
  1. `ㅊ` 이나 `다` 가 (큐가 모자라 튕기는 것 말고는) 없으면 끝나지 않는다 (`idle_false`).
  2. 두 배만 하면 숫자 하나만 다른 두 입력이 같아진다 (`twice_false`).
  3. 두 배와 세 배를 해도 홀수 부분이 살아남으면 0 을 볼 수 없다 (`odd_false`). -/
namespace Aheui
variable {g : List (List Char)}

/-- v 를 m 번 -/
def Rp {α : Type} (m : Nat) (v : List α) : List α := (List.replicate m v).flatten
theorem Rp_succ {α : Type} (m) (v : List α) : Rp (m+1) v = v ++ Rp m v := by unfold Rp; rw [List.replicate_succ]; rfl
theorem Rp_len {α : Type} {v : List α} (h : v ≠ []) : ∀ m, m ≤ (Rp m v).length := by
  intro m; induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => rw [Rp_succ, List.length_append]; have := List.length_pos_iff.2 h; omega
theorem Tile.CT.rep {G : Tile g} {V p l} (h : G.CT V p l p) : ∀ m, G.CT V p (Rp m l) p := by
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

/-- `ㅊ` 이 (모자라 튕기는 것 말고는) 없거나 `다` 가 없으면 끝나지 않는다. -/
theorem Tile.idle_false (G : Tile g) (V) {p v n Q I T} (hp : p.c < 5) (h0 : v ≠ []) (hc : G.CT V p (fl v Q.length) p) (hs : Steady v Q.length) (hQ : Nz Q) (hI : NzC I)
    (hi : (∀ x ∈ fl v Q.length, x.1 = 0 → x.2 = false) ∨ (∀ x ∈ fl v Q.length, x.1 = 2 → x.2 = false)) (hr : G.Run V n p Q I T) : False := by
  refine G.loop V hp (fun m => ?_) hr
  obtain ⟨h1, _⟩ := hs.rep m
  have h2 : ∃ s, runL (fl (Rp m v) Q.length) Q I = some s := by
    rcases hi with hi | hi
    · exact runL_noB (by rw [h1]; exact fun x hx => hi x (mem_Rp hx))
    · exact runL_noA hQ hI (by rw [h1]; exact fun x hx => hi x (mem_Rp hx))
  obtain ⟨s, h2⟩ := h2
  exact ⟨_, s, by rw [fl_len]; exact Rp_len h0 m, by rw [h1]; exact hc.rep m, h2⟩

/-! ### 2. 두 배만 하는 되풀이 -/

/-- 맨 앞 값의 사본 수 h 와, 그 값의 두 배를 이미 보냈는지 o. 두 배를 보내지 않은 값을 버리거나 이웃한 두 값을 더하면 `none`. -/
def hs (c : Nat) (h : Nat) (o : Bool) : Option (Nat × Bool) :=
  match c with
  | 0 => if Nat.ble 2 h then some (h - 1, o) else if h == 1 && o then some (1, false) else none
  | 2 => if Nat.ble 3 h then some (h - 2, true) else if h == 2 then some (1, false) else none
  | 3 => some (h + 1, o)
  | _ => some (h, o)
def hsL : List Nat → Nat → Bool → Option (Nat × Bool)
  | [], h, o => some (h, o)
  | c :: l, h, o => match hs c h o with | none => none | some (h', o') => hsL l h' o'

/-- 한 걸음 뒤: 두 큐가 같아졌거나 다시 나란하다 -/
theorem twin_op {M c h h' : Nat} {o o' v L R I} (hM : M ≤ 60) (hi : Okc I) (h1 : 1 ≤ h) (hT : Twin M h o v L R) (hh : hs c h o = some (h', o')) :
    1 ≤ h' ∧ ∃ Q I', one c ((twq h v L R).map Prod.fst) I = (Q.map Prod.fst, I', true) ∧ one c ((twq h v L R).map Prod.snd) I = (Q.map Prod.snd, I', true) ∧ Okc I' ∧
      (Q.map Prod.fst = Q.map Prod.snd ∨ ∃ M' v' L' R', M' ≤ M ∧ Q = twq h' v' L' R' ∧ Twin M' h' o' v' L' R') := by
  have ne := hT.hd.ne
  match c, hh with
  | 0, hh =>
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have x1 : one 0 ((twq (k+1) v L R).map Prod.fst) I = ((twq k v L R).map Prod.fst, I, true) := by simp [twq, one, List.replicate_succ, ne.1]
    have x2 : one 0 ((twq (k+1) v L R).map Prod.snd) I = ((twq k v L R).map Prod.snd, I, true) := by simp [twq, one, List.replicate_succ, ne.2]
    have hh : (if Nat.ble 2 (k+1) then some (k+1-1, o) else if k+1 == 1 && o then some (1, false) else none) = some (h', o') := hh
    split at hh
    · rename_i h2; have h2 := Nat.le_of_ble_eq_true h2
      cases hh
      exact ⟨by omega, _, I, x1, x2, hi, .inr ⟨M, v, L, R, Nat.le_refl _, rfl, hT.hd, hT.l, hT.r, hT.o⟩⟩
    · split at hh
      · rename_i h2; cases hh
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        have : k = 0 := by omega
        subst this
        exact ⟨Nat.le_refl _, _, I, x1, x2, hi, by simpa [twq] using Twin.next hT.l hT.r (hT.o h2.2)⟩
      · cases hh
  | 1, hh =>
    cases hh
    have rd : ∀ c : Int, wrap64 c = c → c % 32 ≠ 0 → Twin M h o v L (R ++ [(c, c)]) := fun c c1 c2 =>
      ⟨hT.hd, hT.l, fun p hp => by
        rcases List.mem_append.1 hp with h | h
        · exact hT.r p h
        · rw [List.mem_singleton.1 h]; exact Mt.same hM c1 c2, by simp⟩
    cases I with
    | nil => exact ⟨h1, twq h v L (R ++ [(-1, -1)]), [], by simp [twq, one], by simp [twq, one], hi, .inr ⟨M, v, L, _, Nat.le_refl _, rfl, rd _ (by decide) (by decide)⟩⟩
    | cons ch I =>
      have hch := hi ch (by simp)
      exact ⟨h1, twq h v L (R ++ [((ch.toNat : Int), (ch.toNat : Int))]), I, by simp [twq, one], by simp [twq, one], fun c hc => hi c (List.mem_cons_of_mem _ hc),
        .inr ⟨M, v, L, _, Nat.le_refl _, rfl, rd _ (by unfold wrap64; omega) (by omega)⟩⟩
  | 2, hh =>
    have hh : (if Nat.ble 3 h then some (h-2, true) else if h == 2 then some (1, false) else none) = some (h', o') := hh
    have h2 : 2 ≤ h := by
      split at hh
      · rename_i h2; have := Nat.le_of_ble_eq_true h2; omega
      · split at hh
        · rename_i h2; simp only [beq_iff_eq] at h2; omega
        · cases hh
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    let u : Int × Int := (wrap64 (v.1 + v.1), wrap64 (v.2 + v.2))
    have x1 : one 2 ((twq (k+2) v L R).map Prod.fst) I = ((twq k v L (R ++ [u])).map Prod.fst, I, true) := by simp [twq, one, List.replicate_succ, u]
    have x2 : one 2 ((twq (k+2) v L R).map Prod.snd) I = ((twq k v L (R ++ [u])).map Prod.snd, I, true) := by simp [twq, one, List.replicate_succ, u]
    have hR : ∀ p ∈ R ++ [u], Mt M p.1 p.2 := fun p hp => by
      rcases List.mem_append.1 hp with h | h
      · exact hT.r p h
      · rw [List.mem_singleton.1 h]; exact hT.hd.dbl
    split at hh
    · rename_i h2; have h2 := Nat.le_of_ble_eq_true h2
      cases hh
      exact ⟨by omega, _, I, x1, x2, hi, .inr ⟨M, v, L, _, Nat.le_refl _, rfl, hT.hd, hT.l, hR, by simp⟩⟩
    · split at hh
      · rename_i h2; cases hh
        simp only [beq_iff_eq] at h2
        have : k = 0 := by omega
        subst this
        exact ⟨Nat.le_refl _, _, I, x1, x2, hi, by simpa [twq] using Twin.next hT.l hR (by simp)⟩
      · cases hh
  | 3, hh =>
    cases hh
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    exact ⟨by omega, twq (k+2) v L R, I, by simp [twq, one, List.replicate_succ], by simp [twq, one, List.replicate_succ], hi, .inr ⟨M, v, L, R, Nat.le_refl _, rfl, hT.hd, hT.l, hT.r, hT.o⟩⟩
  | k+4, hh => cases hh; exact ⟨h1, twq h v L R, I, rfl, rfl, hi, .inr ⟨M, v, L, R, Nat.le_refl _, rfl, hT.hd, hT.l, hT.r, hT.o⟩⟩

/-- 명령열 l 을 앞으로만 지나는 동안: 어디선가 두 큐가 같아져 출력이 같거나, l 끝에서 다시 나란하다 -/
theorem Tile.twin_run (G : Tile g) (V) : ∀ {l p q M h h' o o' v L R I n n' T T'}, G.CT V p (l.map fun c => (c, true)) q → p.c < 5 → M ≤ 60 → Okc I → 1 ≤ h → Twin M h o v L R → hsL l h o = some (h', o') →
    G.Run V n p ((twq h v L R).map Prod.fst) I T → G.Run V n' p ((twq h v L R).map Prod.snd) I T' →
    T = T' ∨ ∃ m m' M' v' L' R' I', m + l.length ≤ n ∧ M' ≤ 60 ∧ Okc I' ∧ 1 ≤ h' ∧ Twin M' h' o' v' L' R' ∧ G.Run V m q ((twq h' v' L' R').map Prod.fst) I' T ∧ G.Run V m' q ((twq h' v' L' R').map Prod.snd) I' T' := by
  intro l; induction l with
  | nil =>
    intro p q M h h' o o' v L R I n n' T T' hc _ hM hi h1 hT hh e e'
    cases hc; cases hh
    exact .inr ⟨n, n', M, v, L, R, I, Nat.le_refl _, hM, hi, h1, hT, e, e'⟩
  | cons c l ih =>
    intro p q M h h' o o' v L R I n n' T T' hc hp hM hi h1 hT hh e e'
    generalize hl : (c :: l).map (fun c => (c, true)) = l0 at hc
    cases hc with
    | nil => cases hl
    | @cons _ p1 _ f l1 a b =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hl
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
      unfold hsL at hh
      cases hx : hs p.c h o with
      | none => rw [hx] at hh; cases hh
      | some s =>
        obtain ⟨h2, o2⟩ := s
        rw [hx] at hh
        obtain ⟨hh2, Q, I', x1, x2, hi', hQ⟩ := twin_op hM hi h1 hT hx
        obtain ⟨n1, a1, a2⟩ := G.run_one V hp e
        obtain ⟨n2, _, b2⟩ := G.run_one V hp e'
        rw [x1] at a2; rw [x2] at b2
        obtain ⟨n3, a3, a4⟩ := a.2.2 _ _ _ _ a2
        obtain ⟨n4, _, b4⟩ := a.2.2 _ _ _ _ b2
        rcases hQ with hQ | ⟨M', v', L', R', c1, rfl, c2⟩
        · left; simp only at a4 b4; rw [hQ] at a4; exact veval_det _ _ _ _ _ _ _ _ a4 b4
        · rcases ih b a.2.1 (by omega) hi' hh2 c2 hh a4 b4 with r | ⟨m, m', M2, v2, L2, R2, I2, r1, r2⟩
          · exact .inl r
          · exact .inr ⟨m, m', M2, v2, L2, R2, I2, by simp only [List.length_cons]; omega, r2⟩

/-- **두 배만 하는 되풀이에서 나란히 가는 두 입력은 같은 것을 출력한다.** -/
theorem Tile.twice (G : Tile g) (V) {l p h o} (h0 : l ≠ []) (hc : G.CT V p (l.map fun c => (c, true)) p) (hp : p.c < 5) (hh : hsL l h o = some (h, o)) :
    ∀ n {n' M v L R I T T'}, M ≤ 60 → Okc I → 1 ≤ h → Twin M h o v L R → G.Run V n p ((twq h v L R).map Prod.fst) I T → G.Run V n' p ((twq h v L R).map Prod.snd) I T' → T = T' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro n' M v L R I T T' hM hi h1 hT e e'
    rcases G.twin_run V hc hp hM hi h1 hT hh e e' with r | ⟨m, m', M', v', L', R', I', r1, r2, r3, r4, r5, r6, r7⟩
    · exact r
    · exact ih m (by have := List.length_pos_iff.2 h0; omega) r2 r3 r4 r5 r6 r7

end Aheui
#print axioms Aheui.Tile.idle_false
#print axioms Aheui.Tile.twice
