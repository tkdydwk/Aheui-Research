import JudgeFn
import Retrace
import ThreeWay
/-! # 탐색이 옳다
  번호로 부른 자리와 명령을 실제 자리로 읽는다(`Sat`). `judge` 가 참이면 값을 차례로 다루는 동안 느는 양의 합은 늘 G 이하이다(`judge_ok`).
  배치에 대해 쓰는 것은 되짚기(`retrace`) 하나와, `ㅃ` 의 출구가 무엇인지(`EnvS`)뿐이다. -/
namespace Aheui.Wall.Judge
variable {g : List (List Char)} {E : Env} {xp ρ τ : Nat → Ctl} {c0 : Bool} {K : List Ctl} {S : St} {A : Ctl → Prop}

theorem beq_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h
theorem bne_ne {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := Nat.ne_of_beq_eq_false h
theorem an_i {a b : Bool} (h : an(a, b) = true) : a = true ∧ b = true := by cases a; exact absurd (show false = true from h) (by decide); exact ⟨rfl, h⟩
theorem or_i {a b : Bool} (h : or(a, b) = true) : a = true ∨ b = true := by cases a; exact .inr h; exact .inl rfl
theorem mp_eq {α β} {f : α → β} : ∀ {l : List α}, mp f l = l.map f
  | [] => rfl
  | a :: l => congrArg (f a :: ·) (mp_eq (l := l))
theorem mp_mem {α β} {f : α → β} {l : List α} {y} (h : y ∈ mp f l) : ∃ x, x ∈ l ∧ f x = y := List.mem_map.1 (mp_eq (l := l) ▸ h)
theorem al_i {α} {k : α → Bool} : ∀ {l : List α}, al k l = true → ∀ x ∈ l, k x = true
  | a :: l, h, x, hx => by
    obtain ⟨h1, h2⟩ := an_i (b := al k l) h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact al_i h2 x hx
theorem ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem look_mem {α} {k} : ∀ {l : List (Nat × α)} {e}, look k l = some e → (k, e) ∈ l
  | (a, x) :: l, e, h => by
    change ib(Nat.beq a k, some x, look k l) = some e at h
    cases hb : Nat.beq a k <;> rw [hb] at h
    · exact List.mem_cons_of_mem _ (look_mem h)
    · cases h; rw [beq_eq hb]; exact List.mem_cons_self ..

/-- 실제 값의 종류 -/
def act (c0 k : Bool) : Bool := bif k then !c0 else c0

/-- 자리 x 의 다음 사건이 e 이다. -/
def EvS (g : List (List Char)) (ne : Nat) (ρ τ : Nat → Ctl) (c0 : Bool) (x : Ctl) : Ev → Prop
  | .d f => f < ne ∧ Dr g x (ρ f)
  | .o t q => Or' g x (τ t) ∧ ρ q = next g (τ t) true
  | .p t a b => Pr g x (τ t) ∧ ρ a = ex g c0 (τ t) ∧ ρ b = ex g (!c0) (τ t)

/-- `ㅃ` 의 출구 xp. 출구는 서로 다르고 빠짐이 없으며, 되짚을 수 있는 것과 반대쪽이 E 에 적힌 대로이다. -/
structure EnvS (g : List (List Char)) (A : Ctl → Prop) (E : Env) (xp : Nat → Ctl) : Prop where
  inj : ∀ f f', f < E.ne → f' < E.ne → xp f = xp f' → f = f'
  ex : ∀ k c j m z, Wall.S g c (next g k true) j m z → fetch g k = .dup → A (next g k true) → ∃ f, f < E.ne ∧ next g k true = xp f
  gd : ∀ f u, look f E.gd = some u → u < E.ne ∧ ∃ B, Gt g B (xp u) ∧ ∀ A', fetch g A' = .dup → next g A' true = xp f → A' = B
  op : ∀ f, f < E.ne → ∃ r c d s, Hg g r c ∧ xp f = leave g r c d s ∧ (s = 1 → ∃ f', look f E.op = some f' ∧ f' < E.ne ∧ fetch g ⟨r, c, d.rev, 1⟩ = .dup ∧ next g ⟨r, c, d.rev, 1⟩ true = xp f')

/-- 아는 것이 실제로 맞는다. K 는 지금 자리와 되풀이의 자리들이다. -/
structure Sat (g : List (List Char)) (E : Env) (xp : Nat → Ctl) (c0 : Bool) (K : List Ctl) (ρ τ : Nat → Ctl) (S : St) : Prop where
  xp : ∀ f, f < E.ne → ρ f = xp f
  ev : ∀ p e, (p, e) ∈ S.ev → EvS g E.ne ρ τ c0 (ρ p) e
  gt : ∀ t u, (t, u) ∈ S.gt → Gt g (τ t) (ρ u)
  cx : S.cx.map ρ = K

/-! ### 이름 바꾸기 -/

theorem rho_rp {p q x} (h : ρ p = ρ q) : ρ (rp p q x) = ρ x := by
  unfold rp; cases hb : Nat.beq x p
  · rfl
  · rw [beq_eq hb]; exact h.symm
theorem EvS.sp {ne x e p q} (h : EvS g ne ρ τ c0 x e) (hq : ρ p = ρ q) : EvS g ne ρ τ c0 x (e.sp p q) := by
  cases e with
  | d f => exact h
  | o t a => exact ⟨h.1, by rw [rho_rp hq]; exact h.2⟩
  | p t a b => exact ⟨h.1, by rw [rho_rp hq]; exact h.2.1, by rw [rho_rp hq]; exact h.2.2⟩
theorem EvS.sc {ne x e t u} (h : EvS g ne ρ τ c0 x e) (hq : τ t = τ u) : EvS g ne ρ τ c0 x (e.sc t u) := by
  have e1 : ∀ x, τ (rp t u x) = τ x := fun x => rho_rp hq
  cases e with
  | d f => exact h
  | o t a => show Or' g x (τ (rp _ _ _)) ∧ ρ a = next g (τ (rp _ _ _)) true; rw [e1]; exact h
  | p t a b => show Pr g x (τ (rp _ _ _)) ∧ ρ a = ex g c0 (τ (rp _ _ _)) ∧ ρ b = ex g (!c0) (τ (rp _ _ _)); rw [e1]; exact h
theorem Sat.sp (h : Sat g E xp c0 K ρ τ S) {p q} (hq : ρ p = ρ q) : Sat g E xp c0 K ρ τ (S.sp p q) where
  xp := h.xp
  ev a e he := by
    obtain ⟨⟨a', e'⟩, h1, h2⟩ := mp_mem he
    cases h2; rw [rho_rp hq]; exact (h.ev _ _ h1).sp hq
  gt t u he := by
    obtain ⟨⟨a', e'⟩, h1, h2⟩ := mp_mem he
    cases h2; rw [rho_rp hq]; exact h.gt _ _ h1
  cx := by
    rw [← h.cx]; show (mp (rp p q) S.cx).map ρ = _
    rw [mp_eq, List.map_map]; exact List.map_congr_left fun x _ => rho_rp hq
theorem Sat.sc (h : Sat g E xp c0 K ρ τ S) {t u} (hq : τ t = τ u) : Sat g E xp c0 K ρ τ (S.sc t u) where
  xp := h.xp
  ev a e he := by
    obtain ⟨⟨a', e'⟩, h1, h2⟩ := mp_mem he
    cases h2; exact (h.ev _ _ h1).sc hq
  gt x y he := by
    obtain ⟨⟨a', e'⟩, h1, h2⟩ := mp_mem he
    cases h2; rw [rho_rp (ρ := τ) hq]; exact h.gt _ _ h1
  cx := h.cx

theorem dup2_spec {k} : ∀ {l : List (Nat × Ev)} {e e' r}, dup2 k l = some (e, e', r) → (k, e) ∈ l ∧ (k, e') ∈ l ∧ ∀ x ∈ r, x ∈ l
  | (a, x) :: l, e, e', r, h => by
    unfold dup2 at h
    cases hb : Nat.beq a k <;> rw [hb] at h <;> simp only at h
    · cases hd : dup2 k l with
      | none => rw [hd] at h; cases h
      | some w =>
        obtain ⟨u, v, w⟩ := w
        rw [hd] at h; cases h
        obtain ⟨h1, h2, h3⟩ := dup2_spec hd
        refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (h3 x hx)
    · cases hl : look k l with
      | none => rw [hl] at h; cases h
      | some y =>
        rw [hl] at h; cases h
        exact ⟨by rw [beq_eq hb]; exact List.mem_cons_self .., List.mem_cons_of_mem _ (look_mem hl), fun x hx => List.mem_cons_of_mem _ hx⟩

/-- 같은 자리의 두 사건은 같다. -/
def EqE (ρ τ : Nat → Ctl) : Ev → Ev → Prop
  | .d f, .d f' => f = f'
  | .o t q, .o t' q' => τ t = τ t' ∧ ρ q = ρ q'
  | .p t a b, .p t' a' b' => τ t = τ t' ∧ ρ a = ρ a' ∧ ρ b = ρ b'
  | _, _ => False
theorem pl_ne {k} (h : Pl g k) : fetch g k ≠ .dup ∧ fetch g k ≠ .sub := by rcases h with h | h | h <;> rw [h] <;> decide
theorem same_ev (hE : EnvS g A E xp) (hx : ∀ f, f < E.ne → ρ f = xp f) {x e e'} (h : EvS g E.ne ρ τ c0 x e) (h' : EvS g E.ne ρ τ c0 x e') : EqE ρ τ e e' := by
  cases e with
  | d f =>
    obtain ⟨h1, t, a, b, c⟩ := h
    cases e' with
    | d f' =>
      obtain ⟨h1', t', a', b', c'⟩ := h'
      have := a.det a' (idle_dup b) (idle_dup b'); subst this
      exact hE.inj _ _ h1 h1' (by rw [← hx _ h1, ← hx _ h1', ← c, ← c'])
    | o t' q => have := a.det h'.1.1 (idle_dup b) (idle_sub h'.1.2); subst this; exact absurd (b.symm.trans h'.1.2) (by decide)
    | p t' q r => have := a.det h'.1.1 (idle_dup b) (idle_pl h'.1.2); subst this; exact (pl_ne h'.1.2).1 b
  | o t q =>
    obtain ⟨⟨a, b⟩, c⟩ := h
    cases e' with
    | d f' => obtain ⟨_, t', a', b', _⟩ := h'; have := a.det a' (idle_sub b) (idle_dup b'); subst this; exact absurd (b.symm.trans b') (by decide)
    | o t' q' => have := a.det h'.1.1 (idle_sub b) (idle_sub h'.1.2); exact ⟨this, by rw [c, h'.2, this]⟩
    | p t' q' r => have := a.det h'.1.1 (idle_sub b) (idle_pl h'.1.2); rw [this] at b; exact (pl_ne h'.1.2).2 b
  | p t q r =>
    obtain ⟨⟨a, b⟩, c, d⟩ := h
    cases e' with
    | d f' => obtain ⟨_, t', a', b', _⟩ := h'; have := a.det a' (idle_pl b) (idle_dup b'); subst this; exact (pl_ne b).1 b'
    | o t' q' => have := a.det h'.1.1 (idle_pl b) (idle_sub h'.1.2); rw [this] at b; exact (pl_ne b).2 h'.1.2
    | p t' q' r' => have := a.det h'.1.1 (idle_pl b) (idle_pl h'.1.2); exact ⟨this, by rw [c, h'.2.1, this], by rw [d, h'.2.2, this]⟩

theorem unify_ok (hE : EnvS g A E xp) : ∀ n l S, Sat g E xp c0 K ρ τ S → (∀ x ∈ l, ρ x.1 = ρ x.2) → ∃ S', unify E.ne n l S = some S' ∧ Sat g E xp c0 K ρ τ S' := by
  intro n; induction n with
  | zero => intro l S h _; exact ⟨S, by unfold unify; rfl, h⟩
  | succ n ih =>
    intro l S h hl
    cases l with
    | nil => exact ⟨S, by unfold unify; rfl, h⟩
    | cons x r =>
      obtain ⟨p, q⟩ := x
      have hpq := hl _ (List.mem_cons_self ..)
      have hr : ∀ x ∈ r, ρ x.1 = ρ x.2 := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      unfold unify
      simp only
      cases hb : Nat.beq p q <;> simp only
      · obtain ⟨lo, hlo⟩ : ∃ lo, lo = ib(Nat.ble p q, p, q) := ⟨_, rfl⟩
        obtain ⟨hi, hhi⟩ : ∃ hi, hi = ib(Nat.ble p q, q, p) := ⟨_, rfl⟩
        rw [← hlo, ← hhi]
        have hm : ρ hi = ρ lo ∧ lo ≤ hi ∧ (p = lo ∧ q = hi ∨ p = hi ∧ q = lo) := by
          cases hc : Nat.ble p q <;> rw [hc] at hlo hhi <;> simp only at hlo hhi <;> subst hlo <;> subst hhi
          · have : ¬ hi ≤ lo := fun h => by rw [Nat.ble_eq_true_of_le h] at hc; cases hc
            exact ⟨hpq, by omega, .inr ⟨rfl, rfl⟩⟩
          · exact ⟨hpq.symm, ble hc, .inl ⟨rfl, rfl⟩⟩
        obtain ⟨hm, hle, hm'⟩ := hm
        cases hb2 : Nat.ble (Nat.succ hi) E.ne <;> simp only
        · have h1 := h.sp hm
          have h2 : ∀ x ∈ mp (fun x => (rp hi lo x.1, rp hi lo x.2)) r, ρ x.1 = ρ x.2 := fun x hx => by
            obtain ⟨y, h1, rfl⟩ := mp_mem hx
            simp only; rw [rho_rp hm, rho_rp hm]; exact hr y h1
          cases hd : dup2 lo (S.sp hi lo).ev with
          | none => exact ih _ _ h1 h2
          | some w =>
            obtain ⟨e, e', l⟩ := w
            obtain ⟨d1, d2, d3⟩ := dup2_spec hd
            have hs : Sat g E xp c0 K ρ τ ⟨l, (S.sp hi lo).gt, (S.sp hi lo).dn, (S.sp hi lo).cx, (S.sp hi lo).nx⟩ := ⟨h1.xp, fun p e he => h1.ev p e (d3 _ he), h1.gt, h1.cx⟩
            have q := same_ev hE h.xp (h1.ev _ _ d1) (h1.ev _ _ d2)
            cases e <;> cases e' <;> simp only [EqE] at q <;> simp only
            · subst q; rename_i f
              rw [show Nat.beq f f = true from Nat.beq_refl f]; exact ih _ _ hs h2
            · exact ih _ _ (hs.sc q.1) (fun x hx => by
                rcases List.mem_cons.1 hx with rfl | hx
                · exact q.2
                · exact h2 x hx)
            · exact ih _ _ (hs.sc q.1) (fun x hx => by
                rcases List.mem_cons.1 hx with rfl | hx
                · exact q.2.1
                · rcases List.mem_cons.1 hx with rfl | hx
                  · exact q.2.2
                  · exact h2 x hx)
        · exfalso
          have hlt := ble hb2
          have := hE.inj hi lo hlt (by omega) (by rw [← h.xp _ hlt, ← h.xp lo (by omega)]; exact hm)
          exact bne_ne hb (by omega)
      · exact ih _ _ h hr
theorem uni_ok (hE : EnvS g A E xp) {l} (h : Sat g E xp c0 K ρ τ S) (hl : ∀ x ∈ l, ρ x.1 = ρ x.2) : ∃ S' ∈ uni E l S, Sat g E xp c0 K ρ τ S' := by
  obtain ⟨S', h1, h2⟩ := unify_ok hE 40 l S h hl
  exact ⟨S', by unfold uni; rw [h1]; exact List.mem_singleton.2 rfl, h2⟩

/-! ### 새 번호 -/

def upd (ρ : Nat → Ctl) (n : Nat) (v : Ctl) : Nat → Ctl := fun i => if i = n then v else ρ i
theorem upd_at {n v} : upd ρ n v n = v := if_pos rfl
theorem upd_ne {n v i} (h : i ≠ n) : upd ρ n v i = ρ i := if_neg h
/-- 번호가 모두 n 보다 작다. -/
def Ev.lt (n : Nat) : Ev → Prop
  | .d _ => True
  | .o t q => t < n ∧ q < n
  | .p t a b => t < n ∧ a < n ∧ b < n
theorem free_ev {n p e} (hf : S.free n = true) (h : (p, e) ∈ S.ev) : p < n ∧ e.lt n := by
  obtain ⟨h1, h2⟩ := an_i (al_i (an_i hf).1 _ h)
  refine ⟨ble h1, ?_⟩
  cases e with
  | d f => trivial
  | o t q => obtain ⟨a, b⟩ := an_i h2; exact ⟨ble a, ble b⟩
  | p t q r => obtain ⟨a, b⟩ := an_i h2; obtain ⟨b, c⟩ := an_i b; exact ⟨ble a, ble b, ble c⟩
theorem free_gt {n t u} (hf : S.free n = true) (h : (t, u) ∈ S.gt) : t < n ∧ u < n := by
  obtain ⟨h1, h2⟩ := an_i (al_i (an_i (an_i hf).2).1 _ h); exact ⟨ble h1, ble h2⟩
theorem free_cx {n t} (hf : S.free n = true) (h : t ∈ S.cx) : t < n := ble (al_i (an_i (an_i hf).2).2 _ h)
theorem Sat.up (h : Sat g E xp c0 K ρ τ S) {n m} (hf : S.free m = true) (hm : m ≤ n) (hn : E.ne ≤ n) (v w) : Sat g E xp c0 K (upd ρ n v) (upd τ n w) S := by
  refine ⟨fun f hf => by rw [upd_ne (by omega)]; exact h.xp f hf, fun p e he => ?_, fun t u he => ?_, ?_⟩
  · obtain ⟨a, b⟩ := free_ev hf he
    rw [upd_ne (by omega)]
    have := h.ev p e he
    cases e with
    | d f => exact ⟨this.1, by rw [upd_ne (by have := this.1; omega)]; exact this.2⟩
    | o t q =>
      simp only [Ev.lt] at b
      simp only [EvS]; rw [upd_ne (by omega), upd_ne (by omega)]; exact this
    | p t q r =>
      simp only [Ev.lt] at b
      simp only [EvS]; rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]; exact this
  · obtain ⟨a, b⟩ := free_gt hf he
    rw [upd_ne (by omega), upd_ne (by omega)]; exact h.gt t u he
  · rw [← h.cx]
    exact List.map_congr_left fun x hx => upd_ne (by have := free_cx hf hx; omega)
theorem Sat.put (h : Sat g E xp c0 K ρ τ S) {p e n} (he : EvS g E.ne ρ τ c0 (ρ p) e) : Sat g E xp c0 K ρ τ (S.put p e n) :=
  ⟨h.xp, fun a x hx => by
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx; exact he
    · exact h.ev a x hx, h.gt, h.cx⟩
theorem Sat.gts (h : Sat g E xp c0 K ρ τ S) {t u z v} (h1 : Gt g (τ t) (ρ u)) (h2 : Gt g (τ z) (ρ v)) : Sat g E xp c0 K ρ τ (S.gts t u z v) :=
  ⟨h.xp, h.ev, fun a b hx => by
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx; exact h1
    · rcases List.mem_cons.1 hx with hx | hx
      · cases hx; exact h2
      · exact h.gt a b hx, h.cx⟩

/-! ### 나온 명령 -/

theorem hg_op {k} (h : fetch g k ≠ .nop) : Hg g k.r k.c := by
  obtain ⟨ch, a, b⟩ := Echo.hg_of (g := g) (k := k) rfl h; exact ⟨ch, a, b⟩
theorem fetch_cell (k : Ctl) (d s) : fetch g ⟨k.r, k.c, d, s⟩ = fetch g k := rfl

/-- `타` 의 글자에 거꾸로 들어간 것 z -/
theorem turn_o {t : Ctl} (h : fetch g t = .sub) : ∃ d s, next g t true = leave g t.r t.c d s ∧ (s = 1 → next g ⟨t.r, t.c, d.rev, 1⟩ true = next g t true ∨
    (Gt g t (next g ⟨t.r, t.c, d.rev, 1⟩ true) ∧ Gt g ⟨t.r, t.c, d.rev, 1⟩ (next g t true))) := by
  obtain ⟨ch, a, b⟩ := hg_op (g := g) (k := t) (by rw [h]; decide)
  have e := next_leave a true
  simp only [if_true] at e
  refine ⟨_, _, e, fun hs => ?_⟩
  have ez := next_leave (g := g) (k := ⟨t.r, t.c, (turn ch t.d t.s).1.rev, 1⟩) a true
  simp only [if_true] at ez
  rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨w, hS⟩
  · left; rw [e, ez, hF, hF]
  · rw [hS] at hs; simp only at hs
    cases hw : w t.d.vert
    · right
      have h1 : (turn ch t.d t.s) = (t.d, t.s) := by rw [hS, hw]; rfl
      have h2 : turn ch t.d.rev 1 = (t.d.rev, 1) := by rw [hS, Echo.rev_vert, hw]; rfl
      rw [h1] at e ez ⊢; simp only at e ez ⊢; rw [h2] at ez
      refine ⟨⟨hs, ⟨ch, a, b⟩, by rw [ez]⟩, rfl, ⟨ch, a, b⟩, ?_⟩
      rw [e, hs]; simp only [Echo.rev_rev]
    · left
      have h1 : (turn ch t.d t.s).1 = t.d.rev := by rw [hS, hw]; rfl
      rw [h1, Echo.rev_rev, ← hs]
/-- 하나를 꺼내는 글자에 거꾸로 들어간 것 z -/
theorem turn_p {t : Ctl} (h : Pl g t) (c : Bool) : ∃ d s, ex g c t = leave g t.r t.c d s ∧ (s = 1 → (∀ k, ex g k ⟨t.r, t.c, d.rev, 1⟩ = ex g k t) ∨ (∀ k, ex g k ⟨t.r, t.c, d.rev, 1⟩ = ex g (!k) t) ∨
    ((∀ k k', ex g k t = ex g k' t) ∧ (∀ k k', ex g k ⟨t.r, t.c, d.rev, 1⟩ = ex g k' ⟨t.r, t.c, d.rev, 1⟩) ∧ Gt g t (ex g c ⟨t.r, t.c, d.rev, 1⟩) ∧ Gt g ⟨t.r, t.c, d.rev, 1⟩ (ex g c t))) := by
  obtain ⟨ch, a, b⟩ := hg_op (g := g) (k := t) (by rcases h with h | h | h <;> rw [h] <;> decide)
  have e := fun f => next_leave a f
  have ez := fun d f => next_leave (g := g) (k := ⟨t.r, t.c, d, 1⟩) a f
  by_cases hb : fetch g t = .br
  · have e1 : ∀ k, ex g k t = next g t k := fun k => if_pos hb
    have e2 : ∀ d k, ex g k ⟨t.r, t.c, d, 1⟩ = next g ⟨t.r, t.c, d, 1⟩ k := fun d k => if_pos hb
    refine ⟨_, _, by rw [e1]; exact e c, fun hs => ?_⟩
    rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨w, hS⟩
    · left; intro k; rw [e1, e2, ez, e]; simp only [hF]
    · have hs1 : t.s = 1 := by rw [hS] at hs; exact hs
      have base : (turn ch t.d t.s).1 = if w t.d.vert then t.d.rev else t.d := by rw [hS]
      by_cases hd : (if c = true then (turn ch t.d t.s).1 else (turn ch t.d t.s).1.rev).rev = t.d
      · left; intro k; rw [hd, ← hs1]
      · right; left; intro k
        have hd' : (if c = true then (turn ch t.d t.s).1 else (turn ch t.d t.s).1.rev).rev = t.d.rev := by
          revert hd; rw [base]; cases c <;> cases w t.d.vert <;> simp [Echo.rev_rev]
        rw [hd', e1, e2, ez, e]
        have h2 : turn ch t.d.rev 1 = (if w t.d.vert then t.d else t.d.rev, 1) := by rw [hS, Echo.rev_vert, Echo.rev_rev]
        have h1 : turn ch t.d t.s = (if w t.d.vert then t.d.rev else t.d, 1) := by rw [hS, hs1]
        simp only [h1, h2]
        cases k <;> cases w t.d.vert <;> simp [Echo.rev_rev]
  · have e1 : ∀ k, ex g k t = next g t true := fun k => if_neg hb
    have e2 : ∀ d k, ex g k ⟨t.r, t.c, d, 1⟩ = next g ⟨t.r, t.c, d, 1⟩ true := fun d k => if_neg hb
    have e := e true
    simp only [if_true] at e
    refine ⟨_, _, by rw [e1]; exact e, fun hs => ?_⟩
    have ez := ez (turn ch t.d t.s).1.rev true
    simp only [if_true] at ez
    rcases vowel ch with ⟨d, s, _, hF⟩ | ⟨w, hS⟩
    · left; intro k; rw [e1, e2, e, ez, hF, hF]
    · rw [hS] at hs; simp only at hs
      cases hw : w t.d.vert
      · right; right
        have h1 : (turn ch t.d t.s) = (t.d, t.s) := by rw [hS, hw]; rfl
        have h2 : turn ch t.d.rev 1 = (t.d.rev, 1) := by rw [hS, Echo.rev_vert, hw]; rfl
        rw [h1] at e ez ⊢; simp only at e ez ⊢; rw [h2] at ez
        refine ⟨fun k k' => by rw [e1, e1], fun k k' => by rw [e2, e2], ⟨hs, ⟨ch, a, b⟩, by rw [e2, ez]⟩, rfl, ⟨ch, a, b⟩, ?_⟩
        rw [e1, e, hs]; simp only [Echo.rev_rev]
      · left; intro k
        have h1 : (turn ch t.d t.s).1 = t.d.rev := by rw [hS, hw]; rfl
        rw [h1, Echo.rev_rev, ← hs]

/-! ### 되짚기 -/

/-- 자리의 사건이 e 이면, 그 사건의 명령 A 에 깨끗하게 이른다. -/
theorem EvS.gate (hE : EnvS g A E xp) (h : Sat g E xp c0 K ρ τ S) {p e u} (he : (p, e) ∈ S.ev) (hg : gate E S e = some u) :
    ∃ A, Clean g (ρ p) A ∧ Gt g A (ρ u) ∧ ∀ x, Clean g x A → EvS g E.ne ρ τ c0 x e := by
  have h1 := h.ev _ _ he
  cases e with
  | d f =>
    obtain ⟨hf, t, a, b, c⟩ := h1
    obtain ⟨hu, A, hA, hu'⟩ := hE.gd _ _ hg
    obtain rfl := hu' t b (by rw [c, h.xp _ hf])
    exact ⟨t, a, by rw [h.xp _ hu]; exact hA, fun x hx => ⟨hf, t, hx, b, c⟩⟩
  | o t q => exact ⟨_, h1.1.1, h.gt _ _ (look_mem hg), fun x hx => ⟨⟨hx, h1.1.2⟩, h1.2⟩⟩
  | p t q r => exact ⟨_, h1.1.1, h.gt _ _ (look_mem hg), fun x hx => ⟨⟨hx, h1.1.2⟩, h1.2⟩⟩

theorem uni_eq (hE : EnvS g A E xp) (h : Sat g E xp c0 K ρ τ S) {x e e'} (h1 : EvS g E.ne ρ τ c0 x e) (h2 : EvS g E.ne ρ τ c0 x e') : EqE ρ τ e e' := same_ev hE h.xp h1 h2

theorem altA_ok (hE : EnvS g A E xp) (h : Sat g E xp c0 K ρ τ S) {u e} (he : EvS g E.ne ρ τ c0 (ρ u) e) : ∀ o, (∀ e', o = some e' → EvS g E.ne ρ τ c0 (ρ u) e') → ∃ S' ∈ altA E S u e o, Sat g E xp c0 K ρ τ S'
  | none, _ => ⟨_, List.mem_singleton.2 rfl, h.put he⟩
  | some e', ho => by
    have q := uni_eq hE h (ho _ rfl) he
    cases e' <;> cases e <;> simp only [EqE] at q <;> simp only [altA]
    · subst q; rename_i f
      rw [show Nat.beq f f = true from Nat.beq_refl f]; exact ⟨S, List.mem_singleton.2 rfl, h⟩
    · exact uni_ok hE (h.sc q.1) (fun x hx => by simp at hx; subst hx; exact q.2)
    · exact uni_ok hE (h.sc q.1) (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact q.2.1; exact q.2.2)

/-- 자리 p 로 나온 명령 s -/
def SrcS (E : Env) (ρ τ : Nat → Ctl) (c0 : Bool) (g : List (List Char)) (p : Nat) : Src → Prop
  | .x f => p = f ∧ f < E.ne
  | .o t => fetch g (τ t) = .sub ∧ ρ p = next g (τ t) true
  | .p t a b => Pl g (τ t) ∧ ρ a = ex g c0 (τ t) ∧ ρ b = ex g (!c0) (τ t) ∧ (p = a ∨ p = b)
theorem srcL_mem {p s} : ∀ {l : List (Nat × Ev)}, srcL p l = some s → ∃ x e, (x, e) ∈ l ∧ match s with | .x _ => False | .o t => e = .o t p | .p t a b => e = .p t a b ∧ (p = a ∨ p = b)
  | (x, .d f) :: l, h => by obtain ⟨y, e, a, b⟩ := srcL_mem (l := l) h; exact ⟨y, e, List.mem_cons_of_mem _ a, b⟩
  | (x, .o t q) :: l, h => by
    change ib(Nat.beq q p, some (.o t), srcL p l) = _ at h
    cases hb : Nat.beq q p <;> rw [hb] at h
    · obtain ⟨y, e, a, b⟩ := srcL_mem h; exact ⟨y, e, List.mem_cons_of_mem _ a, b⟩
    · cases h; exact ⟨x, _, List.mem_cons_self .., by rw [beq_eq hb]⟩
  | (x, .p t a b) :: l, h => by
    change ib(Nat.beq a p, some (.p t a b), ib(Nat.beq b p, some (.p t a b), srcL p l)) = _ at h
    cases hb : Nat.beq a p <;> rw [hb] at h
    · cases hb' : Nat.beq b p <;> rw [hb'] at h
      · obtain ⟨y, e, a, b⟩ := srcL_mem h; exact ⟨y, e, List.mem_cons_of_mem _ a, b⟩
      · cases h; exact ⟨x, _, List.mem_cons_self .., rfl, .inr (beq_eq hb').symm⟩
    · cases h; exact ⟨x, _, List.mem_cons_self .., rfl, .inl (beq_eq hb).symm⟩
theorem src_mem {p s} (h : src E S p = some s) : (s = .x p ∧ p < E.ne) ∨ srcL p S.ev = some s := by
  unfold src at h
  cases hb : Nat.ble (Nat.succ p) E.ne <;> rw [hb] at h
  · exact .inr h
  · cases h; exact .inl ⟨rfl, ble hb⟩
theorem src_ok {p s} (h : Sat g E xp c0 K ρ τ S) (hs : src E S p = some s) : SrcS E ρ τ c0 g p s := by
  rcases src_mem hs with ⟨rfl, h1⟩ | h1
  · exact ⟨rfl, h1⟩
  · obtain ⟨x, e, a, b⟩ := srcL_mem h1
    have q := h.ev _ _ a
    cases s with
    | x => exact b.elim
    | o t => subst b; exact ⟨q.1.2, q.2⟩
    | p t a b => obtain ⟨rfl, b⟩ := b; exact ⟨q.1.2, q.2.1, q.2.2, b⟩

/-- 그 명령에 거꾸로 이르는 자리 Z -/
def Back (g : List (List Char)) (s : Src) (E : Env) (xp ρ τ : Nat → Ctl) (c0 : Bool) (p : Nat) (Z : Ctl) : Prop :=
  match s with
  | .x f => ∃ f', look f E.op = some f' ∧ f' < E.ne ∧ fetch g Z = .dup ∧ next g Z true = xp f'
  | .o t => fetch g Z = .sub ∧ (ρ p = next g Z true ∨ (τ t ≠ Z ∧ Gt g (τ t) (next g Z true) ∧ Gt g Z (ρ p)))
  | .p t a b => Pl g Z ∧ ((ρ a = ex g c0 Z ∧ ρ b = ex g (!c0) Z) ∨ (τ t ≠ Z ∧ ρ a = ex g (!c0) Z ∧ ρ b = ex g c0 Z) ∨
      (τ t ≠ Z ∧ ρ a = ρ b ∧ ex g c0 Z = ex g (!c0) Z ∧ Gt g (τ t) (ex g c0 Z) ∧ Gt g Z (ρ a)))
theorem back (hE : EnvS g A E xp) (h : Sat g E xp c0 K ρ τ S) {p s} (hs : SrcS E ρ τ c0 g p s) :
    ∃ r c d s', Hg g r c ∧ ρ p = leave g r c d s' ∧ (s' = 1 → Back g s E xp ρ τ c0 p ⟨r, c, d.rev, 1⟩) := by
  cases s with
  | x f =>
    obtain ⟨rfl, hf⟩ := hs
    obtain ⟨r, c, d, s, h1, h2, h3⟩ := hE.op _ hf
    exact ⟨r, c, d, s, h1, by rw [h.xp _ hf]; exact h2, h3⟩
  | o t =>
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨d, s, e, h3⟩ := turn_o h1
    refine ⟨_, _, d, s, hg_op (by rw [h1]; decide), h2.trans e, fun hs => ⟨(fetch_cell (g := g) (τ t) _ _).trans h1, ?_⟩⟩
    by_cases hz : τ t = ⟨(τ t).r, (τ t).c, d.rev, 1⟩
    · left; rw [← hz]; exact h2
    · rcases h3 hs with h3 | ⟨h3, h4⟩
      · left; rw [h2, h3]
      · right; exact ⟨hz, h3, by rw [h2]; exact h4⟩
  | p t a b =>
    obtain ⟨h1, h2, h3, h4⟩ := hs
    obtain ⟨c, hc⟩ : ∃ c, ρ p = ex g c (τ t) := by rcases h4 with rfl | rfl; exact ⟨_, h2⟩; exact ⟨_, h3⟩
    obtain ⟨d, s, e, h5⟩ := turn_p h1 c
    refine ⟨_, _, d, s, hg_op (by rcases h1 with h | h | h <;> rw [h] <;> decide), hc.trans e, fun hs => ⟨?_, ?_⟩⟩
    · unfold Pl; rw [fetch_cell]; exact h1
    by_cases hz : τ t = ⟨(τ t).r, (τ t).c, d.rev, 1⟩
    · left; rw [← hz]; exact ⟨h2, h3⟩
    · rcases h5 hs with h5 | h5 | ⟨h5, h6, h7, h8⟩
      · left; rw [h5, h5]; exact ⟨h2, h3⟩
      · right; left; rw [h5, h5, Bool.not_not]; exact ⟨hz, h2, h3⟩
      · right; right; exact ⟨hz, by rw [h2, h3]; exact h5 _ _, h6 _ _, by rw [h6 c0 c]; exact h7, by rw [h2, h5 c0 c]; exact h8⟩

theorem mem_go {x : St} {l l' : List St} {b : Bool} (h : x ∈ l') (hb : b = false) : x ∈ l ++ ib(b, [], l') := by
  subst hb; exact List.mem_append_right _ h
theorem beq_ne {t z : Nat} (h : τ t ≠ τ z) : Nat.beq t z = false := by
  cases hb : Nat.beq t z
  · rfl
  · exact absurd (by rw [beq_eq hb]) h

/-- 명령의 번호가 모두 n 보다 작다. -/
def Src.lt (n : Nat) : Src → Prop
  | .x _ => True
  | .o t => t < n
  | .p t a b => t < n ∧ a < n ∧ b < n
theorem altB_ok (hE : EnvS g A E xp) (h : Sat g E xp c0 K ρ τ S) {p u s Z} (hf : S.free S.nx = true) (hn : E.ne ≤ S.nx)
    (hpn : p < S.nx) (hun : u < S.nx) (hs : s.lt S.nx)
    (hB : Back g s E xp ρ τ c0 p Z) (hc : Clean g (ρ u) Z) : ∀ o, (∀ e', o = some e' → EvS g E.ne ρ τ c0 (ρ u) e') →
    ∃ S' ∈ altB E S p u s o, ∃ ρ' τ', Sat g E xp c0 K ρ' τ' S' := by
  intro o ho
  cases s with
  | x f =>
    obtain ⟨f', h1, h2, h3, h4⟩ := hB
    have he : EvS g E.ne ρ τ c0 (ρ u) (.d f') := ⟨h2, Z, hc, h3, by rw [h.xp _ h2]; exact h4⟩
    simp only [altB, h1]
    cases o with
    | none => exact ⟨_, List.mem_singleton.2 rfl, _, _, h.put he⟩
    | some e' =>
      have q := uni_eq hE h he (ho _ rfl)
      cases e' <;> simp only [EqE] at q
      subst q; simp only [show Nat.beq f' f' = true from Nat.beq_refl f']
      exact ⟨S, List.mem_singleton.2 rfl, _, _, h⟩
  | o t =>
    obtain ⟨h1, h2⟩ := hB
    have key : ∀ {ρ τ : Nat → Ctl} {S z q}, Sat g E xp c0 K ρ τ S → τ z = Z → ρ q = next g Z true → (ρ p = next g Z true ∨ (τ t ≠ Z ∧ Gt g (τ t) (next g Z true) ∧ Gt g Z (ρ p))) →
        ∃ S' ∈ goO E p t z q S, ∃ ρ' τ', Sat g E xp c0 K ρ' τ' S' := by
      intro ρ τ S z q h hz hq h2
      rcases h2 with h2 | ⟨h2, h3, h4⟩
      · obtain ⟨S', a, b⟩ := uni_ok hE h (l := [(p, q)]) (fun x hx => by simp at hx; subst hx; exact h2.trans hq.symm)
        exact ⟨S', List.mem_append_left _ a, _, _, b⟩
      · exact ⟨_, mem_go (List.mem_singleton.2 rfl) (beq_ne (τ := τ) (by rw [hz]; exact h2)), _, _, h.gts (by rw [hq]; exact h3) (by rw [hz]; exact h4)⟩
    cases o with
    | none =>
      have h' := h.up hf (Nat.le_refl _) hn (next g Z true) Z
      refine key (h'.put (p := u) (e := .o S.nx S.nx) (n := S.nx + 1) ?_) upd_at upd_at ?_
      · rw [upd_ne (by omega)]; simp only [EvS, upd_at]; exact ⟨⟨hc, h1⟩, trivial⟩
      · rw [upd_ne (by omega), upd_ne (by simp only [Src.lt] at hs; omega)]; exact h2
    | some e' =>
      have he := ho _ rfl
      cases e' with
      | d f => obtain ⟨_, t', a, b, _⟩ := he; have := a.det hc (idle_dup b) (idle_sub h1); subst this; exact absurd (b.symm.trans h1) (by decide)
      | p t' a b => have := he.1.1.det hc (idle_pl he.1.2) (idle_sub h1); rw [← this] at h1; exact absurd h1 (pl_ne he.1.2).2
      | o z q => have := he.1.1.det hc (idle_sub he.1.2) (idle_sub h1); exact key h this (by rw [← this]; exact he.2) h2
  | p t a b =>
    obtain ⟨h1, h2⟩ := hB
    have key : ∀ {ρ τ : Nat → Ctl} {S z a' b'}, Sat g E xp c0 K ρ τ S → τ z = Z → ρ a' = ex g c0 Z → ρ b' = ex g (!c0) Z → ((ρ a = ex g c0 Z ∧ ρ b = ex g (!c0) Z) ∨ (τ t ≠ Z ∧ ρ a = ex g (!c0) Z ∧ ρ b = ex g c0 Z) ∨
      (τ t ≠ Z ∧ ρ a = ρ b ∧ ex g c0 Z = ex g (!c0) Z ∧ Gt g (τ t) (ex g c0 Z) ∧ Gt g Z (ρ a))) →
        ∃ S' ∈ goP E t a b z a' b' S, ∃ ρ' τ', Sat g E xp c0 K ρ' τ' S' := by
      intro ρ τ S z a' b' h hz ha hb h2
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4, h5, h6⟩
      · obtain ⟨S', x, y⟩ := uni_ok hE h (l := [(a, a'), (b, b')]) (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact h2.trans ha.symm; exact h3.trans hb.symm)
        exact ⟨S', List.mem_append_left _ x, _, _, y⟩
      · obtain ⟨S', x, y⟩ := uni_ok hE h (l := [(a, b'), (b, a')]) (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact h3.trans hb.symm; exact h4.trans ha.symm)
        exact ⟨S', mem_go (List.mem_append_left _ x) (beq_ne (τ := τ) (by rw [hz]; exact h2)), _, _, y⟩
      · obtain ⟨S', x, y⟩ := uni_ok hE (h.gts (t := t) (u := a') (z := z) (v := a) (by rw [ha]; exact h5) (by rw [hz]; exact h6)) (l := [(a, b), (a', b')])
          (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact h3; exact ha.trans (h4.trans hb.symm))
        exact ⟨S', mem_go (List.mem_append_right _ x) (beq_ne (τ := τ) (by rw [hz]; exact h2)), _, _, y⟩
    cases o with
    | none =>
      obtain ⟨t1, a1, b1⟩ := hs
      have h' := (h.up hf (Nat.le_refl _) hn (ex g c0 Z) Z).up (n := S.nx + 1) hf (by omega) (by omega) (ex g (!c0) Z) Z
      have e : ∀ {ρ : Nat → Ctl} {v w x}, x < S.nx → upd (upd ρ S.nx v) (S.nx + 1) w x = ρ x := fun h1 => by rw [upd_ne (by omega), upd_ne (by omega)]
      have e0 : ∀ {ρ : Nat → Ctl} {v w}, upd (upd ρ S.nx v) (S.nx + 1) w S.nx = v := by intros; rw [upd_ne (by omega), upd_at]
      refine key (h'.put (p := u) (e := .p S.nx S.nx (S.nx + 1)) (n := S.nx + 2) ?_) e0 e0 upd_at ?_
      · rw [e hun]; simp only [EvS, upd_at, e0]; exact ⟨⟨hc, h1⟩, trivial, trivial⟩
      · rw [e a1, e b1, e t1]; exact h2
    | some e' =>
      have he := ho _ rfl
      cases e' with
      | d f => obtain ⟨_, t', a, b, _⟩ := he; have := a.det hc (idle_dup b) (idle_pl h1); subst this; exact absurd b (pl_ne h1).1
      | o t' a => have := he.1.1.det hc (idle_sub he.1.2) (idle_pl h1); rw [← this] at h1; exact absurd he.1.2 (pl_ne h1).2
      | p z q r => have := he.1.1.det hc (idle_pl he.1.2) (idle_pl h1); exact key h this (by rw [← this]; exact he.2.1) (by rw [← this]; exact he.2.2) h2

theorem rev_ok (hE : EnvS g A E xp) (h : Sat g E xp c0 K ρ τ S) (hF : fresh E S = true)
    {p e s u} (he : (p, e) ∈ S.ev) (hg : gate E S e = some u) (hs : src E S p = some s) : ∃ S' ∈ rev E ⟨S.ev, S.gt, p :: S.dn, S.cx, S.nx⟩ p e s u, ∃ ρ' τ', Sat g E xp c0 K ρ' τ' S' := by
  obtain ⟨hn, hf⟩ := an_i hF
  have hn := ble hn
  have h0 : Sat g E xp c0 K ρ τ ⟨S.ev, S.gt, p :: S.dn, S.cx, S.nx⟩ := ⟨h.xp, h.ev, h.gt, h.cx⟩
  obtain ⟨A, a1, a2, a3⟩ := EvS.gate hE h he hg
  obtain ⟨r, c, d, s', b1, b2, b3⟩ := back hE h (src_ok h hs)
  have hu : u < S.nx := by
    cases e with
    | d f => have := (hE.gd _ _ hg).1; omega
    | o t q => exact (free_gt hf (look_mem hg)).2
    | p t q r => exact (free_gt hf (look_mem hg)).2
  have hsl : s.lt S.nx := by
    rcases src_mem hs with ⟨rfl, _⟩ | w
    · trivial
    · obtain ⟨x, e, w1, w2⟩ := srcL_mem w
      have := (free_ev hf w1).2
      cases s with
      | x => trivial
      | o t => subst w2; exact this.1
      | p t a b => obtain ⟨rfl, _⟩ := w2; exact this
  unfold rev
  cases hb : Nat.beq u p
  · have ho : ∀ e', look u S.ev = some e' → EvS g E.ne ρ τ c0 (ρ u) e' := fun e' he' => h.ev _ _ (look_mem he')
    rw [b2] at a1
    rcases retrace b1 a1 a2 with q | ⟨q1, q2⟩
    · obtain ⟨S', x, y⟩ := altA_ok hE h0 (a3 _ q) _ ho
      exact ⟨S', List.mem_append_left _ x, _, _, y⟩
    · obtain ⟨S', x, y⟩ := altB_ok hE h0 (p := p) (u := u) (s := s) hf hn (free_ev hf he).1 hu hsl (b3 q1) q2 _ ho
      exact ⟨S', List.mem_append_right _ x, y⟩
  · exact ⟨_, List.mem_singleton.2 rfl, _, _, h0⟩

theorem bad_ok {p e s u} : ∀ {l}, bad E S l = some (p, e, s, u) → (p, e) ∈ l ∧ gate E S e = some u ∧ src E S p = some s
  | (x, y) :: l, h => by
    unfold bad at h
    have hd : bad E S l = some (p, e, s, u) → (p, e) ∈ (x, y) :: l ∧ gate E S e = some u ∧ src E S p = some s := fun h => by
      have := bad_ok (l := l) h; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    cases hb : has x S.dn <;> rw [hb] at h
    · simp only at h
      cases h1 : gate E S y with
      | none => rw [h1] at h; exact hd h
      | some u' =>
        rw [h1] at h; simp only at h
        cases h2 : src E S x with
        | none => rw [h2] at h; exact hd h
        | some s' =>
          rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨List.mem_cons_self .., h1, h2⟩
    · exact hd h

theorem settle_ok (hE : EnvS g A E xp) {k} : ∀ n S ρ τ, settle E k n S = true → Sat g E xp c0 K ρ τ S → ∃ S' ρ' τ', Sat g E xp c0 K ρ' τ' S' ∧ k S' = true
  | 0, _, _, _, h, _ => by cases h
  | n+1, S, ρ, τ, h, hS => by
    change settle1 E k (settle E k n) S (bad E S S.ev) = true at h
    cases hb : bad E S S.ev with
    | none => rw [hb] at h; exact ⟨S, ρ, τ, hS, h⟩
    | some w =>
      obtain ⟨p, e, s, u⟩ := w
      rw [hb] at h
      obtain ⟨h1, h4⟩ := an_i h
      obtain ⟨b1, b2, b3⟩ := bad_ok hb
      obtain ⟨S', x, ρ', τ', y⟩ := rev_ok hE hS h1 b1 b2 b3
      exact settle_ok hE n S' ρ' τ' (al_i h4 S' x) y

/-! ### 맴돌기 -/

theorem le_ok {L : List (Nat × Nat)} {p j} (h : le' L p j = true) : ∃ i, look p L = some i ∧ i ≤ j := by
  unfold le' at h
  cases hl : look p L with
  | none => rw [hl] at h; cases h
  | some i => rw [hl] at h; exact ⟨i, rfl, Nat.le_of_ble_eq_true h⟩
theorem EvS.term {ne x e} (h : EvS g ne ρ τ c0 x e) : ∃ t, Clean g x t ∧ ¬ Idle g t := by
  cases e with
  | d f => obtain ⟨_, t, a, b, _⟩ := h; exact ⟨t, a, idle_dup b⟩
  | o t q => exact ⟨_, h.1.1, idle_sub h.1.2⟩
  | p t a b => exact ⟨_, h.1.1, idle_pl h.1.2⟩
theorem ring_ok (h : Sat g E xp c0 K ρ τ S) {cv k j m z p} (hs : Wall.S g cv k j m z) (hp : ρ p = k) (hr : ringB S p j = true) : False := by
  unfold ringB at hr
  cases hL : ringL S 40 [(p, j)] [] with
  | none => rw [hL] at hr; cases hr
  | some L =>
    rw [hL] at hr
    obtain ⟨hr, h0⟩ := an_i hr
    have go : ∀ {q i}, le' L q i = true → ∃ t' μ', (∃ p, look p L = some μ' ∧ Clean g (ρ p) t' ∧ ¬ Idle g t') ∧ Clean g (ρ q) t' ∧ μ' ≤ i := by
      intro q i hq
      obtain ⟨i', a, b⟩ := le_ok hq
      have := al_i hr _ (look_mem a)
      simp only [a] at this
      cases he : look q S.ev with
      | none => rw [he] at this; cases this
      | some e => obtain ⟨t, u, v⟩ := (h.ev _ _ (look_mem he)).term; exact ⟨t, i', ⟨q, a, u, v⟩, u, b⟩
    obtain ⟨t0, μ0, a, b, c⟩ := go h0
    refine hs.ringP (P := fun t μ => ∃ p, look p L = some μ ∧ Clean g (ρ p) t ∧ ¬ Idle g t) ?_ a (hp ▸ b) c
    rintro t μ ⟨q, a, b, c⟩
    have hq := al_i hr _ (look_mem a)
    simp only [a] at hq
    cases he : look q S.ev with
    | none => rw [he] at hq; cases hq
    | some e =>
      have ev := h.ev _ _ (look_mem he)
      cases e with
      | d f =>
        obtain ⟨_, t', a', b', c'⟩ := ev
        obtain rfl := b.det a' c (idle_dup b')
        rw [he] at hq; left; rw [c']; exact ⟨b', go hq⟩
      | o t' f =>
        obtain rfl := b.det ev.1.1 c (idle_sub ev.1.2)
        rw [he] at hq; have hq := an_i hq
        right; left; rw [← ev.2]; exact ⟨ev.1.2, ble hq.1, go hq.2⟩
      | p t' f f' =>
        obtain rfl := b.det ev.1.1 c (idle_pl ev.1.2)
        rw [he] at hq; have hq := an_i hq
        right; right; refine ⟨ev.1.2, fun c => ?_⟩
        have : ex g c (τ t') = ρ f ∨ ex g c (τ t') = ρ f' := by rw [ev.2.1, ev.2.2]; cases c <;> cases c0 <;> simp
        rcases this with h | h <;> rw [h]
        · exact go hq.1
        · exact go hq.2

/-! ### 탐색 -/

theorem seen_ok {f j} : ∀ {l : List (Nat × Nat)}, seen f j l = true → ∃ i, (f, i) ∈ l ∧ i ≤ j
  | (e, i) :: l, h => by
    change or(an(Nat.beq e f, Nat.ble i j), seen f j l) = true at h
    rcases or_i h with h | h
    · have h := an_i h
      exact ⟨i, by rw [beq_eq h.1]; exact List.mem_cons_self .., ble h.2⟩
    · obtain ⟨i, a, b⟩ := seen_ok h; exact ⟨i, List.mem_cons_of_mem _ a, b⟩
def vw (xp : Nat → Ctl) (vis : List (Nat × Nat)) : List (Ctl × Nat) := vis.map fun e => (xp e.1, e.2)
/-- 되풀이의 자리에 대한 가정 -/
def Hs (g : List (List Char)) (A : Ctl → Prop) (w : Nat) : List Ctl → List Nat → Prop
  | z :: zs, b :: bs => (∀ w' t, w' ≤ w → WkA g A w' z t → t + 4 ≤ b) ∧ Hs g A w zs bs
  | _, _ => True
theorem Hs.mono {w w'} (hw : w' ≤ w) : ∀ {zs bs}, Hs g A w zs bs → Hs g A w' zs bs
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: _, _ :: _, h => ⟨fun a t ha => h.1 a t (by omega), h.2.mono hw⟩
theorem hyp_ok {q a w} : ∀ {zs bs}, hyp q a zs bs = true → Hs g A w (zs.map ρ) bs → ∀ w' t, w' ≤ w → WkA g A w' (ρ q) t → t + 4 ≤ a
  | z :: zs, b :: bs, h, hs, w', t, hw, wk => by
    unfold hyp at h
    rcases or_i h with h | h
    · have h := an_i h
      have := hs.1 w' t hw (by rw [beq_eq h.1]; exact wk); have := ble h.2; omega
    · exact hyp_ok h hs.2 w' t hw wk

theorem act_eq (c0 cv : Bool) : ∃ k, act c0 k = cv := by cases c0 <;> cases cv <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

theorem exB_i {k : Nat → Bool} : ∀ {n}, exB k n = true → ∀ f, f < n → k f = true
  | n+1, h, f, hf => by
    obtain ⟨h1, h2⟩ := an_i (a := exB k n) h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hf with hf | rfl
    · exact exB_i h1 f hf
    · exact h2

theorem run_ok (hE : EnvS g A E xp) {G : Nat} : ∀ n S j c vis a bs ρ τ k zs m z t w, run E (G+4) n S j c vis a bs = true → Sat g E xp c0 (k :: zs) ρ τ S →
    Wall.S g (act c0 c) k j m z → Only g A (act c0 c) k j → V g (act c0 c) (vw xp vis) k j → WkA g A w z t → (∀ w' ≤ w, ∀ z t, WkA g A w' z t → t ≤ G) → Hs g A w zs bs → m + t + 4 ≤ a := by
  intro n; induction n with
  | zero => intro S j c vis a bs ρ τ k zs m z t w h; cases h
  | succ n ih =>
    intro S j c vis a bs ρ τ k zs m z t w h hS hs hO hv hw H Hz
    change step E (G+4) (run E (G+4) n) S j c vis a bs S.cx = true at h
    have hcx := hS.cx
    cases hc : S.cx with
    | nil => rw [hc] at h; cases h
    | cons p zn =>
      rw [hc] at h hcx
      change runE E (G+4) (run E (G+4) n) S p zn j c vis a bs (look p S.ev) = true at h
      simp only [List.map_cons, List.cons.injEq] at hcx
      obtain ⟨hp, hz⟩ := hcx
      have hat : ∀ q, Sat g E xp c0 (ρ q :: zs) ρ τ (S.wc (q :: zn)) := fun q => ⟨hS.xp, hS.ev, hS.gt, by simp [St.wc, hz]⟩
      -- 값 하나를 다 다룬 뒤
      have fin : ∀ q a, z = ρ q → fin (G+4) (run E (G+4) n) S zn bs q a = true → t + 4 ≤ a := by
        intro q a hq h
        rcases or_i h with h | h
        · have := ble h; have := H w (Nat.le_refl _) _ _ hw; omega
        obtain ⟨h4, h⟩ := an_i h
        have h4 := ble h4
        rcases or_i h with h | h
        · exact hyp_ok h (hz ▸ Hz) w t (Nat.le_refl _) (hq ▸ hw)
        have h := an_i h
        have hS' : Sat g E xp c0 (ρ q :: ρ q :: zs) ρ τ (S.wc (q :: q :: zn)) := ⟨hS.xp, hS.ev, hS.gt, by simp [St.wc, hz]⟩
        have : ∀ w', w' ≤ w → ∀ t, WkA g A w' (ρ q) t → t + 4 ≤ a := by
          intro w'
          induction w' using Nat.strongRecOn with
          | _ w' ih' =>
            intro hw' t ht
            cases ht with
            | z => omega
            | @s w1 cv _ m' z' t' s1 o1 wk =>
              obtain ⟨cr, rfl⟩ := act_eq c0 cv
              have hh : run E (G+4) n (S.wc (q :: q :: zn)) 0 cr [] a (a :: bs) = true := by cases cr; exact h.1; exact h.2
              exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ w1 hh hS' s1 o1 (fun _ _ h => nomatch h) wk (fun w'' h'' => H w'' (by omega))
                ⟨fun w'' t'' h1 h2 => ih' w'' (by omega) (by omega) t'' h2, Hz.mono (by omega)⟩
        exact this w (Nat.le_refl _) t (hq ▸ hw)
      cases hl : look p S.ev with
      | some e =>
        rw [hl] at h
        have ev := hS.ev _ _ (look_mem hl)
        rw [hp] at ev
        cases e with
        | d f =>
          obtain ⟨hf, hd⟩ := ev
          obtain ⟨s', v', no⟩ := hs.dd hv hd
          rcases or_i h with h | h
          · obtain ⟨i, h1, h2⟩ := seen_ok h
            have := no i (List.mem_map.2 ⟨(f, i), h1, by rw [hS.xp _ hf]⟩); omega
          · rcases or_i h with h | h
            · exact (ring_ok hS hs hp h).elim
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ w h (hat f) s' (hO.dd hd).2 (by unfold vw at v' ⊢; rw [List.map_cons, ← hS.xp _ hf]; exact v') hw H Hz
        | o t' q =>
          obtain ⟨o, hq⟩ := ev
          rcases j with _ | _ | j
          · obtain ⟨rfl, hz'⟩ := hs.o0 o
            have := fin q (a+1) (hz'.trans hq.symm) h; omega
          · obtain ⟨rfl, hz'⟩ := hs.o1 o
            have := fin q a (hz'.trans hq.symm) h; omega
          · obtain ⟨m', rfl, s', v'⟩ := hs.o2 hv o
            cases a with
            | zero => cases h
            | succ a =>
              have := ih _ _ _ _ _ _ _ _ _ _ _ _ _ w h (hat q) (hq ▸ s') (hq ▸ hO.oo o) (hq ▸ v') hw H Hz
              omega
        | p t' q0 q1 =>
          obtain ⟨o, h0, h1⟩ := ev
          have hq : ρ ib(c, q1, q0) = ex g (act c0 c) (τ t') := by cases c; exact h0; exact h1
          cases j with
          | zero =>
            obtain ⟨rfl, hz'⟩ := hs.p0 o
            have := fin _ (a+1) (hz'.trans hq.symm) h; omega
          | succ j =>
            obtain ⟨s', v'⟩ := hs.p1 hv o
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ w h (hat _) (hq ▸ s') (hq ▸ hO.pp o) (hq ▸ v') hw H Hz
      | none =>
        rw [hl] at h
        obtain ⟨hF, h⟩ := an_i h
        obtain ⟨hO', h⟩ := an_i h
        obtain ⟨hP, hD⟩ := an_i h
        obtain ⟨f2, f0⟩ := an_i hF
        have f2 := ble f2
        have pn : p < S.nx := free_cx f0 (by rw [hc]; exact List.mem_cons_self ..)
        have e : ∀ {ρ : Nat → Ctl} {v w}, upd (upd ρ S.nx v) (S.nx + 1) w p = ρ p := by intros; rw [upd_ne (by omega), upd_ne (by omega)]
        have e0 : ∀ {ρ : Nat → Ctl} {v w}, upd (upd ρ S.nx v) (S.nx + 1) w S.nx = v := by intros; rw [upd_ne (by omega), upd_at]
        obtain ⟨t', c1, c2 | c2 | c2⟩ := hs.ev
        · obtain ⟨f, hf, hx⟩ := hE.ex _ _ _ _ _ (hs.dup c1 c2).1 c2 (hO.dd ⟨t', c1, c2, rfl⟩).1
          have hd : Dr g k (ρ f) := ⟨t', c1, c2, by rw [hx, hS.xp _ hf]⟩
          rcases or_i (exB_i hD f hf) with h | h
          · obtain ⟨i, h1, h2⟩ := seen_ok h
            have := (hs.dd hv hd).2.2 i (List.mem_map.2 ⟨(f, i), h1, by rw [hS.xp _ hf]⟩); omega
          · obtain ⟨S', ρ', τ', x, y⟩ := settle_ok hE _ _ ρ τ h (hS.put (p := p) (e := .d f) (by rw [hp]; exact ⟨hf, hd⟩))
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ w y x hs hO hv hw H Hz
        · have h' := hS.up f0 (Nat.le_refl _) f2 (next g t' true) t'
          obtain ⟨S', ρ', τ', x, y⟩ := settle_ok hE _ _ _ _ hO' (h'.put (p := p) (e := .o S.nx S.nx) (by
            rw [upd_ne (by omega), hp]; simp only [EvS, upd_at]; exact ⟨⟨c1, c2⟩, trivial⟩))
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ w y x hs hO hv hw H Hz
        · have h' := (hS.up f0 (Nat.le_refl _) f2 (ex g c0 t') t').up (n := S.nx + 1) f0 (by omega) (by omega) (ex g (!c0) t') t'
          obtain ⟨S', ρ', τ', x, y⟩ := settle_ok hE _ _ _ _ hP (h'.put (p := p) (e := .p S.nx S.nx (S.nx + 1)) (by
            rw [e, hp]; simp only [EvS, upd_at, e0]; exact ⟨⟨c1, c2⟩, trivial, trivial⟩))
          exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ w y x hs hO hv hw H Hz

/-- 탐색이 참이면, 값을 차례로 다루는 동안 늘 A 로만 나가면 느는 양의 합은 G 이하이다. -/
theorem judge_ok (hE : EnvS g A E xp) {G n : Nat} (h : judge E G n = true) : ∀ w k t, WkA g A w k t → t ≤ G := by
  intro w
  induction w using Nat.strongRecOn with
  | _ w ihw =>
    intro k t hw
    cases hw with
    | z => omega
    | @s w cv _ m z t s1 o1 wk =>
      let ρ : Nat → Ctl := fun i => if i < E.ne then xp i else k
      have hS : Sat g E xp cv [k] ρ ρ (ini E) := ⟨fun f hf => if_pos hf, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), by
        show [ρ E.ne] = [k]; simp [ρ]⟩
      have := run_ok (c0 := cv) hE n _ 0 false _ _ _ ρ ρ k [] m z t w h hS s1 o1 (fun _ _ h => nomatch h) wk (fun w' hw' => ihw w' (by omega)) trivial
      omega

end Aheui.Wall.Judge
#print axioms Aheui.Wall.Judge.judge_ok
