import Queue
/-! # 탐색 함수가 옳다
  실제 배치에서 온 `World` 가 있으면, 탐색 나무에 그 배치를 그대로 따라가는 길이 있다. 그래서 탐색이 참으로 끝나면 그 배치는 `Fin` 이다. -/
namespace Aheui

def Pos.st : Pos → Nat | .firm c => 2 * c + 1 | .on _ x δ => 2 * x + (bif δ then 1 else 0)
def Pos.e : Pos → Nat | .firm _ => 6 | .on e _ _ => e

theorem nth_set (d v : Nat) : ∀ (l : List Nat) (e x : Nat), nth d (l.set e v) x = if x = e ∧ e < l.length then v else nth d l x := by
  intro l; induction l with
  | nil => intro e x; simp
  | cons a t ih =>
    intro e x
    cases e with
    | zero => cases x with
      | zero => rfl
      | succ x => rfl
    | succ e => cases x with
      | zero => rfl
      | succ x =>
        show nth d (t.set e v) x = _
        rw [ih]
        simp only [List.length_cons, Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right]; rfl

theorem setK_eq : ∀ (l : List Nat) (e v : Nat) (k : List Nat → Bool), setK l e v k = k (l.set e v) := by
  intro l; induction l with
  | nil => intro e v k; rfl
  | cons a t ih =>
    intro e v k
    cases e with
    | zero => rfl
    | succ e => show setK t e v (fun t' => k (a :: t')) = _; rw [ih]; rfl

/-! ### 비행의 성질 -/

noncomputable def evr (X : Nat) (k : Nat → Bool) (l : List Nat) : Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ r => k r)
    (fun s _ ih w r => bif' (Nat.beq (Nat.land X s) X) (frc (Nat.add r w) (ih (Nat.mul w 2))) (ih (Nat.mul w 2) r)) l
theorem evr_cons (X k s t w r) : evr X k (s :: t) w r =
    (bif' (Nat.beq (Nat.land X s) X) (evr X k t (Nat.mul w 2) (Nat.add r w)) (evr X k t (Nat.mul w 2) r)) := by
  rw [← frc_eq (Nat.add r w) (evr X k t (Nat.mul w 2))]; rfl

/-- `every` 가 모은 비트는 모두 X 의 비행 전부가 가진 성질이다 -/
theorem every_ok {X : Nat} {l : List Nat} {k : Nat → Bool} (h : every X l k = true) :
    ∃ r, k r = true ∧ ∀ x, r.testBit x = true → Nat.land X (nth 0 l x) = X := by
  have key : ∀ (l : List Nat) (j r : Nat), r < 2^j → List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ r => k r)
      (fun s _ ih w r => bif' (Nat.beq (Nat.land X s) X) (frc (Nat.add r w) (ih (Nat.mul w 2))) (ih (Nat.mul w 2) r)) l (2^j) r = true →
      ∃ r', k r' = true ∧ ∀ x, r'.testBit x = true → r.testBit x = true ∨ (j ≤ x ∧ Nat.land X (nth 0 l (x - j)) = X) := by
    intro l; induction l with
    | nil => intro j r _ h; exact ⟨r, h, fun x hx => .inl hx⟩
    | cons s t ih =>
      intro j r hr h
      have e2 : Nat.mul (2^j) 2 = 2^(j+1) := (Nat.pow_succ ..).symm
      have h : evr X k (s :: t) (2^j) r = true := h
      rw [evr_cons, e2] at h
      have next : ∀ {x}, j + 1 ≤ x ∧ Nat.land X (nth 0 t (x - (j+1))) = X → j ≤ x ∧ Nat.land X (nth 0 (s :: t) (x - j)) = X := by
        rintro x ⟨h1, h2⟩
        refine ⟨by omega, ?_⟩
        rw [show x - j = (x - (j+1)) + 1 by omega]; exact h2
      cases hb : Nat.beq (Nat.land X s) X with
      | false =>
        rw [hb] at h
        obtain ⟨r', h1, h2⟩ := ih (j+1) r (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))) h
        exact ⟨r', h1, fun x hx => (h2 x hx).imp id next⟩
      | true =>
        rw [hb] at h
        obtain ⟨r', h1, h2⟩ := ih (j+1) (Nat.add r (2^j)) (by show r + 2^j < _; rw [Nat.pow_succ]; omega) h
        refine ⟨r', h1, fun x hx => ?_⟩
        rcases h2 x hx with g | g
        · by_cases hxj : x = j
          · subst hxj; exact .inr ⟨Nat.le_refl _, by rw [Nat.sub_self]; exact Nat.eq_of_beq_eq_true hb⟩
          · left
            have : r + 2^j = 2^j * 1 ||| r := by rw [← Nat.two_pow_add_eq_or_of_lt hr, Nat.mul_one, Nat.add_comm]
            have g : (r + 2^j).testBit x = true := g
            rw [this, Nat.mul_one, Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (fun h => hxj h.symm), Bool.false_or] at g
            exact g
        · exact .inr (next g)
  obtain ⟨r, h1, h2⟩ := key l 0 0 (by decide) h
  refine ⟨r, h1, fun x hx => ?_⟩
  rcases h2 x hx with g | g
  · rw [Nat.zero_testBit] at g; cases g
  · exact g.2

/-- 수 v 가 비행 e 의 참인 성질만 말한다 -/
structure Summ (W : World) (e v : Nat) : Prop where
  lt : v / 1024 < 32
  p : ∀ x, (v % 32).testBit x = true → x < 5 ∧ W.b e x = false
  q : ∀ x, (v / 32 % 32).testBit x = true → x < 5 ∧ W.b e x = true
  v : ∀ x, (v / 1024).testBit x = true → x ∈ (W.S e).E ++ (W.S e).O

theorem bit_lt {a x : Nat} (h : (a % 32).testBit x = true) : x < 5 ∧ a.testBit x = true := by
  rw [show (32:Nat) = 2^5 from rfl, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_iff] at h; exact h

theorem tri_ok {W : World} {e P Q V} (h1 : ∀ x < 5, P.testBit x = true → W.b e x = false) (h2 : ∀ x < 5, Q.testBit x = true → W.b e x = true)
    (h3 : ∀ x < 5, V.testBit x = true → x ∈ (W.S e).E ++ (W.S e).O) : Summ W e (tri P Q V) := by
  have e0 : tri P Q V = P % 32 + (32 * (Q % 32) + 1024 * (V % 32)) := rfl
  have e1 : tri P Q V % 32 = P % 32 := by rw [e0]; omega
  have e2 : tri P Q V / 32 % 32 = Q % 32 := by rw [e0]; omega
  have e3 : tri P Q V / 1024 = V % 32 := by rw [e0]; omega
  refine ⟨by rw [e3]; omega, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [e1] at hx; have := bit_lt hx; exact ⟨this.1, h1 x this.1 this.2⟩
  · rw [e2] at hx; have := bit_lt hx; exact ⟨this.1, h2 x this.1 this.2⟩
  · rw [e3] at hx; have := bit_lt hx; exact h3 x this.1 this.2

theorem two_bits : ∀ w < 32, w &&& (w - 1) ≠ 0 → ∃ x, x < 5 ∧ ∃ y, y < 5 ∧ x ≠ y ∧ w.testBit x = true ∧ w.testBit y = true := by decide +kernel

theorem some_bit {a : Nat} (h : a ≠ 0) : ∃ x, a.testBit x = true := Nat.exists_testBit_of_ne_zero h

theorem clash1_ok {W : World} {m e e' u v} (hW : W.Ok m) (h1 : Used m e) (h2 : Used m e') (hu : Summ W e u) (hv : Summ W e' v) : clash1 u v = false := by
  cases h : clash1 u v with
  | false => rfl
  | true =>
    exfalso
    unfold clash1 at h
    rw [frc_eq] at h
    cases g : z (Nat.lor (Nat.land (Nat.mod u 32) (Nat.mod (Nat.div v 32) 32)) (Nat.land (Nat.mod v 32) (Nat.mod (Nat.div u 32) 32))) with
    | true => rw [g] at h; cases h
    | false =>
      rw [g] at h
      cases g2 : z (Nat.land (Nat.land (Nat.div u 1024) (Nat.div v 1024)) (Nat.pred (Nat.land (Nat.div u 1024) (Nat.div v 1024)))) with
      | true => rw [g2] at h; cases h
      | false =>
        have n1 : ((u % 32) &&& (v / 32 % 32)) ||| ((v % 32) &&& (u / 32 % 32)) ≠ 0 := fun hh => by
          have := z_iff.2 hh; exact absurd (g.symm.trans this) (by decide)
        have n2 : ((u / 1024) &&& (v / 1024)) &&& (((u / 1024) &&& (v / 1024)) - 1) ≠ 0 := fun hh => by
          have := z_iff.2 hh; exact absurd (g2.symm.trans this) (by decide)
        obtain ⟨x, _, y, _, hxy, hx, hy⟩ := two_bits _ (Nat.lt_of_le_of_lt Nat.and_le_left hu.lt) n2
        rw [Nat.testBit_and, Bool.and_eq_true] at hx hy
        have hb := hW.same e e' h1 h2 x y hxy (hu.v x hx.1) (hu.v y hy.1) (hv.v x hx.2) (hv.v y hy.2)
        obtain ⟨t, ht⟩ := some_bit n1
        rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at ht
        rcases ht with ⟨a, b⟩ | ⟨a, b⟩
        · have a := (hu.p t a).2; have b := (hv.q t b).2; rw [hb] at a; rw [a] at b; cases b
        · have a := (hv.p t a).2; have b := (hu.q t b).2; rw [hb] at b; rw [a] at b; cases b

/-! ### 들고 다니는 목록 -/

/-- 배치마다 비행 i e 하나씩이 표에 있다 -/
abbrev Flights (W : World) (m : Nat) (tb : List Tab) (i : Nat → Nat) (R : Nat → Nat → Bool → Prop) : Prop :=
  ∀ e, Used m e → Follows (nth noTab tb e) m (cellOf e) (W.S e) (W.b e) (i e) (R e)

structure Lists (W : World) (m : Nat) (i : Nat → Nat) (al pq dad : List Nat) : Prop where
  l1 : al.length = 6
  l2 : pq.length = 6
  l3 : dad.length = 6
  al : ∀ e, Used m e → (nth 0 al e).testBit (i e) = true
  pq : ∀ e, nth 0 pq e = 0 ∨ (Used m e ∧ Summ W e (nth 0 pq e))
  dad : ∀ e t, nth 0 dad e = t + 1 → e < 5 ∧ m.testBit e = true ∧ W.Dad m e t ∧ t ≠ e

theorem clash_ok {W : World} {m i al pq dad e v} (hW : W.Ok m) (hL : Lists W m i al pq dad) (he : Used m e) (hv : Summ W e v) : clash pq e v = false := by
  have key : ∀ (l : List Nat) (j : Nat), (∀ x, nth 0 l x = nth 0 pq (j + x)) →
      List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun u _ ih i => bif' (Nat.beq i e) (ih (Nat.succ i)) (bif' (clash1 u v) true (ih (Nat.succ i)))) l j = false := by
    intro l; induction l with
    | nil => intro j _; rfl
    | cons u t ih =>
      intro j h
      have hu : u = nth 0 pq j := h 0
      have ih := ih (j+1) fun x => by have := h (x+1); rw [show j + 1 + x = j + (x+1) by omega]; exact this
      have c : clash1 u v = false := by
        rcases hL.pq j with g | ⟨g1, g2⟩
        · rw [hu, g]
          unfold clash1
          have : ∀ a b, z (Nat.lor (Nat.land (Nat.mod 0 32) a) (Nat.land b (Nat.mod (Nat.div 0 32) 32))) = true := by
            intro a b; apply z_iff.2; show ((0 % 32) &&& a) ||| (b &&& (0 / 32 % 32)) = 0; simp
          rw [this]
        · rw [hu]; exact clash1_ok hW g1 he g2 hv
      show (bif' (Nat.beq j e) _ (bif' (clash1 u v) true _)) = false
      rw [c]
      cases Nat.beq j e <;> exact ih
  exact key pq 0 fun x => by rw [Nat.zero_add]

/-- 비행의 명령열 fw 가 11 = ㅃ, 90 = ㅃ 타, 723 = ㅃ 타 ㅃ 이면 실제로 그렇게 왔다 -/
def FwOk (W : World) (m fw : Nat) : Pos → Prop
  | .firm _ => True
  | .on e x δ => 2 ≤ fw ∧ (fw = 11 → e < 5 ∧ x = 3 ∧ W.mv m true (.firm e) = some (.on e x δ)) ∧
      (fw = 90 → e < 5 ∧ x = 2 ∧ ∃ a, W.mv m true (.firm e) = some (.on e 3 a) ∧ W.mv m true (.on e 3 a) = some (.on e x δ)) ∧
      (fw = 723 → e < 5 ∧ x = 3 ∧ ∃ a b, W.mv m true (.firm e) = some (.on e 3 a) ∧ W.mv m true (.on e 3 a) = some (.on e 2 b) ∧ W.mv m true (.on e 2 b) = some (.on e x δ))

def PosOk (m : Nat) (R : Nat → Nat → Bool → Prop) : Pos → Prop
  | .firm c => c < 5 ∧ m.testBit c = true
  | .on e x δ => Used m e ∧ R e x δ ∧ x < 5

variable {W : World} {m : Nat} {tb : List Tab} {i : Nat → Nat} {R : Nat → Nat → Bool → Prop} {go : Go}

theorem used_lt {e} (h : Used m e) : e < 6 := by rcases h with h | h <;> omega
theorem firm_used {c} (h : c < 5) (hm : m.testBit c = true) : Used m c := .inl ⟨h, hm⟩

theorem dads_ok {al pq dad e t} (hW : W.Ok m) (hL : Lists W m i al pq dad) (he : e < 5) (hm : m.testBit e = true) (hd : W.Dad m e t) (ht : t ≠ e) : dads dad e t = false := by
  have key : ∀ (l : List Nat) (j : Nat), (∀ x, nth 0 l x = nth 0 dad (j + x)) →
      List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun d _ ih i =>
        bif' (bif' (z d) true (bif' (Nat.beq i e) true (Nat.beq d (Nat.succ t)))) (ih (Nat.succ i)) true) l j = false := by
    intro l; induction l with
    | nil => intro j _; rfl
    | cons d l ih =>
      intro j h
      have hu : d = nth 0 dad j := h 0
      have ih := ih (j+1) fun x => by have := h (x+1); rw [show j + 1 + x = j + (x+1) by omega]; exact this
      have c : (bif' (z d) true (bif' (Nat.beq j e) true (Nat.beq d (Nat.succ t)))) = true := by
        cases d with
        | zero => rfl
        | succ d =>
          show (bif' (Nat.beq j e) true (Nat.beq (d+1) (t+1))) = true
          cases g : Nat.beq j e with
          | true => rfl
          | false =>
            obtain ⟨g1, g2, g3, g4⟩ := hL.dad j d hu.symm
            have : j ≠ e := fun hh => by rw [hh, Nat.beq_refl] at g; cases g
            have := hW.dad j e d t g1 he this g2 hm g3 hd g4 ht
            subst this; exact Nat.beq_refl _
      show (bif' (bif' (z d) true (bif' (Nat.beq j e) true (Nat.beq d (Nat.succ t)))) _ true) = false
      rw [c]; exact ih
  exact key dad 0 fun x => by rw [Nat.zero_add]

/-- 다음 자리로 가는 호출 -/
abbrev Call (go : Go) (p : Pos) (fw q n mm rd ep : Nat) (past : List Past) (al pq dad : List Nat) : Prop := go p.st p.e fw q n mm rd ep past al pq dad = true

theorem land_ok {e fw t δ q n mm rd ep past al pq dad} (hW : W.Ok m) (hL : Lists W m i al pq dad) (h : land' m go e fw t δ q n mm rd ep past al pq dad = true)
    (hδ : m.testBit t = true → δ = true) (hd : fw / 8 = 723 → m.testBit t = true → e < 5 ∧ m.testBit e = true ∧ W.Dad m e t)
    (hfw : m.testBit t = false → FwOk W m fw (.on e t δ)) :
    ∃ fw' dad', Call go (bif m.testBit t then .firm t else .on e t δ) fw' q n mm rd ep past al pq dad' ∧ Lists W m i al pq dad' ∧ FwOk W m fw' (bif m.testBit t then .firm t else .on e t δ) := by
  unfold land' at h
  rw [frc_eq] at h
  cases hm : m.testBit t with
  | false =>
    rw [hm] at h
    refine ⟨fw, dad, ?_, hL, hfw hm⟩
    cases δ <;> exact h
  | true =>
    rw [hm] at h
    have hδ := hδ hm; subst hδ
    cases g1 : Nat.beq (Nat.div fw 8) 723 with
    | false => rw [g1] at h; exact ⟨0, dad, h, hL, trivial⟩
    | true =>
      cases g2 : Nat.beq t e with
      | true => rw [g1, g2] at h; exact ⟨0, dad, h, hL, trivial⟩
      | false =>
        rw [g1, g2] at h
        obtain ⟨h1, h2, h3⟩ := hd (Nat.eq_of_beq_eq_true g1) hm
        have hte : t ≠ e := fun hh => by rw [hh, Nat.beq_refl] at g2; cases g2
        have h : (bif' (dads dad e t) true (frc (Nat.succ t) fun t1 => setK dad e t1 fun dad => go (Nat.succ (Nat.mul 2 t)) 6 0 q n mm rd ep past al pq dad)) = true := h
        rw [dads_ok hW hL h1 h2 h3 hte, frc_eq, setK_eq] at h
        refine ⟨0, dad.set e (t+1), h, ⟨hL.l1, hL.l2, by rw [List.length_set]; exact hL.l3, hL.al, hL.pq, fun x y hx => ?_⟩, trivial⟩
        rw [nth_set] at hx
        split at hx
        · rename_i hh; obtain ⟨rfl, _⟩ := hh; have := Nat.succ.inj hx; subst this; exact ⟨h1, h2, h3, hte⟩
        · exact hL.dad x y hx

theorem leg_ok {e fw f q n mm rd ep past al pq dad t δ X} (hW : W.Ok m) (hF : Flights W m tb i R) (hL : Lists W m i al pq dad) (he : Used m e)
    (h : leg m go (nth noTab tb e) e fw (nth 0 al e) f q n mm rd ep past al pq dad t δ X = true) (hX : X.testBit (i e) = true) :
    ∃ al' pq', land' m go e (bif f then 8 * fw + t else 2) t δ q n mm rd ep past al' pq' dad = true ∧ Lists W m i al' pq' dad := by
  have F := hF e he
  have he6 := used_lt he
  unfold leg at h
  rw [frc_eq, emp_false F.ge hX, frc_eq] at h
  have ef : (Bool.rec 2 (Nat.add (Nat.mul 8 fw) t) f : Nat) = (bif f then 8 * fw + t else 2) := by cases f <;> rfl
  rw [ef] at h
  cases g : Nat.beq X (nth 0 al e) with
  | true => rw [g] at h; exact ⟨al, pq, h, hL⟩
  | false =>
    rw [g] at h
    have h : (frc (salt X) fun X => every X (nth noTab tb e).pass fun P => every X (nth noTab tb e).bnc fun Q => every X (nth noTab tb e).vis fun V => frc (tri P Q V) fun v =>
          bif' (clash pq e v) true (setK al e X fun al => setK pq e v fun pq => land' m go e (bif f then 8 * fw + t else 2) t δ q n mm rd ep past al pq dad)) = true := h
    rw [frc_eq] at h
    have hX' : (salt X).testBit (i e) = true := by rw [salt_bit F.ge]; exact hX
    obtain ⟨P, h, hP⟩ := every_ok h
    obtain ⟨Q, h, hQ⟩ := every_ok h
    obtain ⟨V, h, hV⟩ := every_ok h
    rw [frc_eq] at h
    have sub : ∀ {s : Nat}, Nat.land (salt X) s = salt X → s.testBit (i e) = true := fun {s} hs => by
      rw [← hs, land_bit, Bool.and_eq_true] at hX'; exact hX'.2
    have hS : Summ W e (tri P Q V) := tri_ok (fun x hx hb => F.pass x hx (sub (hP x hb))) (fun x hx hb => F.bnc x hx (sub (hQ x hb))) (fun x hx hb => F.vis x hx (sub (hV x hb)))
    rw [clash_ok hW hL he hS] at h
    have h : (setK al e (salt X) fun al => setK pq e (tri P Q V) fun pq => land' m go e (bif f then 8 * fw + t else 2) t δ q n mm rd ep past al pq dad) = true := h
    rw [setK_eq, setK_eq] at h
    refine ⟨_, _, h, ⟨by rw [List.length_set]; exact hL.l1, by rw [List.length_set]; exact hL.l2, hL.l3, fun x hx => ?_, fun x => ?_, hL.dad⟩⟩
    · rw [nth_set]; split
      · rename_i hh; rw [hh.1]; exact hX'
      · exact hL.al x hx
    · rw [nth_set]; split
      · rename_i hh; rw [hh.1]; exact .inr ⟨he, hS⟩
      · exact hL.pq x

theorem each_ok {g : Nat → Bool → Nat → Bool} {X t δ i} (hX : X.testBit i = true) : ∀ {r : Row}, each g X r = true → r.Has t δ i → ∃ X', g t δ X' = true ∧ X'.testBit i = true := by
  intro r; induction r with
  | n => intro _ h; cases h
  | c t' s a b tl ih =>
    intro h hh
    have h : (bif' (g t' true (Nat.land X a)) (bif' (g t' false (Nat.land X b)) (each g X tl) false) false) = true := h
    cases g1 : g t' true (Nat.land X a) with
    | false => rw [g1] at h; cases h
    | true =>
      cases g2 : g t' false (Nat.land X b) with
      | false => rw [g1, g2] at h; cases h
      | true =>
        rw [g1, g2] at h
        rcases hh with ⟨rfl, _, hb⟩ | hh
        · cases δ
          · exact ⟨_, g2, by rw [land_bit, hX]; exact hb⟩
          · exact ⟨_, g1, by rw [land_bit, hX]; exact hb⟩
        · exact ih h hh

/-- **다음 칸을 옳게 찾는다.** -/
theorem fly_ok {p fw past al pq dad q n mm rd ep f} (hW : W.Ok m) (hF : Flights W m tb i R) (hp : PosOk m R p) (hfw : FwOk W m fw p) (hL : Lists W m i al pq dad)
    (h : fly m tb go p.st p.e fw past al pq dad q n mm rd ep f = true) :
    W.mv m f p = none ∨ ∃ p' al' pq' dad' fw', W.mv m f p = some p' ∧ Call go p' fw' q n mm rd ep past al' pq' dad' ∧ PosOk m R p' ∧ FwOk W m fw' p' ∧ Lists W m i al' pq' dad' := by
  unfold fly at h
  rw [frc_eq] at h
  cases p with
  | firm c =>
    obtain ⟨hc, hm⟩ := hp
    have hU := firm_used hc hm
    have hcell : cellOf c = c := by unfold cellOf; rw [if_neg (by omega)]
    have F := hF c hU
    have h1 : Nat.div (Pos.firm c).st 2 = c := by show (2 * c + 1) / 2 = c; omega
    rw [h1] at h
    have h : (frc (nth 0 al c) fun old => each (leg m go (nth noTab tb c) c 1 old f q n mm rd ep past al pq dad) old ((nth noTab tb c).row0 f)) = true := h
    rw [frc_eq] at h
    cases e : (W.S c).mv (!m.testBit 4) (W.b c 4) f c with
    | none => left; show arr m c _ = none; rw [e]; rfl
    | some yd =>
      obtain ⟨y, δ⟩ := yd
      right
      have hmv : W.mv m f (.firm c) = some (bif m.testBit y then .firm y else .on c y δ) := by show arr m c _ = _; rw [e]; rfl
      obtain ⟨f1, f2⟩ := F.init (by rw [hcell]; exact hm) f y δ (by rw [hcell]; exact e)
      have hy : y < 5 := (hW.ok c hU).lt y (hop_mem e)
      obtain ⟨X, h, hX⟩ := each_ok (hL.al c hU) h f1
      obtain ⟨al', pq', h, hL'⟩ := leg_ok hW hF hL hU h hX
      obtain ⟨fw', dad', g1, g2, g3⟩ := land_ok hW hL' h (fun g => by rw [g, Bool.or_true]) (fun g => by cases f <;> simp at g; omega) (fun g => by
        rw [g] at hmv
        have hd : (δ || m.testBit y) = δ := by rw [g, Bool.or_false]
        rw [hd]
        cases f with
        | false => exact ⟨Nat.le_refl 2, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
        | true =>
          refine ⟨by show 2 ≤ 8 * 1 + y; omega, fun h => ⟨hc, ?_, hmv⟩, fun h => ?_, fun h => ?_⟩
          · have h : 8 * 1 + y = 11 := h; omega
          · have h : 8 * 1 + y = 90 := h; omega
          · have h : 8 * 1 + y = 723 := h; omega)
      have ep : (bif m.testBit y then Pos.firm y else .on c y (δ || m.testBit y)) = bif m.testBit y then Pos.firm y else .on c y δ := by
        cases m.testBit y <;> simp
      rw [ep] at g1 g3
      refine ⟨_, al', pq', dad', fw', hmv, g1, ?_, g3, g2⟩
      cases g : m.testBit y with
      | true => exact ⟨hy, g⟩
      | false => exact ⟨hU, f2 g, hy⟩
  | on e x δ0 =>
    obtain ⟨hU, hR, hx⟩ := hp
    have he6 := used_lt hU
    have F := hF e hU
    have h1 : Nat.div (Pos.on e x δ0).st 2 = x := by show (2 * x + _) / 2 = x; cases δ0 <;> simp <;> omega
    have h2 : odd (Pos.on e x δ0).st = δ0 := by
      cases δ0
      · show Nat.beq ((2 * x + 0) % 2) 1 = false; rw [show (2 * x + 0) % 2 = 0 by omega]; rfl
      · show Nat.beq ((2 * x + 1) % 2) 1 = true; rw [show (2 * x + 1) % 2 = 1 by omega]; rfl
    have h3 : Nat.beq (Pos.on e x δ0).e 6 = false := by
      cases g : Nat.beq (Pos.on e x δ0).e 6 with
      | false => rfl
      | true => have : e = 6 := Nat.eq_of_beq_eq_true g; omega
    rw [h1, h2, h3] at h
    have h : (frc (nth 0 al e) fun old => each (leg m go (nth noTab tb e) e fw old f q n mm rd ep past al pq dad) old ((nth noTab tb e).row x δ0 f)) = true := h
    rw [frc_eq] at h
    cases e1 : (W.S e).mv (!m.testBit 4) (W.b e 4) (δ0 ^^ (W.b e x ^^ !f)) x with
    | none => left; show arr m e _ = none; rw [e1]; rfl
    | some yd =>
      obtain ⟨y, δ⟩ := yd
      right
      have hmv : W.mv m f (.on e x δ0) = some (bif m.testBit y then .firm y else .on e y δ) := by show arr m e _ = _; rw [e1]; rfl
      obtain ⟨f1, f2⟩ := F.step x δ0 hR f y δ e1
      have hy : y < 5 := (hW.ok e hU).lt y (hop_mem e1)
      obtain ⟨X, h, hX⟩ := each_ok (hL.al e hU) h f1
      obtain ⟨al', pq', h, hL'⟩ := leg_ok hW hF hL hU h hX
      obtain ⟨w0, w1, w2, w3⟩ := hfw
      obtain ⟨fw', dad', g1, g2, g3⟩ := land_ok hW hL' h (fun g => by rw [g, Bool.or_true]) (fun g gm => by
          cases f with
          | false => simp at g
          | true =>
            have g : (8 * fw + y) / 8 = 723 := g
            obtain ⟨i1, i2, a, b, i3, i4, i5⟩ := w3 (by omega)
            subst i2
            rw [gm] at hmv
            refine ⟨i1, ?_, a, b, δ0, i3, i4, i5, hmv⟩
            rcases hU with h | h
            · exact h.2
            · omega) (fun g => by
        rw [g] at hmv
        have hd : (δ || m.testBit y) = δ := by rw [g, Bool.or_false]
        rw [hd]
        cases f with
        | false => exact ⟨Nat.le_refl 2, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
        | true =>
          refine ⟨by show 2 ≤ 8 * fw + y; omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have h : 8 * fw + y = 11 := h; omega
          · have h : 8 * fw + y = 90 := h
            obtain ⟨i1, i2, i3⟩ := w1 (by omega)
            subst i2
            exact ⟨i1, by omega, δ0, i3, hmv⟩
          · have h : 8 * fw + y = 723 := h
            obtain ⟨i1, i2, a, i3, i4⟩ := w2 (by omega)
            subst i2
            exact ⟨i1, by omega, a, δ0, i3, i4, hmv⟩)
      have ep : (bif m.testBit y then Pos.firm y else .on e y (δ || m.testBit y)) = bif m.testBit y then Pos.firm y else .on e y δ := by
        cases m.testBit y <;> simp
      rw [ep] at g1 g3
      refine ⟨_, al', pq', dad', fw', hmv, g1, ?_, g3, g2⟩
      cases g : m.testBit y with
      | true => exact ⟨hy, g⟩
      | false => exact ⟨hU, f2 g, hy⟩

/-! ### 갇힘 -/

def Pos.key (p : Pos) : Nat := 16 * p.e + p.st

theorem key_inj {p p' : Pos} (h : PosOk m R p) (h' : PosOk m R p') (e : p.key = p'.key) : p = p' := by
  cases p with
  | firm c =>
    cases p' with
    | firm d => have e : 16 * 6 + (2 * c + 1) = 16 * 6 + (2 * d + 1) := e; congr 1; omega
    | on e' x δ =>
      have h1 := used_lt h'.1; have h2 := h'.2.2
      have e : 16 * 6 + (2 * c + 1) = 16 * e' + (2 * x + (bif δ then 1 else 0)) := e
      cases δ <;> simp at e <;> omega
  | on e1 x δ =>
    have h1 := used_lt h.1; have h2 := h.2.2
    cases p' with
    | firm d =>
      have e : 16 * e1 + (2 * x + (bif δ then 1 else 0)) = 16 * 6 + (2 * d + 1) := e
      cases δ <;> simp at e <;> omega
    | on e' x' δ' =>
      have h1 := used_lt h'.1; have h2 := h'.2.2
      have e : 16 * e1 + (2 * x + (bif δ then 1 else 0)) = 16 * e' + (2 * x' + (bif δ' then 1 else 0)) := e
      cases δ <;> cases δ' <;> simp at e <;> first | omega | (congr 1 <;> omega)

/-- 지나온 자리 하나가 말하는 것 -/
def PastOk (W : World) (m : Nat) (R : Nat → Nat → Bool → Prop) (s : St) (ep mm : Nat) (a : Elt) (zz : Bool) : Past → Prop
  | .mk key rd ep' m' q => ∃ (sp : St) (K : Nat), 1 ≤ K ∧ W.run m inp0 K sp = some s ∧ PosOk m R sp.pos ∧ sp.pos.key = key ∧ sp.rd = rd ∧
      q = pack (sp.q ++ [.fr 0]) ∧ (∀ x ∈ sp.q, x.Small) ∧ ep' ≤ ep ∧
      (ep' = ep → ∀ σ k l rd, Lift zz a (m' + k) l → (∃ l' rd', W.run m σ K ⟨sp.pos, l, rd⟩ = some ⟨s.pos, l', rd'⟩ ∧ Lift zz a (mm + k) l') ∧
        ∀ n < K, ∃ s', W.run m σ n ⟨sp.pos, l, rd⟩ = some s' ∧ Calm zz a s'.pos.cell s'.q)

theorem trap_ok {key rd ep mm q k} : ∀ {l : List Past}, trap key rd ep mm q k l = true →
    k = true ∨ ∃ rd' ep' m' q', Past.mk key rd' ep' m' q' ∈ l ∧ ((ep' = ep ∧ m' ≤ mm) ∨ (rd' = rd ∧ q' = q)) := by
  intro l; induction l with
  | nil => intro h; exact .inl h
  | cons p l ih =>
    intro h
    obtain ⟨key', rd', ep', m', q'⟩ := p
    have ih : trap key rd ep mm q k l = true → k = true ∨ ∃ rd1 ep1 m1 q1, Past.mk key rd1 ep1 m1 q1 ∈ Past.mk key' rd' ep' m' q' :: l ∧ ((ep1 = ep ∧ m1 ≤ mm) ∨ (rd1 = rd ∧ q1 = q)) := fun h => by
      rcases ih h with h | ⟨a, b, c, d, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨a, b, c, d, List.mem_cons_of_mem _ h1, h2⟩
    have h : (bif' (Nat.beq ep' ep)
      (bif' (Nat.beq key' key) (bif' (Nat.ble m' mm) true (bif' (bif' (Nat.beq q' q) (Nat.beq rd' rd) false) true (trap key rd ep mm q k l))) (trap key rd ep mm q k l))
      (bif' (Nat.beq rd' rd) (bif' (bif' (Nat.beq key' key) (Nat.beq q' q) false) true (trap key rd ep mm q k l)) k)) = true := h
    cases h1 : Nat.beq ep' ep with
    | true =>
      rw [h1] at h
      cases h2 : Nat.beq key' key with
      | false => rw [h2] at h; exact ih h
      | true =>
        rw [h2] at h
        have h2 := beq_iff.1 h2; subst h2
        cases h3 : Nat.ble m' mm with
        | true => exact .inr ⟨_, _, _, _, List.mem_cons_self .., .inl ⟨beq_iff.1 h1, Nat.le_of_ble_eq_true h3⟩⟩
        | false =>
          rw [h3] at h
          cases h4 : Nat.beq q' q with
          | false => rw [h4] at h; exact ih h
          | true =>
            rw [h4] at h
            cases h5 : Nat.beq rd' rd with
            | false => rw [h5] at h; exact ih h
            | true => exact .inr ⟨_, _, _, _, List.mem_cons_self .., .inr ⟨beq_iff.1 h5, beq_iff.1 h4⟩⟩
    | false =>
      rw [h1] at h
      cases h2 : Nat.beq rd' rd with
      | false => rw [h2] at h; exact .inl h
      | true =>
        rw [h2] at h
        cases h3 : Nat.beq key' key with
        | false => rw [h3] at h; exact ih h
        | true =>
          rw [h3] at h
          have h3 := beq_iff.1 h3; subst h3
          cases h4 : Nat.beq q' q with
          | false => rw [h4] at h; exact ih h
          | true => exact .inr ⟨_, _, _, _, List.mem_cons_self .., .inr ⟨beq_iff.1 h2, beq_iff.1 h4⟩⟩

/-! ### 탐색 전체 -/

structure WInv (W : World) (m : Nat) (i : Nat → Nat) (R : Nat → Nat → Bool → Prop) (s : St) (fw Q n mm ep : Nat) (past : List Past) (al pq dad : List Nat) (a : Elt) : Prop where
  enc : Enc s.q Q n mm a
  emp : s.q = [] → s.pos.cell = 1
  rd : s.rd ≤ 20
  pos : PosOk m R s.pos
  fw : FwOk W m fw s.pos
  ls : Lists W m i al pq dad
  past : ∀ p ∈ past, PastOk W m R s ep mm a (z Q) p

/-- 상태 s 에서 go 가 참이면 s 는 `Fin` 이다 -/
def GoAt (W : World) (m : Nat) (i : Nat → Nat) (R : Nat → Nat → Bool → Prop) (go : Go) (s : St) : Prop :=
  ∀ fw Q n mm ep past al pq dad a, WInv W m i R s fw Q n mm ep past al pq dad a → go s.pos.st s.pos.e fw Q n mm s.rd ep past al pq dad = true → W.Fin m inp0 s

theorem fin_now {s : St} (hr : s.rd ≤ 20) (h : W.step m inp0 s = none ∨ Bad s.q ∨ W.Ever m s) : W.Fin m inp0 s := ⟨0, s, rfl, hr, h⟩

theorem cell_ok {p : Pos} (h : PosOk m R p) : p.cell < 5 ∧ Nat.div p.st 2 = p.cell := by
  cases p with
  | firm c => exact ⟨h.1, by show (2 * c + 1) / 2 = c; omega⟩
  | on e x δ => exact ⟨h.2.2, by show (2 * x + _) / 2 = x; cases δ <;> simp <;> omega⟩

theorem node_ok (hW : W.Ok m) (hF : Flights W m tb i R) {s : St} (hg : ∀ s', W.step m inp0 s = some s' → GoAt W m i R go s') : GoAt W m i R (node m tb go) s := by
  intro fw Q n mm ep past al pq dad a I h
  obtain ⟨hcell, hdiv⟩ := cell_ok I.pos
  unfold node at h
  rw [frc_eq, frc_eq, hdiv] at h
  have hq1 : snoc Q n 1 = pack (s.q ++ [.fr 0]) := by rw [I.enc.q, I.enc.n]; exact snoc_pack (.fr 0) s.q
  have hkey : Nat.add (Nat.mul 16 s.pos.e) s.pos.st = s.pos.key := rfl
  rw [hq1, hkey] at h
  rcases trap_ok h with h | ⟨rd', ep', m', q', hmem, hc⟩
  · rcases oper_ok I.enc hcell I.emp I.rd h with h1 | ⟨q', rd', f, h1, h2, h3, h4⟩
    · exact fin_now I.rd (.inl (by unfold World.step; rw [h1]))
    · cases hmv : W.mv m f s.pos with
      | none => exact fin_now I.rd (.inl (by unfold World.step; rw [h1]; simp only; rw [hmv]))
      | some p' =>
        have hst : W.step m inp0 s = some ⟨p', q', rd'⟩ := step_eq.2 ⟨f, h1, hmv⟩
        rcases h4 with h4 | ⟨Q', n', mm', ep', a', h5, h6, h7⟩
        · exact ⟨1, _, run_one hst, h2, .inr (.inl h4)⟩
        · rcases fly_ok hW hF I.pos I.fw I.ls h5 with g | ⟨p1, al', pq', dad', fw', g1, g2, g3, g4, g5⟩
          · rw [hmv] at g; cases g
          · rw [hmv] at g1; cases g1
            refine Fin.back hst (hg _ hst fw' Q' n' mm' ep' _ al' pq' dad' a' ⟨h6, fun e => absurd e h3, h2, g3, g4, g5, ?_⟩ g2)
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · refine ⟨s, 1, Nat.le_refl _, run_one hst, I.pos, rfl, rfl, rfl, I.enc.sm, by omega, fun he σ k l rd hl => ?_⟩
              rcases h7 with h7 | ⟨_, h8, h9, h10⟩
              · omega
              · rw [h8, h9] at hl
                obtain ⟨e0, l', rd'', e1, e2⟩ := h10 σ k l rd hl
                rw [h8, h9]
                exact ⟨⟨l', rd'', run_one (step_eq.2 ⟨f, e1, hmv⟩), e2⟩, fun n hn => ⟨⟨s.pos, l, rd⟩, by rw [show n = 0 by omega]; rfl, e0⟩⟩
            · have := I.past p hp
              obtain ⟨key, rd0, ep0, m0, q0⟩ := p
              obtain ⟨sp, K, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := this
              refine ⟨sp, K + 1, by omega, by rw [wrun_add, k2]; exact run_one hst, k3, k4, k5, k6, k7, by omega, fun he σ k l rd hl => ?_⟩
              rcases h7 with h7 | ⟨h7, h8, h9, h10⟩
              · omega
              · rw [h8, h9] at hl
                obtain ⟨⟨l1, rd1, e1, e2⟩, e5⟩ := k9 (by omega) σ k l rd hl
                obtain ⟨e0, l', rd'', e3, e4⟩ := h10 σ k l1 rd1 e2
                rw [h8, h9]
                refine ⟨⟨l', rd'', by rw [wrun_add, e1]; exact run_one (step_eq.2 ⟨f, e3, hmv⟩), e4⟩, fun n hn => ?_⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hn) with g | rfl
                · exact e5 n g
                · exact ⟨_, e1, e0⟩
  · obtain ⟨sp, K, k1, k2, k3, k4, k5, k6, k7, _, k9⟩ := I.past _ hmem
    have hp : sp.pos = s.pos := key_inj k3 I.pos k4
    refine fin_now I.rd (.inr (.inr ?_))
    rcases hc with ⟨rfl, hc⟩ | ⟨h1, h2⟩
    · have k9 := k9 rfl
      rw [hp] at k9
      exact ever_of (l := s.q) (rd := s.rd) k1 hc k9 I.enc.lift
    · have hq : sp.q = s.q := pack_inj k7 I.enc.sm (by rw [← k6, h2])
      have : sp = s := by
        cases sp; cases s
        simp only at hp hq k5
        subst hp; subst hq; subst k5; subst h1; rfl
      rw [this] at k2
      exact ever_loop k1 k2

theorem walk_ok (hW : W.Ok m) (hF : Flights W m tb i R) : ∀ fuel s, GoAt W m i R (walk m tb fuel) s := by
  intro fuel; induction fuel with
  | zero => intro s fw Q n mm ep past al pq dad a _ h; cases h
  | succ n ih => intro s; exact node_ok hW hF fun s' _ => ih s'

/-- 처음 걸음들의 칸이 path 가 정한 집합에 든다 -/
def PathOk (W : World) (m : Nat) : List Nat → St → Prop
  | [], _ => True
  | A :: t, s => A.testBit s.pos.cell = true ∧ ∀ s', W.step m inp0 s = some s' → PathOk W m t s'

theorem part_ok (hW : W.Ok m) (hF : Flights W m tb i R) {fuel} : ∀ path s, PathOk W m path s → GoAt W m i R (part m tb fuel path) s := by
  intro path; induction path with
  | nil => intro s _; exact walk_ok hW hF fuel s
  | cons A t ih =>
    intro s hp fw Q n mm ep past al pq dad a I h
    have h : (bif' (A.testBit (Nat.div s.pos.st 2)) (node m tb (part m tb fuel t) s.pos.st s.pos.e fw Q n mm s.rd ep past al pq dad) true) = true := h
    rw [(cell_ok I.pos).2, hp.1] at h
    exact node_ok hW hF (fun s' hs => ih s' (hp.2 s' hs)) _ _ _ _ _ _ _ _ _ _ I h

/-! ### 조각들이 모든 경우를 덮는가 -/

def tls (c : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | [] :: ps => tls c ps
  | (A :: t) :: ps => if A.testBit c then t :: tls c ps else tls c ps
/-- 어떤 칸들로 가든 조각 하나는 맞는다 -/
def coverP : Nat → List (List Nat) → Bool
  | 0, _ => false
  | n+1, ps => ps.any List.isEmpty || (List.range 5).all fun c => coverP n (tls c ps)

theorem tls_mem {c t} : ∀ {ps : List (List Nat)}, t ∈ tls c ps → ∃ A, A :: t ∈ ps ∧ A.testBit c = true := by
  intro ps; induction ps with
  | nil => intro h; cases h
  | cons p ps ih =>
    intro h
    cases p with
    | nil => obtain ⟨A, h1, h2⟩ := ih h; exact ⟨A, List.mem_cons_of_mem _ h1, h2⟩
    | cons A u =>
      unfold tls at h
      split at h
      · rename_i hA
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨A, List.mem_cons_self .., hA⟩
        · obtain ⟨A, h1, h2⟩ := ih h; exact ⟨A, List.mem_cons_of_mem _ h1, h2⟩
      · obtain ⟨A, h1, h2⟩ := ih h; exact ⟨A, List.mem_cons_of_mem _ h1, h2⟩

theorem coverP_ne : ∀ {n ps}, coverP n ps = true → ∃ p, p ∈ ps := by
  intro n; induction n with
  | zero => intro ps h; cases h
  | succ n ih =>
    intro ps h
    unfold coverP at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, h1, _⟩ := List.any_eq_true.1 h; exact ⟨p, h1⟩
    · obtain ⟨t, ht⟩ := ih (List.all_eq_true.1 h 0 (by decide))
      obtain ⟨A, h1, _⟩ := tls_mem ht; exact ⟨_, h1⟩

/-- 칸 번호가 5 미만인 자리 -/
def PosU (m : Nat) : Pos → Prop | .firm c => c < 5 ∧ m.testBit c = true | .on e x _ => Used m e ∧ x < 5

theorem mv_u (hW : W.Ok m) {f p p'} (hp : PosU m p) (h : W.mv m f p = some p') : PosU m p' := by
  have key : ∀ {e : Nat} {r : Option (Nat × Bool)}, Used m e → (∀ y δ, r = some (y, δ) → y < 5) → arr m e r = some p' → PosU m p' := by
    intro e r hU hr h
    cases r with
    | none => cases h
    | some yd =>
      obtain ⟨y, δ⟩ := yd
      have hy := hr y δ rfl
      have h : some (bif m.testBit y then Pos.firm y else .on e y δ) = some p' := h
      cases g : m.testBit y with
      | true => rw [g] at h; cases h; exact ⟨hy, g⟩
      | false => rw [g] at h; cases h; exact ⟨hU, hy⟩
  cases p with
  | firm c => have hU := firm_used hp.1 hp.2; exact key hU (fun y δ e => (hW.ok c hU).lt y (hop_mem e)) h
  | on e x δ => exact key hp.1 (fun y δ' e1 => (hW.ok e hp.1).lt y (hop_mem e1)) h

theorem coverP_ok (hW : W.Ok m) : ∀ {n ps s}, PosU m s.pos → coverP n ps = true → ∃ p ∈ ps, PathOk W m p s := by
  intro n; induction n with
  | zero => intro ps s _ h; cases h
  | succ n ih =>
    intro ps s hu h
    unfold coverP at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 h
      exact ⟨p, h1, by rw [List.isEmpty_iff.1 h2]; trivial⟩
    · have hc : s.pos.cell < 5 := by cases hs : s.pos with | firm c => rw [hs] at hu; exact hu.1 | on e x δ => rw [hs] at hu; exact hu.2
      have h := List.all_eq_true.1 h s.pos.cell (List.mem_range.2 hc)
      cases e : W.step m inp0 s with
      | none =>
        obtain ⟨t, ht⟩ := coverP_ne h
        obtain ⟨A, h1, h2⟩ := tls_mem ht
        exact ⟨_, h1, h2, fun s' hs => by rw [e] at hs; cases hs⟩
      | some s' =>
        obtain ⟨f, _, hmv⟩ := step_eq.1 e
        obtain ⟨t, ht, hp⟩ := ih (s := s') (mv_u hW hu hmv) h
        obtain ⟨A, h1, h2⟩ := tls_mem ht
        exact ⟨_, h1, h2, fun s'' hs => by rw [e] at hs; cases hs; exact hp⟩

/-! ### 시작 -/

/-- 빈 큐로 밯 에 온 자리 -/
def pos0 (m : Nat) : Pos := bif m.testBit 1 then .firm 1 else .on 5 1 true

theorem nth_map (tb : List Tab) (e : Nat) : nth 0 (tb.map Tab.full) e = (nth noTab tb e).full := by
  induction tb generalizing e with
  | nil => cases e <;> rfl
  | cons T t ih => cases e with
    | zero => rfl
    | succ e => exact ih e

theorem start_ok (hW : W.Ok m) (h6 : tb.length = 6) (hF : Flights W m tb i R) {path rd} (hrd : rd ≤ 20) (h : start' m tb rd path = true)
    (hp : PathOk W m path ⟨pos0 m, [], rd⟩) : W.Fin m inp0 ⟨pos0 m, [], rd⟩ := by
  have key : ∀ (l : List Tab) (k : List Nat → Bool),
      List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun T _ ih k => frc T.full fun a => ih fun l => k (a :: l)) l k = k (l.map Tab.full) := by
    intro l; induction l with
    | nil => intro k; rfl
    | cons T t ih => intro k; show (frc T.full fun a => _) = _; rw [frc_eq]; exact ih _
  unfold start' at h
  rw [key] at h
  have hz : ∀ e, nth 0 [0,0,0,0,0,0] e = 0 := fun e => by
    match e with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | n+6 => rfl
  have L : Lists W m i (tb.map Tab.full) [0,0,0,0,0,0] [0,0,0,0,0,0] :=
    ⟨by rw [List.length_map, h6], rfl, rfl, fun e he => by rw [nth_map]; exact (hF e he).full, fun e => .inl (hz e), fun e t h => by rw [hz] at h; cases h⟩
  have E : Enc [] 0 0 0 (.con 0) := ⟨rfl, rfl, (fun x hx => by cases hx), ⟨[], rfl, fun _ => ⟨rfl, rfl⟩⟩, fun h => absurd rfl h⟩
  cases g : m.testBit 1 with
  | true =>
    have e0 : pos0 m = .firm 1 := by unfold pos0; rw [g]; rfl
    rw [e0] at hp ⊢
    rw [g] at h
    exact part_ok hW hF path _ hp 0 0 0 0 0 [] _ _ _ (.con 0) ⟨E, fun _ => rfl, hrd, ⟨by decide, g⟩, trivial, L, fun p hp => by cases hp⟩ h
  | false =>
    have e0 : pos0 m = .on 5 1 true := by unfold pos0; rw [g]; rfl
    rw [e0] at hp ⊢
    rw [g] at h
    have hU : Used m 5 := .inr ⟨rfl, g⟩
    exact part_ok hW hF path _ hp 2 0 0 0 0 [] _ _ _ (.con 0) ⟨E, fun _ => rfl, hrd, ⟨hU, (hF 5 hU).base g, by decide⟩,
      ⟨Nat.le_refl 2, fun h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩, L, fun p hp => by cases hp⟩ h

/-- **조각들이 모두 참이고 표가 빠짐없으면, 어떤 배치든 `Fin` 이다.** -/
theorem pieces_ok (hW : W.Ok m) (h6 : tb.length = 6) (hT : ∀ e, Used m e → Covers (nth noTab tb e) m (cellOf e)) {ps rd} (hrd : rd ≤ 20)
    (hc : coverP 100 ps = true) (h : ∀ p ∈ ps, start' m tb rd p = true) : W.Fin m inp0 ⟨pos0 m, [], rd⟩ := by
  have : ∀ e, ∃ i R, Used m e → Follows (nth noTab tb e) m (cellOf e) (W.S e) (W.b e) i R := fun e => by
    by_cases he : Used m e
    · obtain ⟨i, R, h⟩ := hT e he (W.S e) (hW.ok e he) (hW.base e he) (W.b e); exact ⟨i, R, fun _ => h⟩
    · exact ⟨0, fun _ _ => True, fun h => absurd h he⟩
  have ⟨i, this⟩ := Classical.axiomOfChoice this
  have ⟨R, hF⟩ := Classical.axiomOfChoice this
  have hu : PosU m (pos0 m) := by
    unfold pos0
    cases g : m.testBit 1 with
    | true => exact ⟨by decide, g⟩
    | false => exact ⟨.inr ⟨rfl, g⟩, by decide⟩
  obtain ⟨p, h1, h2⟩ := coverP_ok hW (s := ⟨pos0 m, [], rd⟩) hu hc
  exact start_ok hW h6 hF hrd (h p h1) h2

end Aheui
