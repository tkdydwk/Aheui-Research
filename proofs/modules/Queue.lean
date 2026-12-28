import Machine
/-! # 수 하나에 담은 큐와 명령 -/
namespace Aheui

def Elt.code : Elt → Nat
  | .con c => 2 * (c % 524288).toNat
  | .fr i => 2 * i + 1
/-- 탐색 중의 상수는 작다 (탐색 함수가 확인한다) -/
def Elt.Small : Elt → Prop
  | .con c => -4096 ≤ c ∧ c ≤ 4096
  | .fr i => i < 524288

theorem code_lt {a : Elt} (h : a.Small) : a.code < 1048576 := by
  cases a with
  | con c => show 2 * (c % 524288).toNat < _; omega
  | fr i => have : i < 524288 := h; show 2 * i + 1 < _; omega
theorem code_inj {a b : Elt} (ha : a.Small) (hb : b.Small) (h : a.code = b.code) : a = b := by
  cases a with
  | con c =>
    cases b with
    | con d =>
      have h1 : -4096 ≤ c ∧ c ≤ 4096 := ha
      have h2 : -4096 ≤ d ∧ d ≤ 4096 := hb
      have : 2 * (c % 524288).toNat = 2 * (d % 524288).toNat := h
      congr 1; omega
    | fr j => have : 2 * (c % 524288).toNat = 2 * j + 1 := h; omega
  | fr i =>
    cases b with
    | con d => have : 2 * i + 1 = 2 * (d % 524288).toNat := h; omega
    | fr j => have : 2 * i + 1 = 2 * j + 1 := h; congr 1; omega
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩
theorem z_iff {a : Nat} : z a = true ↔ a = 0 := beq_iff
theorem odd_con (c : Int) : odd (Elt.con c).code = false := by
  have : (2 * (c % 524288).toNat) % 2 = 0 := by omega
  show Nat.beq ((2 * (c % 524288).toNat) % 2) 1 = false
  rw [this]; rfl
theorem odd_fr (i : Nat) : odd (Elt.fr i).code = true := by
  have : (2 * i + 1) % 2 = 1 := by omega
  show Nat.beq ((2 * i + 1) % 2) 1 = true
  rw [this]; rfl
theorem z_con {c : Int} (h : (Elt.con c).Small) : z (Elt.con c).code = decide (c = 0) := by
  have h : -4096 ≤ c ∧ c ≤ 4096 := h
  rw [Bool.eq_iff_iff, z_iff, decide_eq_true_iff]
  show 2 * (c % 524288).toNat = 0 ↔ c = 0
  omega

def pack : List Elt → Nat
  | [] => 0
  | a :: l => a.code + 1048576 * pack l

theorem cut_pack {a l} (h : a.Small) : cut (pack (a :: l)) = a.code := by
  have := code_lt h; show (a.code + 1048576 * pack l) % 1048576 = _; omega
theorem shr_add (q i : Nat) : shr q (i+1) = shr (q / 1048576) i := by
  show q >>> (20 * (i+1)) = (q / 1048576) >>> (20 * i)
  rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow q 20]
theorem shr_zero (q : Nat) : shr q 0 = q := rfl
theorem pack_div {a l} (h : a.Small) : pack (a :: l) / 1048576 = pack l := by
  have := code_lt h; show (a.code + 1048576 * pack l) / 1048576 = _; omega
theorem shr_pack : ∀ (l : List Elt) (i : Nat), (∀ x ∈ l, x.Small) → shr (pack l) i = pack (l.drop i) := by
  intro l i; induction i generalizing l with
  | zero => intro _; rfl
  | succ i ih =>
    intro h
    rw [shr_add]
    cases l with
    | nil => rw [show pack [] / 1048576 = pack [] from rfl, ih _ h]; simp
    | cons a t => rw [pack_div (h a (List.mem_cons_self ..)), ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl
theorem snoc_add (q n v a : Nat) : snoc (a + 1048576 * q) (n+1) v = a + 1048576 * snoc q n v := by
  show (a + 1048576 * q) + v <<< (20 * (n+1)) = a + 1048576 * (q + v <<< (20 * n))
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add, Nat.mul_add, Nat.add_assoc]
  congr 2
  rw [← Nat.mul_assoc, Nat.mul_comm]
theorem snoc_pack (v : Elt) : ∀ l : List Elt, snoc (pack l) l.length v.code = pack (l ++ [v]) := by
  intro l; induction l with
  | nil => show 0 + v.code <<< (20 * 0) = v.code + 1048576 * 0; simp
  | cons a t ih => show snoc (a.code + 1048576 * pack t) (t.length + 1) v.code = a.code + 1048576 * pack (t ++ [v]); rw [snoc_add, ih]
theorem el_pack {l : List Elt} (h : ∀ x ∈ l, x.Small) (i : Nat) : el (pack l) i = match l.drop i with | [] => 0 | a :: _ => a.code := by
  unfold el; rw [shr_pack l i h]
  cases e : l.drop i with
  | nil => rfl
  | cons a t => exact cut_pack (h a (List.mem_of_mem_drop (i := i) (by rw [e]; exact List.mem_cons_self ..)))
theorem pack_inj : ∀ {l l' : List Elt}, (∀ x ∈ l, x.Small) → (∀ x ∈ l', x.Small) → pack (l ++ [.fr 0]) = pack (l' ++ [.fr 0]) → l = l' := by
  have pos : ∀ l : List Elt, 1 ≤ pack (l ++ [.fr 0]) := by
    intro l; induction l with
    | nil => exact Nat.le_refl 1
    | cons a t ih => show 1 ≤ a.code + 1048576 * pack (t ++ [.fr 0]); omega
  intro l; induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons b t => have := pos t; have h : 1 + 1048576 * 0 = b.code + 1048576 * pack (t ++ [.fr 0]) := h; omega
  | cons a t ih =>
    intro l' ha hb h
    cases l' with
    | nil => have := pos t; have h : a.code + 1048576 * pack (t ++ [.fr 0]) = 1 + 1048576 * 0 := h; omega
    | cons b u =>
      have h : a.code + 1048576 * pack (t ++ [.fr 0]) = b.code + 1048576 * pack (u ++ [.fr 0]) := h
      have sa := ha a (List.mem_cons_self ..)
      have sb := hb b (List.mem_cons_self ..)
      have l1 := code_lt sa; have l2 := code_lt sb
      rw [code_inj sa sb (by omega), ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by omega)]
theorem pack_zero : ∀ {l : List Elt}, (∀ x ∈ l, x.Small) → pack l = 0 → l = List.replicate l.length (.con 0) := by
  intro l; induction l with
  | nil => intro _ _; rfl
  | cons a t ih =>
    intro h e
    have e : a.code + 1048576 * pack t = 0 := e
    have sa := h a (List.mem_cons_self ..)
    have := code_inj sa (show (Elt.con 0).Small by constructor <;> decide) (by show a.code = 0; omega)
    rw [this]
    show _ = _ :: List.replicate t.length _
    rw [← ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega)]

/-- 큐 l 을 수 Q, 길이 n 으로 적었고 맨 앞이 a 이며 적어도 m 벌이다 -/
structure Enc (l : List Elt) (Q n m : Nat) (a : Elt) : Prop where
  q : Q = pack l
  n : n = l.length
  sm : ∀ x ∈ l, x.Small
  lift : Lift (z Q) a m l
  pos : l ≠ [] → 1 ≤ m

/-- 맨 앞이 a 인 큐라면 모두 같은 쪽으로 움직이고 사본이 m 벌에서 m' 벌이 된다 -/
def LiftOp (zz : Bool) (a : Elt) (c : Nat) (f : Bool) (m m' : Nat) : Prop :=
  ∀ σ k l rd, Lift zz a (m + k) l → Calm zz a c l ∧ ∃ l' rd', aop σ c l rd = some (l', rd', f) ∧ Lift zz a (m' + k) l'

abbrev Kont := Nat → Nat → Nat → Nat → Nat → Bool → Bool

def Cont (k : Kont) (c Q m ep : Nat) (a : Elt) (q' : List Elt) (rd' : Nat) (f : Bool) : Prop :=
  ∃ Q' n' m' ep' a', k Q' n' m' rd' ep' f = true ∧ Enc q' Q' n' m' a' ∧ (ep < ep' ∨ (ep' = ep ∧ z Q' = z Q ∧ a' = a ∧ LiftOp (z Q) a c f m m'))

theorem front2_ok {l Q n m a} (h : Enc l Q n m a) (e : front2 Q m = true) : Bad l := by
  unfold front2 at e
  simp only [frc_eq] at e
  cases l with
  | nil => rw [h.q] at e; cases e
  | cons x t =>
    have sx := h.sm x (List.mem_cons_self ..)
    rw [h.q, cut_pack sx, el_pack h.sm] at e
    cases x with
    | con c => rw [odd_con] at e; cases e
    | fr i =>
      rw [odd_fr] at e
      obtain ⟨t', ht, hz⟩ := h.lift
      have hm := h.pos (by simp)
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have ha : a = .fr i := by rw [List.replicate_succ] at ht; exact (List.cons.inj ht).1.symm
      subst ha
      rw [ht, List.drop_left' (by simp)] at e
      cases t' with
      | nil => cases e
      | cons y u =>
        cases y with
        | con c => simp only [odd_con] at e; cases e
        | fr j =>
          simp only [odd_fr] at e
          refine .inl ⟨i, j, m, u, ht, fun hij => ?_⟩
          subst hij
          rw [Nat.beq_refl] at e; cases e

theorem last3_ok {l Q n m a} (h : Enc l Q n m a) (e : last3 Q n = true) : Bad l := by
  unfold last3 at e
  simp only [frc_eq] at e
  cases hn : Nat.ble 3 n with
  | false => rw [hn] at e; cases e
  | true =>
    rw [hn] at e
    have hn := Nat.le_of_ble_eq_true hn
    have hsm : ∀ x ∈ l.drop (n - 3), x.Small := fun x hx => h.sm x (List.mem_of_mem_drop hx)
    have e1 : shr Q (Nat.sub n 3) = pack (l.drop (n - 3)) := by rw [h.q]; exact shr_pack _ _ h.sm
    rw [e1] at e
    have hl : (l.drop (n - 3)).length = 3 := by rw [List.length_drop, ← h.n]; omega
    have hl2 := List.take_append_drop (n - 3) l
    generalize l.drop (n - 3) = u at *
    match u, hl with
    | [x, y, w], _ =>
      have sx := hsm x (by simp)
      have sy := hsm y (by simp)
      have sw := hsm w (by simp)
      have o1 : odd (pack [x, y, w]) = odd x.code := by
        show Nat.beq ((x.code + 1048576 * _) % 2) 1 = Nat.beq (x.code % 2) 1
        congr 1; omega
      have o2 : shr (pack [x, y, w]) 2 = w.code := by rw [shr_pack _ _ hsm]; rfl
      rw [o1, el_pack hsm, o2, cut_pack sx] at e
      cases x with
      | con c => rw [odd_con] at e; cases e
      | fr i => cases y with
        | con c => simp only [odd_fr, List.drop, odd_con] at e; cases e
        | fr j => cases w with
          | con c => simp only [odd_fr, List.drop, odd_con] at e; cases e
          | fr k =>
            simp only [odd_fr, List.drop] at e
            refine .inr ⟨l.take (n - 3), i, j, k, hl2.symm, fun hh => ?_, fun hh => ?_⟩
            · subst hh; rw [Nat.beq_refl] at e; cases e
            · subst hh; rw [Nat.beq_refl] at e; cases h1 : Nat.beq (Elt.fr i).code (Elt.fr j).code <;> rw [h1] at e <;> cases e

theorem post_ok {k : Kont} {l Q n m rd ep f a} (h : Enc l Q n m a) (e : post k Q n m rd ep f = true) : Bad l ∨ k Q n m rd ep f = true := by
  unfold post at e
  simp only [frc_eq] at e
  cases h1 : front2 Q m with
  | true => exact .inl (front2_ok h h1)
  | false =>
    rw [h1] at e
    cases h2 : last3 Q n with
    | true => exact .inl (last3_ok h h2)
    | false => rw [h2] at e; exact .inr e

/-- 맨 앞이 바뀌면 새로 센다 -/
theorem enc_fresh {l n} (hs : ∀ x ∈ l, x.Small) (hn : n = l.length) (hl : l ≠ []) : ∃ a, Enc l (pack l) n (nif (z (pack l)) n 1) a := by
  cases h : z (pack l) with
  | true =>
    refine ⟨.con 0, rfl, hn, hs, ?_, fun _ => ?_⟩
    · rw [h]; exact ⟨[], by rw [List.append_nil]; subst hn; exact pack_zero hs (z_iff.1 h), fun _ => ⟨rfl, rfl⟩⟩
    · subst hn; exact List.length_pos_iff.2 hl
  | false =>
    cases l with
    | nil => exact absurd rfl hl
    | cons a t => exact ⟨a, rfl, hn, hs, by rw [h]; exact ⟨t, rfl, fun h => by cases h⟩, fun _ => Nat.le_refl _⟩

theorem fresh_ok {k : Kont} {l Q n rd ep f c Q0 m0 a0} (hQ : Q = pack l) (hs : ∀ x ∈ l, x.Small) (hn : n = l.length) (hl : l ≠ [])
    (e : fresh k Q n rd ep f = true) : Bad l ∨ Cont k c Q0 m0 ep a0 l rd f := by
  unfold fresh at e
  rw [frc_eq] at e
  subst hQ
  obtain ⟨a, ha⟩ := enc_fresh hs hn hl
  rcases post_ok ha e with h | h
  · exact .inl h
  · exact .inr ⟨_, _, _, _, a, h, ha, .inl (Nat.lt_succ_self _)⟩

theorem inp0_code (i : Nat) : (inp0 i).code = rdc i := by
  unfold inp0 rdc
  by_cases h : i = 0
  · subst h; rfl
  · rw [if_neg h]
    have h1 : z i = false := by cases e : z i with | false => rfl | true => exact absurd (z_iff.1 e) h
    rw [h1]
    by_cases h2 : i % 4 = 1
    · rw [if_pos h2]
      have : Nat.beq (Nat.mod i 4) 1 = true := beq_iff.2 h2
      rw [this]; rfl
    · rw [if_neg h2]
      have : Nat.beq (Nat.mod i 4) 1 = false := by cases e : Nat.beq (Nat.mod i 4) 1 with | false => rfl | true => exact absurd (beq_iff.1 e) h2
      rw [this]; rfl
theorem inp0_small {i : Nat} (h : i ≤ 20) : (inp0 i).Small := by
  unfold inp0
  split
  · constructor <;> decide
  · split
    · constructor <;> decide
    · show i < 524288; omega

theorem pack_snoc0 : ∀ l : List Elt, pack (l ++ [.con 0]) = pack l := by
  intro l; induction l with
  | nil => rfl
  | cons a t ih => show a.code + 1048576 * pack (t ++ [.con 0]) = _; rw [ih]; rfl

theorem dup_zero (x p : Nat) : x + 1048576 * (x + 1048576 * p) = 0 ↔ x + 1048576 * p = 0 := by
  constructor
  · intro h; have := Nat.eq_zero_of_add_eq_zero_left h; exact (Nat.mul_eq_zero.1 this).resolve_left (by decide)
  · intro h; rw [h, Nat.eq_zero_of_add_eq_zero_right h]
theorem pack_fr_ne (i : Nat) (l : List Elt) : pack (.fr i :: l) ≠ 0 := by
  show 2 * i + 1 + 1048576 * pack l ≠ 0
  omega
theorem pack_rep0 (n : Nat) : pack (List.replicate n (.con 0)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; unfold pack; rw [ih]; rfl
/-- 커널이 큰 수를 펼치지 않도록 조건 T 를 변수로 둔다 -/
theorem takc_ok {T : Nat → Bool} {k : Kont} {r n' a b rd ep} (e : takc T k r n' a b rd ep = true) :
    T (mns a b) = true ∧ fresh k (snoc r (Nat.pred n') (mns a b)) n' rd ep true = true := by
  unfold takc at e
  rw [frc_eq] at e
  cases h : T (mns a b) with
  | false => rw [h] at e; cases e
  | true => rw [h] at e; exact ⟨rfl, e⟩
theorem sub_code (c d : Int) : mns (Elt.con c).code (Elt.con d).code = (Elt.con (d - c)).code := by
  unfold mns
  have key : ∀ x y : Nat, Nat.mod (Nat.sub (Nat.add x 1048576) y) 1048576 = (x + 1048576 - y) % 1048576 := fun x y => rfl
  rw [key]
  show (2 * (d % 524288).toNat + 1048576 - 2 * (c % 524288).toNat) % 1048576 = 2 * ((d - c) % 524288).toNat
  omega
theorem small_code {c d : Int} (hc : -4096 ≤ c ∧ c ≤ 4096) (hd : -4096 ≤ d ∧ d ≤ 4096)
    (h : tiny (Elt.con (d - c)).code = true) : (Elt.con (d - c)).Small := by
  have key : ∀ x : Nat, Nat.mod (Nat.add x 8192) 1048576 = (x + 8192) % 1048576 := fun x => rfl
  unfold tiny at h
  have h := Nat.le_of_ble_eq_true h
  rw [key] at h
  have h : (2 * ((d - c) % 524288).toNat + 8192) % 1048576 ≤ 16384 := h
  constructor <;> omega

theorem ble_false {a b : Nat} (h : Nat.ble a b = false) : b < a := Nat.lt_of_not_le fun g => by rw [Nat.ble_eq_true_of_le g] at h; cases h
theorem rep_snoc (a : Elt) (k : Nat) (t : List Elt) : List.replicate (k+1) a ++ t = a :: (List.replicate k a ++ t) := rfl

theorem zero_snoc (a : Elt) (k : Nat) : List.replicate k a ++ [a] = List.replicate (k+1) a := by rw [List.replicate_succ']

/-- 맨 앞의 세 벌 이상에서 두 벌을 빼면 0 이 뒤로 간다 -/
theorem aop_pair (σ : Nat → Elt) (a : Elt) (j : Nat) (t : List Elt) (rd : Nat) :
    aop σ 2 (List.replicate (j+3) a ++ t) rd = some (List.replicate (j+1) a ++ (t ++ [.con 0]), rd, true) := by
  have e : List.replicate (j+3) a ++ t = a :: a :: (a :: (List.replicate j a ++ t)) := rfl
  have e2 : List.replicate (j+1) a ++ (t ++ [.con 0]) = (a :: (List.replicate j a ++ t)) ++ [.con 0] := by
    rw [List.replicate_succ]; simp
  rw [e, e2]
  cases a with
  | con c => simp [aop, wrap_zero]
  | fr i => simp [aop]

theorem pair_ok {k : Kont} {r : List Elt} {Q n m rd ep a} (hs : ∀ x ∈ a :: a :: r, x.Small) (hQ : Q = pack (a :: a :: r)) (hn : n = (a :: a :: r).length)
    (hl : Lift (z Q) a m (a :: a :: r)) (hzQ : z Q = false) (hm : 3 ≤ m) (e : post k (pack r) (Nat.pred n) (Nat.sub m 2) rd ep true = true) :
    Bad (r ++ [.con 0]) ∨ Cont k 2 Q m ep a (r ++ [.con 0]) rd true := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
  obtain ⟨t, ht, _⟩ := hl
  have hr : r = List.replicate (j+1) a ++ t := (List.cons.inj (List.cons.inj ht).2).2
  have sr : ∀ y ∈ r ++ [.con 0], y.Small := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact hs y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    · rw [List.mem_singleton.1 hy]; constructor <;> decide
  have hz : z (pack r) = false := by
    cases g : z (pack r) with
    | false => rfl
    | true =>
      have g := z_iff.1 g
      have : a.code = 0 := by rw [hr] at g; have : a.code + 1048576 * pack (List.replicate j a ++ t) = 0 := g; omega
      have : z Q = true := z_iff.2 (by rw [hQ]; show a.code + 1048576 * (a.code + 1048576 * pack r) = 0; rw [g, this])
      rw [hzQ] at this; cases this
  have he : Enc (r ++ [.con 0]) (pack r) (Nat.pred n) (Nat.sub (j+3) 2) a :=
    ⟨(pack_snoc0 r).symm, by rw [hn]; simp, sr, by rw [hz]; exact ⟨t ++ [.con 0], by rw [hr, List.append_assoc]; rfl, fun h => by cases h⟩, fun _ => by show 1 ≤ j + 1; omega⟩
  rcases post_ok he e with g | g
  · exact .inl g
  · refine .inr ⟨_, _, _, _, a, g, he, .inr ⟨rfl, hz.trans hzQ.symm, rfl, ?_⟩⟩
    rw [hzQ]
    rintro σ k l rd ⟨t', hl', hz'⟩
    refine ⟨⟨_, ⟨t', hl', hz'⟩, by omega, fun _ => by omega, fun _ => .inl (by omega)⟩, ?_⟩
    refine ⟨_, rd, ?_, t' ++ [.con 0], rfl, fun h => by cases h⟩
    rw [hl', show j + 3 + k = (j + k) + 3 by omega, aop_pair]
    congr 2
    rw [show Nat.sub (j+3) 2 + k = (j + k) + 1 by show j + 1 + k = _; omega]

theorem oper0 {k : Kont} {q Q n m rd ep a} (h : Enc q Q n m a) (hq : q = [] → 0 = 1) (hr : rd ≤ 20) (e : oper k Q n m rd ep 0 = true) :
    aop inp0 0 q rd = none ∨ ∃ q' rd' f, aop inp0 0 q rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 0 Q m ep a q' rd' f) := by
  obtain ⟨hQ, hn, hs, hl, hp⟩ := h
  cases q with
  | nil => exact absurd (hq rfl) (by decide)
  | cons x r =>
    have sx := hs x (List.mem_cons_self ..)
    have sr : ∀ y ∈ r, y.Small := fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have e : (bif' (Nat.ble n 1) true (frc (cut Q) fun a => frc (shr Q 1) fun r =>
        bif' (bif' (odd a) (bif' (Nat.beq (cut r) a) false true) false) true
        (bif' (Nat.ble 2 m) (post k r (Nat.pred n) (Nat.pred m) rd ep (bif' (z a) false true)) (fresh k r (Nat.pred n) rd ep (bif' (z a) false true))))) = true := e
    have hz' : z Q = z (pack (x :: r)) := by rw [hQ]
    simp only [frc_eq] at e
    cases r with
    | nil => left; cases x <;> simp [aop]
    | cons y u =>
      have h1 : Nat.ble n 1 = false := by cases g : Nat.ble n 1 with | false => rfl | true => have := Nat.le_of_ble_eq_true g; simp at hn; omega
      have h2 : cut Q = x.code := by rw [hQ]; exact cut_pack sx
      have h3 : shr Q 1 = pack (y :: u) := by rw [hQ]; exact shr_pack _ 1 hs
      have h4 : cut (pack (y :: u)) = y.code := cut_pack (sr y (List.mem_cons_self ..))
      rw [h1, h2, h3, h4] at e
      -- 버리고 나아간다
      have go : ∀ f, aop inp0 0 (x :: y :: u) rd = some (y :: u, rd, f) → (∀ σ v rd, v ≠ [] → (∀ i, x = .fr i → v.head? = some (.fr i)) → aop σ 0 (x :: v) rd = some (v, rd, f)) →
          (∀ i, x = .fr i → y = .fr i) →
          (bif' (Nat.ble 2 m) (post k (pack (y :: u)) (Nat.pred n) (Nat.pred m) rd ep f) (fresh k (pack (y :: u)) (Nat.pred n) rd ep f)) = true →
          ∃ q' rd' f, aop inp0 0 (x :: y :: u) rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 0 Q m ep a q' rd' f) := by
        intro f hf hlift hfr e
        refine ⟨_, _, f, hf, hr, by simp, ?_⟩
        have hn' : Nat.pred n = (y :: u).length := by rw [hn]; rfl
        cases h5 : Nat.ble 2 m with
        | false => rw [h5] at e; exact fresh_ok rfl sr hn' (by simp) e
        | true =>
          rw [h5] at e
          have h5 := Nat.le_of_ble_eq_true h5
          obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
          obtain ⟨t, ht, hz⟩ := hl
          have hxa : x = a := (List.cons.inj ht).1
          have hu : y :: u = List.replicate (m+1) a ++ t := (List.cons.inj ht).2
          -- 맨 앞이 0 뿐인지는 그대로다
          have hzz : z (pack (y :: u)) = z Q := by
            cases g : z Q with
            | true =>
              obtain ⟨g1, g2⟩ := hz g
              subst g1; subst g2
              have := z_iff.1 g
              rw [hQ] at this
              have : x.code + 1048576 * pack (y :: u) = 0 := this
              exact z_iff.2 (by omega)
            | false =>
              cases g' : z (pack (y :: u)) with
              | false => rfl
              | true =>
                exfalso
                have g' := z_iff.1 g'
                have e1 : y.code + 1048576 * pack u = 0 := g'
                have : y = a := (List.cons.inj hu).1
                have : z Q = true := z_iff.2 (by rw [hQ]; show x.code + 1048576 * pack (y :: u) = 0; rw [g', hxa, ← this]; omega)
                rw [g] at this; cases this
          have he : Enc (y :: u) (pack (y :: u)) (Nat.pred n) (Nat.pred (m+2)) a :=
            ⟨rfl, hn', sr, by rw [hzz]; exact ⟨t, hu, hz⟩, fun _ => by show 1 ≤ m + 1; omega⟩
          rcases post_ok he e with g | g
          · exact .inl g
          · refine .inr ⟨_, _, _, _, a, g, he, .inr ⟨rfl, hzz, rfl, ?_⟩⟩
            rintro σ k l rd ⟨t', hl', hz'⟩
            refine ⟨⟨_, ⟨t', hl', hz'⟩, by omega, fun _ => by omega, fun h => absurd h (by decide)⟩, ?_⟩
            refine ⟨List.replicate (m + 1 + k) a ++ t', rd, ?_, t', rfl, hz'⟩
            subst hl'
            rw [show m + 2 + k = (m + 1 + k) + 1 by omega, rep_snoc, ← hxa]
            refine hlift _ _ _ (by rw [show m + 1 + k = (m + k) + 1 by omega]; exact List.cons_ne_nil _ _) fun i hi => ?_
            rw [show m + 1 + k = (m + k) + 1 by omega, rep_snoc, hi]; rfl
      cases x with
      | con c =>
        rw [odd_con] at e
        right
        have hf : (bif' (z (Elt.con c).code) false true) = decide (c ≠ 0) := by rw [z_con sx]; by_cases g : c = 0 <;> simp [g]
        refine go (decide (c ≠ 0)) (by simp [aop]) (fun σ v rd hv _ => by simp [aop, hv]) (fun i hi => by cases hi) ?_
        rw [← hf]; exact e
      | fr i =>
        rw [odd_fr] at e
        cases g : Nat.beq y.code (Elt.fr i).code with
        | false =>
          left
          have : y ≠ .fr i := fun hh => by rw [hh, Nat.beq_refl] at g; cases g
          simp [aop, this]
        | true =>
          rw [g] at e
          have hy := code_inj (sr y (List.mem_cons_self ..)) sx (beq_iff.1 g)
          right
          have hf : (bif' (z (Elt.fr i).code) false true) = true := by
            have : z (Elt.fr i).code = false := by cases g : z (Elt.fr i).code with | false => rfl | true => have := z_iff.1 g; have : 2 * i + 1 = 0 := this; omega
            rw [this]
          refine go true (by simp [aop, hy]) (fun σ v rd _ hv => by simp [aop, hv i rfl]) (fun j hj => by cases hj; exact hy) ?_
          rw [← hf]; exact e

theorem oper1 {k : Kont} {q Q n m rd ep a} (h : Enc q Q n m a) (_ : q = [] → 1 = 1) (hr : rd ≤ 20) (e : oper k Q n m rd ep 1 = true) :
    aop inp0 1 q rd = none ∨ ∃ q' rd' f, aop inp0 1 q rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 1 Q m ep a q' rd' f) := by
  obtain ⟨hQ, hn, hs, hl, hp⟩ := h
  right
  have e : (bif' (Nat.ble rd 19) (bif' (z Q) (post k (snoc Q n (rdc rd)) (Nat.succ n) 1 (Nat.succ rd) (Nat.succ ep) true)
      (post k (snoc Q n (rdc rd)) (Nat.succ n) m (Nat.succ rd) ep true)) false) = true := e
  cases h1 : Nat.ble rd 19 with
  | false => rw [h1] at e; cases e
  | true =>
    rw [h1] at e
    have h1 := Nat.le_of_ble_eq_true h1
    refine ⟨_, _, _, rfl, by omega, by simp, ?_⟩
    have h2 : snoc Q n (rdc rd) = pack (q ++ [inp0 rd]) := by rw [hQ, hn, ← inp0_code]; exact snoc_pack _ _
    have sm' : ∀ x ∈ q ++ [inp0 rd], x.Small := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · rw [List.mem_singleton.1 hx]; exact inp0_small hr
    have hn' : Nat.succ n = (q ++ [inp0 rd]).length := by rw [hn]; simp
    have nz : z (pack (q ++ [inp0 rd])) = false := by
      cases g : z (pack (q ++ [inp0 rd])) with
      | false => rfl
      | true =>
        exfalso
        have := pack_zero sm' (z_iff.1 g)
        have : inp0 rd = .con 0 := List.eq_of_mem_replicate (n := (q ++ [inp0 rd]).length) (by rw [← this]; simp)
        unfold inp0 at this
        split at this
        · cases this
        · split at this <;> cases this
    rw [h2] at e
    cases h3 : z Q with
    | true =>
      rw [h3] at e
      have he : ∃ a, Enc (q ++ [inp0 rd]) (pack (q ++ [inp0 rd])) (Nat.succ n) 1 a := by
        have := enc_fresh sm' hn' (by simp); rw [nz] at this; exact this
      obtain ⟨a', he⟩ := he
      rcases post_ok he e with g | g
      · exact .inl g
      · exact .inr ⟨_, _, _, _, a', g, he, .inl (Nat.lt_succ_self _)⟩
    | false =>
      rw [h3] at e
      obtain ⟨t, ht, hz⟩ := hl
      have qn : q ≠ [] := fun g => by rw [hQ, g] at h3; cases h3
      have he : Enc (q ++ [inp0 rd]) (pack (q ++ [inp0 rd])) (Nat.succ n) m a :=
        ⟨rfl, hn', sm', by rw [nz]; exact ⟨t ++ [inp0 rd], by rw [ht]; simp, fun h => by cases h⟩, fun _ => hp qn⟩
      rcases post_ok he e with g | g
      · exact .inl g
      · refine .inr ⟨_, _, _, _, a, g, he, .inr ⟨rfl, nz.trans h3.symm, rfl, ?_⟩⟩
        rintro σ k l rd ⟨t', hl', hz'⟩
        refine ⟨⟨_, ⟨t', hl', hz'⟩, by have := hp qn; omega, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
        rw [h3]
        exact ⟨_, _, rfl, t' ++ [σ rd], by rw [hl']; simp, fun h => by cases h⟩

theorem tak1 {k : Kont} {Q n m rd ep a} {x : Elt} (h : Enc ([x]) Q n m a) (hr : rd ≤ 20) (e : tak k Q n m rd ep = true) :
    aop inp0 2 ([x]) rd = none ∨ ∃ q' rd' f, aop inp0 2 ([x]) rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 2 Q m ep a q' rd' f) := by
  obtain ⟨hQ, hn, hs, hl, hp⟩ := h
  unfold tak at e
  rw [frc_eq, frc_eq, frc_eq, frc_eq] at e
  right
  have hn1 : n = 1 := hn
  rw [show Nat.ble n 1 = true by rw [hn1]; rfl] at e
  refine ⟨[x], rd, false, rfl, hr, by simp, ?_⟩
  have he : Enc [x] Q n m a := ⟨hQ, hn, hs, hl, hp⟩
  rcases post_ok he e with g | g
  · exact .inl g
  · exact .inr ⟨_, _, _, _, a, g, he, .inl (Nat.lt_succ_self _)⟩

theorem tak2 {k : Kont} {Q n m rd ep a} {x y : Elt} {r : List Elt} (h : Enc (x :: y :: r) Q n m a) (hr : rd ≤ 20) (e : tak k Q n m rd ep = true) :
    aop inp0 2 (x :: y :: r) rd = none ∨ ∃ q' rd' f, aop inp0 2 (x :: y :: r) rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 2 Q m ep a q' rd' f) := by
  obtain ⟨hQ, hn, hs, hl, hp⟩ := h
  unfold tak at e
  rw [frc_eq, frc_eq, frc_eq, frc_eq] at e
  have sx := hs x (by simp)
  have sy := hs y (by simp)
  have sr : ∀ u ∈ r, u.Small := fun u hu => hs u (by simp [hu])
  have hn2 : n = r.length + 2 := by rw [hn]; rfl
  have h1 : Nat.ble n 1 = false := by cases g : Nat.ble n 1 with | false => rfl | true => have := Nat.le_of_ble_eq_true g; omega
  have h2 : cut Q = x.code := by rw [hQ]; exact cut_pack sx
  have h3 : el Q 1 = y.code := by rw [hQ, el_pack hs]; rfl
  have h4 : shr Q 2 = pack r := by rw [hQ]; exact shr_pack _ 2 hs
  have h5 : ∀ v : Elt, snoc (pack r) (Nat.pred (Nat.pred n)) v.code = pack (r ++ [v]) := fun v => by rw [hn2]; exact snoc_pack v r
  rw [h1, h2, h3, h4] at e
  have hn' : ∀ v : Elt, Nat.pred n = (r ++ [v]).length := fun v => by rw [hn2]; simp
  have ss : ∀ v : Elt, v.Small → ∀ u ∈ r ++ [v], u.Small := fun v hv u hu => by
    rcases List.mem_append.1 hu with hu | hu
    · exact sr u hu
    · rw [List.mem_singleton.1 hu]; exact hv
  have s0 : (Elt.con 0).Small := by constructor <;> decide
  -- 맨 앞이 세 벌 이상이면 둘은 같다
  have same : 3 ≤ m → x = a ∧ y = a := fun hm => by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 3 := ⟨m - 3, by omega⟩
    obtain ⟨t, ht, _⟩ := hl
    exact ⟨(List.cons.inj ht).1, (List.cons.inj (List.cons.inj ht).2).1⟩
  cases x with
  | fr i =>
    cases y with
    | con c =>
      right
      rw [odd_fr, odd_con] at e
      have e : fresh k (snoc (pack r) (Nat.pred (Nat.pred n)) (Elt.fr i).code) (Nat.pred n) rd ep true = true := e
      rw [h5] at e
      exact ⟨_, _, _, rfl, hr, by simp, fresh_ok rfl (ss _ sx) (hn' _) (by simp) e⟩
    | fr j =>
      rw [odd_fr, odd_fr] at e
      by_cases g : i = j ∧ r.head? = some (.fr i)
      · obtain ⟨g1, g2⟩ := g
        subst g1
        right
        have ha : aop inp0 2 (.fr i :: .fr i :: r) rd = some (r ++ [.con 0], rd, true) := by simp [aop, g2]
        refine ⟨_, _, _, ha, hr, by simp, ?_⟩
        obtain ⟨u, hu⟩ : ∃ u, r = .fr i :: u := by
          cases r with
          | nil => cases g2
          | cons b u => exact ⟨u, by rw [Option.some.inj g2]⟩
        have c1 : cut (pack r) = (Elt.fr i).code := by rw [hu]; exact cut_pack sx
        have c2 : Nat.ble 3 n = true := Nat.ble_eq_true_of_le (by rw [hn2, hu]; simp)
        rw [Nat.beq_refl, c1, c2, Nat.beq_refl] at e
        cases h6 : Nat.ble 3 m with
        | false =>
          rw [h6] at e
          have e : fresh k (pack r) (Nat.pred n) rd ep true = true := e
          rw [← pack_snoc0] at e
          exact fresh_ok rfl (ss _ s0) (hn' _) (by simp) e
        | true =>
          rw [h6] at e
          have h6 := Nat.le_of_ble_eq_true h6
          obtain ⟨_, hy⟩ := same h6
          subst hy
          have hz : z Q = false := by
            cases g : z Q with
            | false => rfl
            | true => exact absurd (by rw [← hQ]; exact z_iff.1 g) (pack_fr_ne i _)
          exact pair_ok hs hQ hn hl hz h6 e
      · left
        simp only [aop]; rw [if_neg g]
  | con c =>
    cases y with
    | fr j =>
      right
      rw [odd_fr, odd_con] at e
      have e : fresh k (snoc (pack r) (Nat.pred (Nat.pred n)) (Elt.fr j).code) (Nat.pred n) rd ep true = true := e
      rw [h5] at e
      exact ⟨_, _, _, rfl, hr, by simp, fresh_ok rfl (ss _ sy) (hn' _) (by simp) e⟩
    | con d =>
      right
      rw [odd_con, odd_con] at e
      have scx : -4096 ≤ c ∧ c ≤ 4096 := sx
      have scy : -4096 ≤ d ∧ d ≤ 4096 := sy
      refine ⟨r ++ [.con (d - c)], rd, true, by simp only [aop]; rw [wrap_id (by omega) (by omega)], hr, by simp, ?_⟩
      cases h6 : z Q with
      | true =>
        rw [h6] at e
        have h7 := pack_zero hs (by rw [← hQ]; exact z_iff.1 h6)
        have hxy : c = 0 ∧ d = 0 ∧ r = List.replicate r.length (.con 0) := by
          have : (Elt.con c :: .con d :: r) = .con 0 :: .con 0 :: List.replicate r.length (.con 0) := h7
          obtain ⟨g1, g2⟩ := List.cons.inj this
          obtain ⟨g2, g3⟩ := List.cons.inj g2
          cases g1; cases g2; exact ⟨rfl, rfl, g3⟩
        obtain ⟨rfl, rfl, hr0⟩ := hxy
        obtain ⟨t, ht, hz⟩ := hl
        obtain ⟨ha, rfl⟩ := hz h6
        subst ha
        have hm : m = r.length + 2 := by have := congrArg List.length ht; simp at this; omega
        have hr1 : r ++ [.con (0 - 0)] = List.replicate (r.length + 1) (.con 0) := by
          show r ++ [.con 0] = _
          rw [← zero_snoc, ← hr0]
        have pz := pack_rep0
        have he : Enc (r ++ [.con (0 - 0)]) 0 (Nat.pred n) (Nat.pred m) (.con 0) :=
          ⟨by rw [hr1, pz], hn' _, ss _ s0, ⟨[], by rw [hr1, hm]; simp, fun _ => ⟨rfl, rfl⟩⟩, fun _ => by rw [hm]; show 1 ≤ r.length + 1; omega⟩
        rcases post_ok he e with g | g
        · exact .inl g
        · refine .inr ⟨_, _, _, _, _, g, he, .inr ⟨rfl, h6.symm ▸ rfl, rfl, ?_⟩⟩
          rw [h6]
          rintro σ k l rd ⟨t', hl', hz'⟩
          refine ⟨⟨_, ⟨t', hl', hz'⟩, by omega, fun _ => by omega, fun _ => .inr ⟨rfl, by omega⟩⟩, ?_⟩
          obtain ⟨_, rfl⟩ := hz' rfl
          refine ⟨List.replicate (r.length + k) (.con 0) ++ [.con (0 - 0)], rd, ?_, [], ?_, fun _ => ⟨rfl, rfl⟩⟩
          · rw [hl', hm, List.append_nil, show r.length + 2 + k = (r.length + k) + 2 by omega]; rfl
          · show List.replicate (r.length + k) (Elt.con 0) ++ [.con 0] = _
            rw [zero_snoc, List.append_nil, hm]
            congr 1
            show r.length + k + 1 = r.length + 1 + k
            omega
      | false =>
        rw [h6] at e
        cases h7 : Nat.ble 3 m with
        | true =>
          rw [h7] at e
          have h7 := Nat.le_of_ble_eq_true h7
          obtain ⟨g1, g2⟩ := same h7
          rw [← g1] at g2; cases g2
          subst g1
          have := pair_ok hs hQ hn hl h6 h7 e
          rw [Int.sub_self]; rw [h6] at *; exact this
        | false =>
          rw [h7] at e
          obtain ⟨h8, e⟩ := takc_ok (show takc tiny k (pack r) (Nat.pred n) (Elt.con c).code (Elt.con d).code rd ep = true from e)
          rw [sub_code c d] at h8
          have sv := small_code scx scy h8
          have e : fresh k (snoc (pack r) (Nat.pred (Nat.pred n)) (mns (Elt.con c).code (Elt.con d).code)) (Nat.pred n) rd ep true = true := e
          rw [sub_code c d, h5] at e
          exact fresh_ok rfl (ss _ sv) (hn' _) (by simp) e

theorem oper2 {k : Kont} {q Q n m rd ep a} (h : Enc q Q n m a) (hq : q = [] → 2 = 1) (hr : rd ≤ 20) (e : oper k Q n m rd ep 2 = true) :
    aop inp0 2 q rd = none ∨ ∃ q' rd' f, aop inp0 2 q rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 2 Q m ep a q' rd' f) := by
  have e : tak k Q n m rd ep = true := e
  match q, h with
  | [], _ => exact absurd (hq rfl) (by decide)
  | [x], h => exact tak1 h hr e
  | x :: y :: r, h => exact tak2 h hr e

theorem oper3 {k : Kont} {q Q n m rd ep a} (h : Enc q Q n m a) (hq : q = [] → 3 = 1) (hr : rd ≤ 20) (e : oper k Q n m rd ep 3 = true) :
    aop inp0 3 q rd = none ∨ ∃ q' rd' f, aop inp0 3 q rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 3 Q m ep a q' rd' f) := by
  obtain ⟨hQ, hn, hs, hl, hp⟩ := h
  cases q with
  | nil => exact absurd (hq rfl) (by decide)
  | cons x r =>
    right
    have e : post k (Nat.add (Nat.shiftLeft Q 20) (cut Q)) (Nat.succ n) (Nat.succ m) rd ep true = true := e
    have sx := hs x (List.mem_cons_self ..)
    have h1 : Nat.add (Nat.shiftLeft Q 20) (cut Q) = pack (x :: x :: r) := by
      rw [hQ, cut_pack sx]
      show pack (x :: r) <<< 20 + x.code = x.code + 1048576 * pack (x :: r)
      rw [Nat.shiftLeft_eq]; omega
    rw [h1] at e
    refine ⟨_, _, _, rfl, hr, by simp, ?_⟩
    have hm := hp (by simp)
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t, ht, hz⟩ := hl
    have hxa : x = a := (List.cons.inj ht).1
    have hzz : z (pack (x :: x :: r)) = z Q := by
      rw [hQ, Bool.eq_iff_iff, z_iff, z_iff]
      exact dup_zero _ _
    have he : Enc (x :: x :: r) (pack (x :: x :: r)) (Nat.succ n) (Nat.succ (m+1)) a :=
      ⟨rfl, by rw [hn]; rfl, fun y hy => hs y (by rcases List.mem_cons.1 hy with rfl | hy; exact List.mem_cons_self ..; exact hy),
        by rw [hzz]; exact ⟨t, by rw [ht, hxa]; rfl, hz⟩, fun _ => by show 1 ≤ m + 2; omega⟩
    rcases post_ok he e with g | g
    · exact .inl g
    · refine .inr ⟨_, _, _, _, a, g, he, .inr ⟨rfl, hzz, rfl, ?_⟩⟩
      rintro σ k l rd ⟨t', hl', hz'⟩
      refine ⟨⟨_, ⟨t', hl', hz'⟩, by omega, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
      refine ⟨a :: l, rd, ?_, t', ?_, hz'⟩
      · rw [hl', show m + 1 + k = (m + k) + 1 by omega]; rfl
      · rw [hl', show Nat.succ (m+1) + k = (m + 1 + k) + 1 by omega]; rfl

theorem oper4 {k : Kont} {q Q n m rd ep a} (h : Enc q Q n m a) (hq : q = [] → 4 = 1) (hr : rd ≤ 20) (e : oper k Q n m rd ep 4 = true) :
    aop inp0 4 q rd = none ∨ ∃ q' rd' f, aop inp0 4 q rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k 4 Q m ep a q' rd' f) := by
  obtain ⟨hQ, hn, hs, hl, hp⟩ := h
  right
  have e : k Q n m rd ep true = true := e
  exact ⟨q, rd, true, rfl, hr, fun g => absurd (hq g) (by decide),
    .inr ⟨_, _, _, _, a, e, ⟨hQ, hn, hs, hl, hp⟩, .inr ⟨rfl, rfl, rfl, fun σ k l rd h => ⟨⟨_, h, by have := hp fun g => absurd (hq g) (by decide); omega, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, l, rd, rfl, h⟩⟩⟩⟩

/-- **명령 하나를 옳게 따라간다.** -/
theorem oper_ok {k : Kont} {q Q n m rd ep c a} (h : Enc q Q n m a) (hc : c < 5) (hq : q = [] → c = 1) (hr : rd ≤ 20) (e : oper k Q n m rd ep c = true) :
    aop inp0 c q rd = none ∨ ∃ q' rd' f, aop inp0 c q rd = some (q', rd', f) ∧ rd' ≤ 20 ∧ q' ≠ [] ∧ (Bad q' ∨ Cont k c Q m ep a q' rd' f) := by
  match c, hc with
  | 0, _ => exact oper0 h hq hr e
  | 1, _ => exact oper1 h hq hr e
  | 2, _ => exact oper2 h hq hr e
  | 3, _ => exact oper3 h hq hr e
  | 4, _ => exact oper4 h hq hr e

end Aheui
