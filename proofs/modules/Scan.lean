import Twice
import Rails
/-! # 배치를 훑는 함수
  빈 큐로 `밯` 에 온 순간부터, 가능한 모든 배치를 한꺼번에 따라간다. 상태는 다음과 같다.
  - `Z` 는 지금 가고 있는 줄의 가능한 모양(비트집합), `m` 은 그 줄에 있다고 아는 칸들.
  - `XA`, `XB` 는 가로와 세로에서 칸마다 그 칸을 지나는 줄의 가능한 모양. 줄을 바꿀 때만 고쳐 적는다.
  - `F` 는 칸마다 한 바이트로 모음을 적은 수. 0 은 모름, 2–9 는 정해진 모음, 16 이상은 정해지지 않은 모음이고 축마다 통과(1)인지 반사(2)인지 아는 대로 적는다.
  줄을 바꿀 때는 새 줄에 옛 줄의 다른 칸이 없다는 것을 쓴다(가로줄과 세로줄은 한 칸에서만 만난다).
  이 꼴은 커널이 빨리 계산하도록 고른 것이다. `lv2` 가 배치의 움직임이고, 빠지는 배치가 없다는 것이 `lv_ok` 이다. -/
namespace Aheui
noncomputable section

/-- 다음 글자는 줄 위의 글자이다 -/
theorem shape_nxt_mem {S : Shape} {f x y} (h : S.nxt f x = some y) : y ∈ S.E ∨ y ∈ S.O := by
  have am : ∀ {x z} {l : List Nat}, aft x l = some z → z ∈ l := by
    intro x z l; induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      intro h; unfold aft at h; split at h
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_head? h)
      · exact List.mem_cons_of_mem _ (ih h)
  have core : ∀ (E O : List Nat) (p : Bool), (if x ∈ E then (aft x E).or (if p then E.head? else O.head?) else (aft x O).or (if p then E.head? else O.head?)) = some y → y ∈ E ∨ y ∈ O := by
    intro E O p h
    have hd : (if p then E.head? else O.head?) = some y → y ∈ E ∨ y ∈ O := fun h => by
      cases p
      · exact .inr (List.mem_of_mem_head? h)
      · exact .inl (List.mem_of_mem_head? h)
    split at h
    · cases e : aft x E with
      | none => rw [e] at h; exact hd h
      | some z => rw [e] at h; cases h; exact .inl (am e)
    · cases e : aft x O with
      | none => rw [e] at h; exact hd h
      | some z => rw [e] at h; cases h; exact .inr (am e)
  cases f with
  | true => exact core S.E S.O S.pf h
  | false => have := core S.E.reverse S.O.reverse S.pb h; simpa using this
theorem rail_nxt_mem {J : Rail} {s f x y} (h : J.nxt s f x = some y) : y ∈ J.l.map Prod.fst := by
  have hz := shape_nxt_mem h
  unfold Rail.shape at hz
  cases s with
  | false => simpa using hz
  | true =>
    simp only [if_true] at hz
    rcases hz with hz | hz <;> obtain ⟨a, h1, h2⟩ := List.mem_map.1 hz <;> exact List.mem_map.2 ⟨a, (List.mem_filter.1 h1).1, h2⟩

/-- 줄 J 의 번호 i 가 표에 제대로 적혀 있다 -/
structure Rix (T : List (List Nat)) (N H : List Nat) (J : Rail) (i : Nat) : Prop where
  i0 : 64 ≤ i
  nx : ∀ s f x y, x ∈ J.l.map Prod.fst → J.nxt s f x = some y → (nth 0 (nth [] T (10 * s.toNat + 5 * f.toNat + x)) y).testBit i = true
  no : ∀ y, y < 5 → y ∉ J.l.map Prod.fst → (nth 0 N y).testBit i = true
  has : ∀ x, x ∈ J.l.map Prod.fst → (nth 0 H x).testBit i = true

theorem nth_getD : ∀ (l : List Nat) i, nth 0 l i = l.getD i 0 := by
  intro l; induction l with
  | nil => intro i; rfl
  | cons a l ih => intro i; cases i with
    | zero => rfl
    | succ i => show nth 0 l i = _; rw [ih]; rfl

theorem allOk_get {T N H} : ∀ {l : List Rail} {i j J}, allOk T N H l i = true → l[j]? = some J → railOk T N H J (i+j) = true := by
  intro l; induction l with
  | nil => intro i j J _ h; simp at h
  | cons a l ih =>
    intro i j J h hj
    unfold allOk at h; rw [Bool.and_eq_true] at h
    cases j with
    | zero => cases hj; exact h.1
    | succ j => have := ih h.2 (show l[j]? = some J by simpa using hj); rw [show i + (j+1) = i + 1 + j by omega]; exact this

/-- 표가 빠짐없다. T 는 표 T0 을 다섯 칸씩 끊은 것이다. -/
structure TabOk (T : List (List Nat)) (N H : List Nat) : Prop where
  ex : ∃ T0, (∀ r, r < 20 → ∀ y, y < 5 → nth 0 (nth [] T r) y = T0.getD (5 * r + y) 0) ∧ ∀ J ∈ rails, ∃ i, 64 ≤ i ∧ railOk T0 N H J i = true

theorem rix_of {T N H} (hT : TabOk T N H) {J : Rail} (h : J.Ok) (h0 : J.l ≠ []) : ∃ i, Rix T N H J i := by
  obtain ⟨J', h1, h2, h3⟩ := rails_mem h h0
  obtain ⟨T0, hT0, hT⟩ := hT.ex
  obtain ⟨i, hi, h4⟩ := hT J' h1
  unfold railOk at h4
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h4
  refine ⟨i, hi, fun s f x y hx e => ?_, fun y hy hn => ?_, fun x hx => ?_⟩
  · have h5 := (h4.1 x (by rw [h2]; exact hx)).1
    rw [← h3 s f x hx] at e
    unfold nxtOk at h5
    rw [List.all_eq_true] at h5
    have hx5 := h.lt x hx
    have hy5 : y < 5 := h.lt y (rail_nxt_mem (by rw [h3 s f x hx] at e; exact e))
    rw [hT0 _ (by cases s <;> cases f <;> simp <;> omega) y hy5, show 5 * (10 * s.toNat + 5 * f.toNat + x) + y = 25 * (2 * s.toNat + f.toNat) + 5 * x + y by omega]
    cases s <;> cases f
    · have := h5 (false, false, 0) (by simp); simp only [e] at this; exact this
    · have := h5 (false, true, 1) (by simp); simp only [e] at this; exact this
    · have := h5 (true, false, 2) (by simp); simp only [e] at this; exact this
    · have := h5 (true, true, 3) (by simp); simp only [e] at this; exact this
  · have := h4.2 y (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [nth_getD]
    rcases this with h | h
    · rw [h2] at h; exact absurd h hn
    · exact h
  · rw [nth_getD]; exact (h4.1 x (by rw [h2]; exact hx)).2

/-! ### 함수 -/

/-- 축마다 다섯 칸의 줄 집합 -/
abbrev K2 := (XA XB : List Nat) → (Z m F : Nat) → (y : Nat) → (a v s d : Bool) → (first : Bool) → (ov os od : Bool) → Bool
/-- 칸 y 의 모음을 적은 바이트 -/
def fld (F y : Nat) : Nat := Nat.mod (Nat.shiftRight F (Nat.mul 8 y)) 256
def add8 (F y t : Nat) : Nat := Nat.add F (Nat.shiftLeft t (Nat.mul 8 y))
/-- 정해진 모음의 칸 -/
def firm2 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (a first : Bool) (u : Nat) : Bool :=
  K XA XB Z m F y a false false false first (Nat.testBit u 0) (Nat.testBit u 1) (Nat.testBit u 2)
/-- 처음 온 칸의 모음이 정해져 있는 여덟 경우 -/
def frs2 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (a : Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun u _ ih => bif' (frc (add8 F y (Nat.add u 2)) fun F => firm2 K XA XB Z m F y a true u) ih false) [0, 1, 2, 3, 4, 5, 6, 7]
/-- 정해지지 않은 모음이 이 축에서 통과하는 경우와 되돌리는 경우 -/
def sld2 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (v s d first : Bool) (w : Nat) : Bool :=
  bif' (frc (add8 F y w) fun F => K XA XB Z m F y v v s d first v s d) (frc (add8 F y (Nat.mul 2 w)) fun F => K XA XB Z m F y v v s d first v s (!d)) false
def arr3 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (v s d : Bool) (b : Nat) : Bool :=
  bif' (Nat.beq b 0) (sld2 K XA XB Z m F y v s d false (Bool.rec 4 1 v)) (K XA XB Z m F y v v s d false v s (Bool.rec (!d) d (Nat.beq b 1)))
/-- 칸 y 에 (v, s, d) 로 왔다 -/
def arr2 (K : K2) (XA XB : List Nat) (F y : Nat) (v s d : Bool) (Z m : Nat) (f : Nat) : Bool :=
  bif' (Nat.beq f 0) (bif' (frc (add8 F y 16) fun F => sld2 K XA XB Z m F y v s d true (Bool.rec 4 1 v)) (frs2 K XA XB Z m F y v) false)
    (bif' (Nat.ble 16 f) (frc (Bool.rec (Nat.mod (Nat.div f 4) 4) (Nat.mod f 4) v) (arr3 K XA XB Z m F y v s d)) (firm2 K XA XB Z m F y v false (Nat.sub f 2)))
def tgt2 (K : K2) (XA XB : List Nat) (m F : Nat) (v s d : Bool) (y Z : Nat) (ih : Bool) : Bool :=
  bif' (emp Z) ih (bif' (frc (Nat.lor m (Nat.shiftLeft 1 y)) fun m => frc (fld F y) (arr2 K XA XB F y v s d (salt Z) m)) ih false)
/-- 지금 줄 Z 위에서 갈 수 있는 칸마다 -/
def mv2 (K : K2) (XA XB : List Nat) (m F : Nat) (v s d : Bool) (Z : Nat) (row xv : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun t _ ih xs y => List.rec (motive := fun _ => Bool) true (fun x xs _ => tgt2 K XA XB m F v s d y (Nat.land (Nat.land Z t) x) (ih xs (Nat.succ y))) xs) row xv 0
/-- 줄 위의 칸(m)마다 Z 를 겹쳐 둔다 -/
def put2 (m Z : Nat) (l : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (Nat.land x Z) fun x => ih (Nat.succ y) fun t => k (x :: t)) (ih (Nat.succ y) fun t => k (x :: t))) l 0 k
/-- c 말고 m 의 칸들이 없는 모양만 -/
def cut2 (N : List Nat) (m c W : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ W => W) (fun n _ ih y W => Bool.rec (motive := fun _ => Nat) (ih (Nat.succ y) W) (ih (Nat.succ y) (Nat.land W n)) (bif' (Nat.testBit m y) (bif' (Nat.beq y c) false true) false)) N 0 W
/-- 새 줄 W 로 바꾸어 떠난다 -/
def trn2 (K : K2) (N : List Nat) (XA XB : List Nat) (F c : Nat) (v s d : Bool) (row : List Nat) (W : Nat) : Bool :=
  bif' (emp W) true (frc (Nat.shiftLeft 1 c) fun m => mv2 K XA XB m F v s d (salt W) row (Bool.rec XA XB v))
/-- 칸 c 에 축 a 로 와서 (v, s, d) 로 떠난다 -/
def lv2 (K : K2) (T : List (List Nat)) (N : List Nat) (XA XB : List Nat) (Z m F c : Nat) (a v s d : Bool) : Bool :=
  (fun row : List Nat => bif' (Bool.rec (Bool.rec true false v) v a) (mv2 K XA XB m F v s d Z row (Bool.rec XA XB v))
    (put2 m Z (Bool.rec XA XB a) fun l => Bool.rec (trn2 K N l XB F c v s d row (cut2 N m c (nth 0 XB c))) (trn2 K N XA l F c v s d row (cut2 N m c (nth 0 XA c))) a))
  (nth [] T (Nat.add (Nat.add (Bool.rec 0 10 s) (Bool.rec 0 5 d)) c))

variable {T : List (List Nat)} {N H : List Nat} {W : Wd} {K : K2}

theorem ble_dec' (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases e : Nat.ble a b with
  | true => rw [decide_eq_true (Nat.le_of_ble_eq_true e)]
  | false => rw [decide_eq_false (fun h => by rw [Nat.ble_eq_true_of_le h] at e; cases e)]
theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bif_and {a b : Bool} (h : (bif' a b false) = true) : a = true ∧ b = true := by cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem fld_eq (F y) : fld F y = F / 2^(8*y) % 256 := by unfold fld; show Nat.shiftRight F (8*y) % 256 = _; rw [show Nat.shiftRight F (8*y) = F >>> (8*y) from rfl, Nat.shiftRight_eq_div_pow]
theorem fld_add {F y t z} (_hy : y < 5) (_hz : z < 5) (h : fld F y + t < 256) : fld (add8 F y t) z = if z = y then fld F y + t else fld F z := by
  have e : add8 F y t = F + t * 2^(8*y) := by unfold add8; show F + Nat.shiftLeft t (8*y) = _; rw [show Nat.shiftLeft t (8*y) = t <<< (8*y) from rfl, Nat.shiftLeft_eq]
  rw [e]; simp only [fld_eq] at h ⊢
  have pA : 0 < 2^(8*y) := Nat.pow_pos (by decide)
  have pZ : 0 < 2^(8*z) := Nat.pow_pos (by decide)
  split
  · rename_i hzy; subst hzy
    rw [Nat.add_mul_div_right _ _ pA, Nat.add_mod]
    omega
  · rename_i hzy
    rcases Nat.lt_or_gt_of_ne hzy with hlt | hgt
    · -- 더 아래의 바이트: t 는 256 의 배수로 더해진다
      have : 2^(8*y) = 256 * 2^(8*(y-z-1)) * 2^(8*z) := by
        rw [show (256:Nat) = 2^8 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [this, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ pZ, show t * (256 * 2^(8*(y-z-1))) = 256 * (t * 2^(8*(y-z-1))) by rw [Nat.mul_left_comm], Nat.add_mul_mod_self_left]
    · -- 더 위의 바이트: 올림이 없다
      have e2 : 2^(8*z) = 2^(8*y) * 256 * 2^(8*(z-y-1)) := by
        rw [show (256:Nat) = 2^8 by decide, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rw [e2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ pA]
      congr 2; omega

/-- 바이트 f 가 모음 t 를 (아는 만큼) 옳게 적고 있다 -/
def Fok (t : Vw) (f : Nat) : Prop := f = 0 ∨ match t with
  | .firm v s d => f = 2 + (v.toNat + 2 * s.toNat + 4 * d.toNat)
  | .slide a b => ∃ x y, f = 16 + (4 * x + y) ∧ (x = 0 ∨ x = 1 + a.toNat) ∧ (y = 0 ∨ y = 1 + b.toNat)

/-- 배치 W 가 상태와 맞는다. a 축으로 칸 c 에 와 있다. -/
structure Cs (T : List (List Nat)) (N H : List Nat) (W : Wd) (XA XB : List Nat) (Z m F : Nat) (a : Bool) (c : Nat) : Prop where
  ok : W.Ok
  hc : c < 5
  la : XA.length = 5
  lb : XB.length = 5
  xa : ∀ z, z < 5 → ∀ i, Rix T N H (W.J false z) i → (nth 0 XA z).testBit i = true
  xb : ∀ z, z < 5 → ∀ i, Rix T N H (W.J true z) i → (nth 0 XB z).testBit i = true
  cur : ∀ i, Rix T N H (W.J a c) i → Z.testBit i = true
  on : ∀ z, z < 5 → m.testBit z = true → W.J a z = W.J a c
  f : ∀ z, z < 5 → Fok (W.ty z) (fld F z)

/-- 도착한 자리와, 모음 방향으로 떠나는 줄·걸음·방향으로 K 를 부른다 -/
def K2.at' (K : K2) (XA XB : List Nat) (Z m F : Nat) (a : Bool) (p : Ps) (first : Bool) (o : Bool × Bool × Bool) : Bool := K XA XB Z m F p.c a p.v p.s p.d first o.1 o.2.1 o.2.2

theorem Cs.setF {XA XB Z m F a c y t} (h : Cs T N H W XA XB Z m F a c) (hy : y < 5) (ht : fld F y + t < 256) (h' : Fok (W.ty y) (fld F y + t)) : Cs T N H W XA XB Z m (add8 F y t) a c :=
  ⟨h.ok, h.hc, h.la, h.lb, h.xa, h.xb, h.cur, h.on, fun z hz => by
    rw [fld_add hy hz ht]; split
    · rename_i e; subst e; exact h'
    · exact h.f z hz⟩

theorem arr_ok {XA XB Z m F y v s d} (h : Cs T N H W XA XB Z m F v y) (hr : arr2 K XA XB F y v s d Z m (fld F y) = true) :
    ∃ F' first, Cs T N H W XA XB Z m F' v y ∧ K.at' XA XB Z m F' v (W.at' y v s d) first ((W.ty y).out v s d true) = true := by
  have hy := h.hc
  unfold arr2 at hr
  rcases h.f y hy with hf | hf
  · rw [hf] at hr
    have hr := bif_and hr
    cases ht : W.ty y with
    | slide a b =>
      have h1 := hr.1
      rw [frc_eq] at h1
      unfold sld2 at h1
      have h1 := bif_and h1
      rw [frc_eq, frc_eq] at h1
      have e1 : W.at' y v s d = ⟨y, v, s, d⟩ := by unfold Wd.at'; rw [ht]
      have c1 : Cs T N H W XA XB Z m (add8 F y 16) v y := h.setF hy (by omega) (by rw [hf, ht]; exact .inr ⟨0, 0, rfl, .inl rfl, .inl rfl⟩)
      have f1 : fld (add8 F y 16) y = 16 := by rw [fld_add hy hy (by omega), if_pos rfl, hf]
      rw [e1, ← ht]
      cases v with
      | false =>
        cases a with
        | false => exact ⟨_, true, c1.setF hy (t := 4) (by omega) (by rw [f1, ht]; exact .inr ⟨1, 0, rfl, .inr rfl, .inl rfl⟩), by rw [ht]; simpa [K2.at', Vw.out] using h1.1⟩
        | true => exact ⟨_, true, c1.setF hy (t := 8) (by omega) (by rw [f1, ht]; exact .inr ⟨2, 0, rfl, .inr rfl, .inl rfl⟩), by rw [ht]; simpa [K2.at', Vw.out] using h1.2⟩
      | true =>
        cases b with
        | false => exact ⟨_, true, c1.setF hy (t := 1) (by omega) (by rw [f1, ht]; exact .inr ⟨0, 1, rfl, .inl rfl, .inr rfl⟩), by rw [ht]; simpa [K2.at', Vw.out] using h1.1⟩
        | true => exact ⟨_, true, c1.setF hy (t := 2) (by omega) (by rw [f1, ht]; exact .inr ⟨0, 2, rfl, .inl rfl, .inr rfl⟩), by rw [ht]; simpa [K2.at', Vw.out] using h1.2⟩
    | firm v' s' d' =>
      have h2 := hr.2
      have key : ∀ l : List Nat, (List.rec (motive := fun _ => Bool) true (fun u _ ih => bif' (frc (add8 F y (Nat.add u 2)) fun F => firm2 K XA XB Z m F y v true u) ih false) l : Bool) = true →
          ∀ u ∈ l, (frc (add8 F y (Nat.add u 2)) fun F => firm2 K XA XB Z m F y v true u) = true := by
        intro l; induction l with
        | nil => intro _ t h; cases h
        | cons a l ih => intro h t ht; have h := bif_and h; rcases List.mem_cons.1 ht with e | e; exact e ▸ h.1; exact ih h.2 t e
      have hm : (v'.toNat + 2 * s'.toNat + 4 * d'.toNat) ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by cases v' <;> cases s' <;> cases d' <;> decide
      have h3 := key _ h2 _ hm
      rw [frc_eq] at h3
      have hu : v'.toNat + 2 * s'.toNat + 4 * d'.toNat < 8 := by cases v' <;> cases s' <;> cases d' <;> decide
      have e1 : W.at' y v s d = ⟨y, false, false, false⟩ := by unfold Wd.at'; rw [ht]
      have b3 : Nat.testBit (v'.toNat + 2 * s'.toNat + 4 * d'.toNat) 0 = v' ∧ Nat.testBit (v'.toNat + 2 * s'.toNat + 4 * d'.toNat) 1 = s' ∧ Nat.testBit (v'.toNat + 2 * s'.toNat + 4 * d'.toNat) 2 = d' := by
        cases v' <;> cases s' <;> cases d' <;> decide
      unfold firm2 at h3; rw [b3.1, b3.2.1, b3.2.2] at h3
      rw [e1, ← ht]
      refine ⟨_, true, h.setF hy (t := Nat.add (v'.toNat + 2 * s'.toNat + 4 * d'.toNat) 2) (by show fld F y + (_ + 2) < 256; omega) (by rw [ht]; exact .inr (by rw [hf]; show 0 + (_ + 2) = _; omega)), ?_⟩
      rw [ht]; simpa [K2.at', Vw.out] using h3
  · cases ht : W.ty y with
    | firm v' s' d' =>
      rw [ht] at hf; simp only at hf
      have hu : v'.toNat + 2 * s'.toNat + 4 * d'.toNat < 8 := by cases v' <;> cases s' <;> cases d' <;> decide
      rw [hf, beq_ne (by omega), show Nat.ble 16 (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) = false by rw [ble_dec']; exact decide_eq_false (by omega)] at hr
      have e1 : W.at' y v s d = ⟨y, false, false, false⟩ := by unfold Wd.at'; rw [ht]
      have b3 : Nat.testBit (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) 0 = v' ∧ Nat.testBit (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) 1 = s' ∧ Nat.testBit (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) 2 = d' := by
        cases v' <;> cases s' <;> cases d' <;> decide
      have hr : firm2 K XA XB Z m F y v false (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) = true := hr
      unfold firm2 at hr; rw [b3.1, b3.2.1, b3.2.2] at hr
      rw [e1, ← ht]
      exact ⟨F, false, h, by rw [ht]; simpa [K2.at', Vw.out] using hr⟩
    | slide a b =>
      rw [ht] at hf; simp only at hf
      obtain ⟨x, w, hf, hx, hw⟩ := hf
      have hx2 : x < 4 := by rcases hx with e | e <;> subst e <;> cases a <;> decide
      have hw2 : w < 4 := by rcases hw with e | e <;> subst e <;> cases b <;> decide
      rw [hf, beq_ne (by omega), show Nat.ble 16 (16 + (4 * x + w)) = true from Nat.ble_eq_true_of_le (by omega)] at hr
      have g1 : Nat.mod (Nat.div (16 + (4 * x + w)) 4) 4 = x := by show (16 + (4 * x + w)) / 4 % 4 = x; omega
      have g2 : Nat.mod (16 + (4 * x + w)) 4 = w := by show (16 + (4 * x + w)) % 4 = w; omega
      have hr : (frc (Bool.rec (motive := fun _ => Nat) (Nat.mod (Nat.div (16 + (4 * x + w)) 4) 4) (Nat.mod (16 + (4 * x + w)) 4) v) (arr3 K XA XB Z m F y v s d)) = true := hr
      rw [frc_eq, g1, g2] at hr
      have e1 : W.at' y v s d = ⟨y, v, s, d⟩ := by unfold Wd.at'; rw [ht]
      rw [e1, ← ht]
      cases v with
      | false =>
        have hr : arr3 K XA XB Z m F y false s d x = true := hr
        unfold arr3 at hr
        rcases hx with e | e
        · subst e
          have hr : sld2 K XA XB Z m F y false s d false 4 = true := hr
          unfold sld2 at hr; have hr := bif_and hr; rw [frc_eq, frc_eq] at hr
          cases a with
          | false => exact ⟨_, false, h.setF hy (t := 4) (by omega) (by rw [hf, ht]; exact .inr ⟨1, w, by omega, .inr rfl, hw⟩), by rw [ht]; simpa [K2.at', Vw.out] using hr.1⟩
          | true => exact ⟨_, false, h.setF hy (t := 8) (by omega) (by rw [hf, ht]; exact .inr ⟨2, w, by omega, .inr rfl, hw⟩), by rw [ht]; simpa [K2.at', Vw.out] using hr.2⟩
        · subst e
          cases a <;> exact ⟨F, false, h, by rw [ht]; simpa [K2.at', Vw.out] using hr⟩
      | true =>
        have hr : arr3 K XA XB Z m F y true s d w = true := hr
        unfold arr3 at hr
        rcases hw with e | e
        · subst e
          have hr : sld2 K XA XB Z m F y true s d false 1 = true := hr
          unfold sld2 at hr; have hr := bif_and hr; rw [frc_eq, frc_eq] at hr
          cases b with
          | false => exact ⟨_, false, h.setF hy (t := 1) (by omega) (by rw [hf, ht]; exact .inr ⟨x, 1, by omega, hx, .inr rfl⟩), by rw [ht]; simpa [K2.at', Vw.out] using hr.1⟩
          | true => exact ⟨_, false, h.setF hy (t := 2) (by omega) (by rw [hf, ht]; exact .inr ⟨x, 2, by omega, hx, .inr rfl⟩), by rw [ht]; simpa [K2.at', Vw.out] using hr.2⟩
        · subst e
          cases b <;> exact ⟨F, false, h, by rw [ht]; simpa [K2.at', Vw.out] using hr⟩

theorem mv_pick {XA XB m F v s d Z} : ∀ {row xv : List Nat} {j y}, (List.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun t _ ih xs y => List.rec (motive := fun _ => Bool) true
      (fun x xs _ => tgt2 K XA XB m F v s d y (Nat.land (Nat.land Z t) x) (ih xs (Nat.succ y))) xs) row xv j : Bool) = true → y < row.length → y < xv.length →
    ∃ b, tgt2 K XA XB m F v s d (j + y) (Nat.land (Nat.land Z (nth 0 row y)) (nth 0 xv y)) b = true := by
  intro row; induction row with
  | nil => intro xv j y _ h; simp at h
  | cons t row ih =>
    intro xv j y h h1 h2
    cases xv with
    | nil => simp at h2
    | cons x xs =>
      cases y with
      | zero => exact ⟨_, h⟩
      | succ y =>
        have h : tgt2 K XA XB m F v s d j (Nat.land (Nat.land Z t) x) _ = true := h
        have mono : ∀ {Q b}, tgt2 K XA XB m F v s d j Q b = true → b = true := by
          intro Q b h; unfold tgt2 at h
          generalize emp Q = e at h
          cases e with | false => exact (bif_and h).2 | true => exact h
        obtain ⟨b, hb⟩ := ih (mono h) (y := y) (by simpa using h1) (by simpa using h2)
        refine ⟨b, ?_⟩
        rw [show j + (y+1) = Nat.succ j + y by rw [Nat.succ_eq_add_one]; omega]; exact hb

/-- 같은 줄 위의 한 걸음 -/
theorem mv_ok (hT : TabOk T N H) {XA XB Z m F c v s d y} (h : Cs T N H W XA XB Z m F v c) (hy : (W.J v c).nxt s d c = some y)
    (hr : mv2 K XA XB m F v s d Z (nth [] T (10 * s.toNat + 5 * d.toNat + c)) (Bool.rec XA XB v) = true) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) :
    ∃ Z' m' F' first, Cs T N H W XA XB Z' m' F' v y ∧ K.at' XA XB Z' m' F' v (W.at' y v s d) first ((W.ty y).out v s d true) = true := by
  have hself := h.ok.self v c h.hc
  have hym := rail_nxt_mem hy
  have hy5 : y < 5 := (h.ok.ok v c h.hc).lt y hym
  have hJ : W.J v y = W.J v c := h.ok.line v c y h.hc hym
  obtain ⟨i, hi⟩ := rix_of hT (h.ok.ok v c h.hc) (fun e => by rw [e] at hself; cases hself)
  have lx : (Bool.rec XA XB v : List Nat).length = 5 := by cases v; exact h.la; exact h.lb
  have hx : ∀ j, Rix T N H (W.J v c) j → (nth 0 (Bool.rec XA XB v : List Nat) y).testBit j = true := fun j hj => by
    rw [← hJ] at hj; cases v; exact h.xa y hy5 j hj; exact h.xb y hy5 j hj
  obtain ⟨b, hb⟩ := mv_pick hr (y := y) (by rw [hl _ (by have := h.hc; cases s <;> cases d <;> simp <;> omega)]; exact hy5) (by rw [lx]; exact hy5)
  rw [Nat.zero_add] at hb
  have hZ : ∀ j, Rix T N H (W.J v c) j → (Nat.land (Nat.land Z (nth 0 (nth [] T (10 * s.toNat + 5 * d.toNat + c)) y)) (nth 0 (Bool.rec XA XB v : List Nat) y)).testBit j = true := fun j hj => by
    rw [land_bit, land_bit, h.cur j hj, hj.nx s d c y hself hy, hx j hj]; rfl
  unfold tgt2 at hb
  rw [emp_false hi.i0 (hZ i hi)] at hb
  have hb := (bif_and hb).1
  rw [frc_eq, frc_eq] at hb
  have hC : Cs T N H W XA XB (salt (Nat.land (Nat.land Z (nth 0 (nth [] T (10 * s.toNat + 5 * d.toNat + c)) y)) (nth 0 (Bool.rec XA XB v : List Nat) y))) (Nat.lor m (Nat.shiftLeft 1 y)) F v y := by
    refine ⟨h.ok, hy5, h.la, h.lb, h.xa, h.xb, fun j hj => by rw [salt_bit hj.i0]; exact hZ j (hJ ▸ hj), fun z hz hm => ?_, h.f⟩
    rw [lor_bit, one_bit, Bool.or_eq_true] at hm
    rcases hm with hm | hm
    · rw [h.on z hz hm, hJ]
    · rw [of_decide_eq_true hm]
  obtain ⟨F', first, h1, h2⟩ := arr_ok hC hb
  exact ⟨_, _, F', first, h1, h2⟩

theorem put_eq {m Z k} : ∀ {l : List Nat} {j}, (List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (Nat.land x Z) fun x => ih (Nat.succ y) fun t => k (x :: t)) (ih (Nat.succ y) fun t => k (x :: t))) l j k : Bool) = true →
    ∃ l', k l' = true ∧ l'.length = l.length ∧ ∀ z, nth 0 l' z = if m.testBit (j + z) = true ∧ z < l.length then Nat.land (nth 0 l z) Z else nth 0 l z := by
  intro l; induction l generalizing k with
  | nil => intro j h; exact ⟨[], h, rfl, fun z => by simp⟩
  | cons x l ih =>
    intro j h
    have h : (bif' (Nat.testBit m j) (frc (Nat.land x Z) fun x => (List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (Nat.land x Z) fun x => ih (Nat.succ y) fun t => k (x :: t)) (ih (Nat.succ y) fun t => k (x :: t))) l (Nat.succ j) fun t => k (x :: t) : Bool))
      (List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (Nat.land x Z) fun x => ih (Nat.succ y) fun t => k (x :: t)) (ih (Nat.succ y) fun t => k (x :: t))) l (Nat.succ j) fun t => k (x :: t))) = true := h
    cases e : Nat.testBit m j with
    | true =>
      rw [e, frc_eq] at h
      obtain ⟨l', h1, h2, h3⟩ := ih h
      refine ⟨_, h1, by simp [h2], fun z => ?_⟩
      cases z with
      | zero => rw [if_pos ⟨by simpa using e, by simp⟩]; rfl
      | succ z => show nth 0 l' z = _; rw [h3 z, show j + (z+1) = Nat.succ j + z by rw [Nat.succ_eq_add_one]; omega]; simp; rfl
    | false =>
      rw [e] at h
      obtain ⟨l', h1, h2, h3⟩ := ih h
      refine ⟨_, h1, by simp [h2], fun z => ?_⟩
      cases z with
      | zero => rw [if_neg (by simp [e])]; rfl
      | succ z => show nth 0 l' z = _; rw [h3 z, show j + (z+1) = Nat.succ j + z by rw [Nat.succ_eq_add_one]; omega]; simp; rfl

theorem cut_bit {m c i} : ∀ {l : List Nat} {j W}, W.testBit i = true → (∀ z, z < l.length → m.testBit (j + z) = true → j + z ≠ c → (nth 0 l z).testBit i = true) →
    (List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ W => W) (fun n _ ih y W => Bool.rec (motive := fun _ => Nat) (ih (Nat.succ y) W) (ih (Nat.succ y) (Nat.land W n)) (bif' (Nat.testBit m y) (bif' (Nat.beq y c) false true) false)) l j W : Nat).testBit i = true := by
  intro l; induction l with
  | nil => intro j W h _; exact h
  | cons n l ih =>
    intro j W h hz
    have rest : ∀ z, z < l.length → m.testBit (Nat.succ j + z) = true → Nat.succ j + z ≠ c → (nth 0 l z).testBit i = true := fun z h1 h2 h3 =>
      hz (z+1) (by simpa using h1) (by rw [show j + (z+1) = Nat.succ j + z by rw [Nat.succ_eq_add_one]; omega]; exact h2) (by rw [Nat.succ_eq_add_one] at h3; omega)
    show (Bool.rec (motive := fun _ => Nat) _ _ (bif' (Nat.testBit m j) (bif' (Nat.beq j c) false true) false) : Nat).testBit i = true
    cases e : (bif' (Nat.testBit m j) (bif' (Nat.beq j c) false true) false) with
    | false => exact ih h rest
    | true =>
      have e := bif_and e
      have hn : (nth 0 (n :: l) 0).testBit i = true := hz 0 (by simp) (by simpa using e.1) (fun h => by
        have : Nat.beq j c = true := by rw [show j = c by omega]; exact Nat.beq_refl c
        rw [this] at e; cases e.2)
      exact ih (by rw [land_bit, h, show n.testBit i = true from hn]; rfl) rest

/-- **배치의 한 걸음은 `lv2` 가 모두 살핀다.** -/
theorem lv_ok (hT : TabOk T N H) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) {XA XB Z m F c a v s d y} (h : Cs T N H W XA XB Z m F a c) (hy : (W.J v c).nxt s d c = some y)
    (hr : lv2 K T N XA XB Z m F c a v s d = true) :
    y < 5 ∧ ∃ XA' XB' Z' m' F' first, Cs T N H W XA' XB' Z' m' F' v y ∧ K.at' XA' XB' Z' m' F' v (W.at' y v s d) first ((W.ty y).out v s d true) = true := by
  have hy5 : y < 5 := (h.ok.ok v c h.hc).lt y (rail_nxt_mem hy)
  refine ⟨hy5, ?_⟩
  have er : Nat.add (Nat.add (Bool.rec (motive := fun _ => Nat) 0 10 s) (Bool.rec (motive := fun _ => Nat) 0 5 d)) c = 10 * s.toNat + 5 * d.toNat + c := by cases s <;> cases d <;> rfl
  unfold lv2 at hr
  rw [er] at hr
  -- 줄을 바꾸는 경우를 두 축에서 한꺼번에
  have turn : ∀ (XA' XB' : List Nat), v = !a → XA'.length = 5 → XB'.length = 5 → (∀ z, z < 5 → ∀ i, Rix T N H (W.J false z) i → (nth 0 XA' z).testBit i = true) → (∀ z, z < 5 → ∀ i, Rix T N H (W.J true z) i → (nth 0 XB' z).testBit i = true) →
      trn2 K N XA' XB' F c v s d (nth [] T (10 * s.toNat + 5 * d.toNat + c)) (cut2 N m c (nth 0 (Bool.rec XA XB v : List Nat) c)) = true →
      ∃ XA' XB' Z' m' F' first, Cs T N H W XA' XB' Z' m' F' v y ∧ K.at' XA' XB' Z' m' F' v (W.at' y v s d) first ((W.ty y).out v s d true) = true := by
    intro XA' XB' hva l1 l2 x1 x2 h1
    have hself := h.ok.self v c h.hc
    obtain ⟨i, hi⟩ := rix_of hT (h.ok.ok v c h.hc) (fun e => by rw [e] at hself; cases hself)
    have hW : ∀ j, Rix T N H (W.J v c) j → (cut2 N m c (nth 0 (Bool.rec XA XB v : List Nat) c)).testBit j = true := fun j hj => by
      unfold cut2
      refine cut_bit (by cases v; exact h.xa c h.hc j hj; exact h.xb c h.hc j hj) fun z hz hm hne => ?_
      rw [hN] at hz
      rw [Nat.zero_add] at hm hne
      refine hj.no z hz fun hmem => ?_
      have e1 := h.on z hz hm
      have hz1 : z ∈ (W.J a c).l.map Prod.fst := by rw [← e1]; exact h.ok.self a z hz
      have := h.ok.cross a c z h.hc (fun e => hne e.symm) hz1
      rw [← hva] at this; exact this hmem
    unfold trn2 at h1
    rw [emp_false hi.i0 (hW i hi)] at h1
    have h1 : (frc (Nat.shiftLeft 1 c) fun m' => mv2 K XA' XB' m' F v s d (salt (cut2 N m c (nth 0 (Bool.rec XA XB v : List Nat) c))) (nth [] T (10 * s.toNat + 5 * d.toNat + c)) (Bool.rec XA' XB' v)) = true := h1
    rw [frc_eq] at h1
    have hC : Cs T N H W XA' XB' (salt (cut2 N m c (nth 0 (Bool.rec XA XB v : List Nat) c))) (Nat.shiftLeft 1 c) F v c :=
      ⟨h.ok, h.hc, l1, l2, x1, x2, fun j hj => by rw [salt_bit hj.i0]; exact hW j hj, fun z _ hm => by rw [one_bit] at hm; rw [of_decide_eq_true hm], h.f⟩
    obtain ⟨Z', m', F', first, q1, q2⟩ := mv_ok hT hC hy h1 hl
    exact ⟨_, _, Z', m', F', first, q1, q2⟩
  have same : v = a → mv2 K XA XB m F v s d Z (nth [] T (10 * s.toNat + 5 * d.toNat + c)) (Bool.rec XA XB v) = true →
      ∃ XA' XB' Z' m' F' first, Cs T N H W XA' XB' Z' m' F' v y ∧ K.at' XA' XB' Z' m' F' v (W.at' y v s d) first ((W.ty y).out v s d true) = true := by
    intro e h1; subst e
    obtain ⟨Z', m', F', first, q1, q2⟩ := mv_ok hT h hy h1 hl
    exact ⟨_, _, Z', m', F', first, q1, q2⟩
  cases a with
  | false =>
    cases v with
    | false => exact same rfl hr
    | true =>
      have hr : put2 m Z XA (fun l => trn2 K N l XB F c true s d (nth [] T (10 * s.toNat + 5 * d.toNat + c)) (cut2 N m c (nth 0 XB c))) = true := hr
      obtain ⟨l', h1, h2, h3⟩ := put_eq hr
      refine turn l' XB rfl (by rw [h2]; exact h.la) h.lb (fun z hz i hi => ?_) h.xb h1
      rw [h3 z, Nat.zero_add]; split
      · rename_i hm
        rw [land_bit, h.xa z hz i hi, h.cur i (by rw [← h.on z hz hm.1]; exact hi)]; rfl
      · exact h.xa z hz i hi
  | true =>
    cases v with
    | true => exact same rfl hr
    | false =>
      have hr : put2 m Z XB (fun l => trn2 K N XA l F c false s d (nth [] T (10 * s.toNat + 5 * d.toNat + c)) (cut2 N m c (nth 0 XA c))) = true := hr
      obtain ⟨l', h1, h2, h3⟩ := put_eq hr
      refine turn XA l' rfl h.la (by rw [h2]; exact h.lb) h.xa (fun z hz i hi => ?_) h1
      rw [h3 z, Nat.zero_add]; split
      · rename_i hm
        rw [land_bit, h.xb z hz i hi, h.cur i (by rw [← h.on z hz hm.1]; exact hi)]; rfl
      · exact h.xb z hz i hi

end
end Aheui
#print axioms Aheui.lv_ok
