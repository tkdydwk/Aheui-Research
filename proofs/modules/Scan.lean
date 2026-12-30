import Twice
import Rails
/-! # 배치를 훑는 함수
  빈 큐로 `밯` 에 온 순간부터, 가능한 모든 배치를 한꺼번에 따라간다. 상태는 셋이다.
  `X` 는 축마다 칸마다 그 칸을 지나는 줄의 가능한 모양(비트집합), `F` 는 칸의 모음(0 모름, 1 정해지지 않음, 2 이상 정해짐), `B` 는 정해지지 않은 모음이 그 축에서
  통과(1)인지 반사(2)인지이다. 움직일 때마다 두 칸의 집합을 겹치고, 두 칸이 다른 축의 줄도 함께 쓰는 경우를 지운다.
  `trav` 가 배치의 움직임이고(`trav_ok`), `go` 는 `ㅊ` 이 0 을 보지 않는 동안의 길을 되풀이할 때까지 따라간다(`go_ok`). -/
namespace Aheui
noncomputable section

/-- 줄 J 의 번호 i 가 표에 제대로 적혀 있다 -/
structure Rix (T N H : List Nat) (J : Rail) (i : Nat) : Prop where
  i0 : 64 ≤ i
  nx : ∀ s f x y, x ∈ J.l.map Prod.fst → J.nxt s f x = some y → (nth 0 T (50 * s.toNat + 25 * f.toNat + 5 * x + y)).testBit i = true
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

/-- 표가 빠짐없다 -/
def TabOk (T N H : List Nat) : Prop := ∀ J ∈ rails, ∃ i, 64 ≤ i ∧ railOk T N H J i = true

theorem rix_of {T N H} (hT : TabOk T N H) {J : Rail} (h : J.Ok) (h0 : J.l ≠ []) : ∃ i, Rix T N H J i := by
  obtain ⟨J', h1, h2, h3⟩ := rails_mem h h0
  obtain ⟨i, hi, h4⟩ := hT J' h1
  unfold railOk at h4
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h4
  refine ⟨i, hi, fun s f x y hx e => ?_, fun y hy hn => ?_, fun x hx => ?_⟩
  · have h5 := (h4.1 x (by rw [h2]; exact hx)).1
    rw [← h3 s f x hx] at e
    unfold nxtOk at h5
    rw [List.all_eq_true] at h5
    rw [nth_getD]
    cases s <;> cases f
    · have := h5 (false, false, 0) (by simp); simp only [e] at this; simpa using this
    · have := h5 (false, true, 1) (by simp); simp only [e] at this; simpa using this
    · have := h5 (true, false, 2) (by simp); simp only [e] at this; simpa using this
    · have := h5 (true, true, 3) (by simp); simp only [e] at this; simpa using this
  · have := h4.2 y (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [nth_getD]
    rcases this with h | h
    · rw [h2] at h; exact absurd h hn
    · exact h
  · rw [nth_getD]; exact (h4.1 x (by rw [h2]; exact hx)).2

/-! ### 상태 -/

/-- 정해진 모음의 번호 -/
def fcode (v s d : Bool) : Nat := 2 + (v.toNat + 2 * s.toNat + 4 * d.toNat)
def vcode : Vw → Nat | .slide _ _ => 1 | .firm v s d => fcode v s d

/-- 배치 W 가 상태와 맞는다 -/
structure Cs (T N H : List Nat) (W : Wd) (X F B : List Nat) : Prop where
  ok : W.Ok
  lx : X.length = 10
  lf : F.length = 5
  lb : B.length = 10
  x : ∀ (v : Bool) y, y < 5 → ∀ i, Rix T N H (W.J v y) i → (nth 0 X (5 * v.toNat + y)).testBit i = true
  f : ∀ y, y < 5 → nth 0 F y = 0 ∨ nth 0 F y = vcode (W.ty y)
  b : ∀ (v : Bool) y, y < 5 → nth 0 B (5 * v.toNat + y) = 0 ∨ ∃ a c, W.ty y = .slide a c ∧ nth 0 B (5 * v.toNat + y) = 1 + (if v then c else a).toNat

/-- 목록의 i 번째를 v 로 바꿔 넘긴다 -/
def stK (l : List Nat) : Nat → Nat → (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → (List Nat → Bool) → Bool) (fun _ _ k => k [])
    (fun a t ih e v k => Nat.rec (motive := fun _ => Bool) (k (v :: t)) (fun j _ => ih j v fun t' => k (a :: t')) e) l
theorem stK_eq : ∀ (l : List Nat) i v k, stK l i v k = k (l.set i v) := by
  intro l; induction l with
  | nil => intros; rfl
  | cons a l ih => intro i v k; cases i with
    | zero => rfl
    | succ i => exact ih i v fun t' => k (a :: t')
theorem nth_put {l : List Nat} {i j v} (hi : i < l.length) : nth 0 (l.set i v) j = if j = i then v else nth 0 l j := by
  rw [nth_getD, nth_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · rw [if_neg h, if_neg (fun e => h e.symm)]

/-- 이어 갈 함수: 상태, 칸, 온 줄·걸음·방향, 모음이 정하는 줄·걸음·방향 -/
abbrev Kt := (X F B : List Nat) → (y : Nat) → (v s d ov os od : Bool) → Bool

/-- 축의 시작 자리 -/
def ax (v : Bool) : Nat := Bool.rec 0 5 v

/-- 정해진 모음 t 의 칸에 왔다 -/
def firmK (X F B : List Nat) (y t : Nat) (K : Kt) : Bool :=
  frc (Nat.sub t 2) fun u => K X F B y false false false (Nat.testBit u 0) (Nat.testBit u 1) (Nat.testBit u 2)
/-- 칸 y 에 (v, s, d) 로 왔다. 모음을 모르면 나누어 본다. -/
def arrK (X F B : List Nat) (y : Nat) (v s d : Bool) (K : Kt) : Bool :=
  frc (nth 0 F y) fun f => frc (Nat.add (ax v) y) fun e =>
  let sl := fun F => frc (nth 0 B e) fun b => bif' (Nat.beq b 0) (bif' (stK B e 1 fun B => K X F B y v s d v s d) (stK B e 2 fun B => K X F B y v s d v s (!d)) false)
    (bif' (Nat.beq b 1) (K X F B y v s d v s d) (K X F B y v s d v s (!d)))
  bif' (Nat.beq f 0)
    (bif' (stK F y 1 sl) (List.rec (motive := fun _ => Bool) true (fun t _ ih => bif' (stK F y t fun F => firmK X F B y t K) ih false) [2, 3, 4, 5, 6, 7, 8, 9]) false)
    (bif' (Nat.beq f 1) (sl F) (firmK X F B y f K))

/-- 칸 c 를 (v, s, d) 로 떠나 y 에 닿는 경우. 아니면 나머지 b 를 본다. -/
def trvB (N X F B : List Nat) (c : Nat) (v s d : Bool) (K : Kt) (T : List Nat) (ec Xc row y : Nat) (b : Bool) : Bool :=
  frc (Nat.add (ax v) y) fun ey => frc (Nat.land (Nat.land Xc (nth 0 T (Nat.add row y))) (nth 0 X ey)) fun Z =>
    bif' (emp Z) b (bif' (frc (salt Z) fun Z => stK X ec Z fun X => stK X ey Z fun X =>
      bif' (Nat.beq y c) (arrK X F B y v s d K)
        (frc (Nat.add (ax (!v)) c) fun wc => frc (Nat.add (ax (!v)) y) fun wy =>
          frc (Nat.land (nth 0 X wc) (nth 0 N y)) fun P => bif' (emp P) true (frc (Nat.land (nth 0 X wy) (nth 0 N c)) fun Q => bif' (emp Q) true
            (frc (salt P) fun P => frc (salt Q) fun Q => stK X wc P fun X => stK X wy Q fun X => arrK X F B y v s d K)))) b false)
/-- 칸 c 를 (v, s, d) 로 떠나 닿을 수 있는 칸마다 -/
def trav (T N : List Nat) (X F B : List Nat) (c : Nat) (v s d : Bool) (K : Kt) : Bool :=
  frc (Nat.add (ax v) c) fun ec => frc (nth 0 X ec) fun Xc => frc (Nat.add (Nat.add (Bool.rec 0 50 s) (Bool.rec 0 25 d)) (Nat.mul 5 c)) fun row =>
  List.rec (motive := fun _ => Bool) true (fun y _ ih => trvB N X F B c v s d K T ec Xc row y ih) [0, 1, 2, 3, 4]

variable {T N H : List Nat} {W : Wd} {X F B : List Nat} {K : Kt}

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true e) h
theorem ax_eq (v : Bool) : ax v = 5 * v.toNat := by cases v <;> rfl
theorem bif_and {a b : Bool} (h : (bif' a b false) = true) : a = true ∧ b = true := by cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- 모음 방향으로 떠나는 줄·걸음·방향과 도착한 자리로 K 를 부른다 -/
def Kt.at' (K : Kt) (X F B : List Nat) (p : Ps) (o : Bool × Bool × Bool) : Bool := K X F B p.c p.v p.s p.d o.1 o.2.1 o.2.2

theorem firm_bits : ∀ v s d : Bool, Nat.testBit (Nat.sub (fcode v s d) 2) 0 = v ∧ Nat.testBit (Nat.sub (fcode v s d) 2) 1 = s ∧ Nat.testBit (Nat.sub (fcode v s d) 2) 2 = d := by decide
theorem fcode_mem : ∀ v s d : Bool, fcode v s d ∈ [2, 3, 4, 5, 6, 7, 8, 9] := by decide
theorem fcode_ge (v s d : Bool) : 2 ≤ fcode v s d := Nat.le_add_right _ _

theorem Cs.setF (h : Cs T N H W X F B) {y t} (hy : y < 5) (ht : t = vcode (W.ty y)) : Cs T N H W X (F.set y t) B := by
  refine ⟨h.ok, h.lx, by simp [h.lf], h.lb, h.x, fun z hz => ?_, h.b⟩
  rw [nth_put (by rw [h.lf]; exact hy)]; split
  · rename_i e; subst e; exact .inr ht
  · exact h.f z hz
theorem Cs.setB (h : Cs T N H W X F B) {v : Bool} {y a c} (hy : y < 5) (ht : W.ty y = .slide a c) : Cs T N H W X F (B.set (5 * v.toNat + y) (1 + (if v then c else a).toNat)) := by
  have hl : 5 * v.toNat + y < B.length := by rw [h.lb]; cases v <;> simp <;> omega
  refine ⟨h.ok, h.lx, h.lf, by simp [h.lb], h.x, h.f, fun w z hz => ?_⟩
  rw [nth_put hl]; split
  · rename_i e
    have : w = v ∧ z = y := by cases v <;> cases w <;> simp at e ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := this
    exact .inr ⟨a, c, ht, rfl⟩
  · exact h.b w z hz
theorem Cs.setX (h : Cs T N H W X F B) {v : Bool} {y Z} (hy : y < 5) (hZ : ∀ i, Rix T N H (W.J v y) i → Z.testBit i = true) : Cs T N H W (X.set (5 * v.toNat + y) Z) F B := by
  have hl : 5 * v.toNat + y < X.length := by rw [h.lx]; cases v <;> simp <;> omega
  refine ⟨h.ok, by simp [h.lx], h.lf, h.lb, fun w z hz i hi => ?_, h.f, h.b⟩
  rw [nth_put hl]; split
  · rename_i e
    have : w = v ∧ z = y := by cases v <;> cases w <;> simp at e ⊢ <;> omega
    obtain ⟨rfl, rfl⟩ := this
    exact hZ i hi
  · exact h.x w z hz i hi

theorem arr_ok {y v s d} (hy : y < 5) (h : Cs T N H W X F B) (hr : arrK X F B y v s d K = true) :
    ∃ F' B', Cs T N H W X F' B' ∧ K.at' X F' B' (W.at' y v s d) ((W.ty y).out v s d true) = true := by
  have sl : ∀ F, Cs T N H W X F B → (∃ a c, W.ty y = .slide a c) → (frc (nth 0 B (Nat.add (ax v) y)) fun b => bif' (Nat.beq b 0) (bif' (stK B (Nat.add (ax v) y) 1 fun B => K X F B y v s d v s d) (stK B (Nat.add (ax v) y) 2 fun B => K X F B y v s d v s (!d)) false)
      (bif' (Nat.beq b 1) (K X F B y v s d v s d) (K X F B y v s d v s (!d)))) = true → ∃ F' B', Cs T N H W X F' B' ∧ K.at' X F' B' (W.at' y v s d) ((W.ty y).out v s d true) = true := by
    rintro F h ⟨a, c, ht⟩ hr
    have e1 : W.at' y v s d = ⟨y, v, s, d⟩ := by unfold Wd.at'; rw [ht]
    have e2 : (W.ty y).out v s d true = (v, s, d ^^ (if v then c else a)) := by rw [ht]; simp [Vw.out]
    rw [e1, e2, frc_eq] at *
    have ea : Nat.add (ax v) y = 5 * v.toNat + y := by rw [ax_eq]; rfl
    rw [ea] at hr
    rcases h.b v y hy with hb | ⟨a', c', ht', hb⟩
    · rw [hb] at hr
      have hr := bif_and hr
      rw [stK_eq, stK_eq] at hr
      have hB := h.setB (v := v) hy ht
      cases hx : (if v then c else a) with
      | false => rw [hx] at hB; exact ⟨_, _, hB, by simpa [Kt.at'] using hr.1⟩
      | true => rw [hx] at hB; exact ⟨_, _, hB, by simpa [Kt.at'] using hr.2⟩
    · rw [ht] at ht'; cases ht'
      rw [hb] at hr
      cases hx : (if v then c else a) with
      | false => rw [hx] at hr; exact ⟨_, _, h, by simpa [Kt.at'] using hr⟩
      | true => rw [hx] at hr; exact ⟨_, _, h, by simpa [Kt.at'] using hr⟩
  have fm : ∀ F f, Cs T N H W X F B → f = vcode (W.ty y) → 2 ≤ f → firmK X F B y f K = true → ∃ F' B', Cs T N H W X F' B' ∧ K.at' X F' B' (W.at' y v s d) ((W.ty y).out v s d true) = true := by
    intro F f h hf h2 hr
    cases ht : W.ty y with
    | slide a c => rw [ht] at hf; simp only [vcode] at hf; omega
    | firm v' s' d' =>
      rw [ht] at hf; simp only [vcode] at hf; subst hf
      unfold firmK at hr; rw [frc_eq] at hr
      obtain ⟨b1, b2, b3⟩ := firm_bits v' s' d'
      rw [b1, b2, b3] at hr
      refine ⟨F, B, h, ?_⟩
      have : W.at' y v s d = ⟨y, false, false, false⟩ := by unfold Wd.at'; rw [ht]
      rw [this]; simpa [Kt.at', Vw.out] using hr
  unfold arrK at hr
  rw [frc_eq, frc_eq] at hr
  simp only at hr
  rcases h.f y hy with hf | hf
  · rw [hf] at hr
    have hr := bif_and hr
    cases ht : W.ty y with
    | slide a c =>
      have h1 := hr.1
      rw [stK_eq] at h1
      rw [← ht]
      exact sl _ (h.setF hy (by rw [ht]; rfl)) ⟨a, c, ht⟩ h1
    | firm v' s' d' =>
      have key : ∀ l : List Nat, (List.rec (motive := fun _ => Bool) true (fun t _ ih => bif' (stK F y t fun F => firmK X F B y t K) ih false) l : Bool) = true → ∀ t ∈ l, (stK F y t fun F => firmK X F B y t K) = true := by
        intro l; induction l with
        | nil => intro _ t h; cases h
        | cons a l ih => intro h t ht; have h := bif_and h; rcases List.mem_cons.1 ht with e | e; exact e ▸ h.1; exact ih h.2 t e
      have h1 := key _ hr.2 _ (fcode_mem v' s' d')
      rw [stK_eq] at h1
      rw [← ht]
      exact fm _ _ (h.setF hy (by rw [ht]; rfl)) (by rw [ht]; rfl) (fcode_ge ..) h1
  · cases ht : W.ty y with
    | slide a c =>
      rw [hf, ht] at hr
      rw [← ht]
      exact sl _ h ⟨a, c, ht⟩ hr
    | firm v' s' d' =>
      have h2 := fcode_ge v' s' d'
      rw [ht] at hf
      have e0 : Nat.beq (nth 0 F y) 0 = false := by rw [hf]; exact beq_ne (by simp only [vcode]; omega)
      have e1 : Nat.beq (nth 0 F y) 1 = false := by rw [hf]; exact beq_ne (by simp only [vcode]; omega)
      rw [e0, e1] at hr
      rw [← ht]
      exact fm _ _ h (by rw [hf, ht]) (by rw [hf]; exact h2) hr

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

/-- **배치의 한 걸음은 `trav` 가 모두 살핀다.** -/
theorem trav_ok (hT : TabOk T N H) {c : Nat} {v s d : Bool} {y : Nat} (hc : c < 5) (h : Cs T N H W X F B) (hy : (W.J v c).nxt s d c = some y) (hr : trav T N X F B c v s d K = true) :
    y < 5 ∧ ∃ X' F' B', Cs T N H W X' F' B' ∧ K.at' X' F' B' (W.at' y v s d) ((W.ty y).out v s d true) = true := by
  have hself := h.ok.self v c hc
  have hym := rail_nxt_mem hy
  have hy5 : y < 5 := (h.ok.ok v c hc).lt y hym
  refine ⟨hy5, ?_⟩
  have hJ : W.J v y = W.J v c := h.ok.line v c y hc hym
  have ne0 : (W.J v c).l ≠ [] := fun e => by rw [e] at hself; cases hself
  obtain ⟨i, hi⟩ := rix_of hT (h.ok.ok v c hc) ne0
  -- y 의 차례를 꺼낸다
  unfold trav at hr
  rw [frc_eq, frc_eq, frc_eq] at hr
  have ec : Nat.add (ax v) c = 5 * v.toNat + c := by rw [ax_eq]; rfl
  have ey : Nat.add (ax v) y = 5 * v.toNat + y := by rw [ax_eq]; rfl
  have er : ∀ y, Nat.add (Nat.add (Nat.add (Bool.rec (motive := fun _ => Nat) 0 50 s) (Bool.rec (motive := fun _ => Nat) 0 25 d)) (Nat.mul 5 c)) y = 50 * s.toNat + 25 * d.toNat + 5 * c + y := by intro y; cases s <;> cases d <;> rfl
  have mono : ∀ y b, trvB N X F B c v s d K T (Nat.add (ax v) c) (nth 0 X (Nat.add (ax v) c)) (Nat.add (Nat.add (Bool.rec (motive := fun _ => Nat) 0 50 s) (Bool.rec (motive := fun _ => Nat) 0 25 d)) (Nat.mul 5 c)) y b = true → b = true := by
    intro y b hab
    unfold trvB at hab
    rw [frc_eq, frc_eq] at hab
    generalize emp _ = e at hab
    cases e with
    | false => exact (bif_and hab).2
    | true => exact hab
  have pick : ∀ l : List Nat, (List.rec (motive := fun _ => Bool) true (fun y _ ih => trvB N X F B c v s d K T (Nat.add (ax v) c) (nth 0 X (Nat.add (ax v) c)) (Nat.add (Nat.add (Bool.rec (motive := fun _ => Nat) 0 50 s) (Bool.rec (motive := fun _ => Nat) 0 25 d)) (Nat.mul 5 c)) y ih) l : Bool) = true →
      ∀ y ∈ l, ∃ b, trvB N X F B c v s d K T (Nat.add (ax v) c) (nth 0 X (Nat.add (ax v) c)) (Nat.add (Nat.add (Bool.rec (motive := fun _ => Nat) 0 50 s) (Bool.rec (motive := fun _ => Nat) 0 25 d)) (Nat.mul 5 c)) y b = true := by
    intro l; induction l with
    | nil => intro _ y h; cases h
    | cons a l ih =>
      intro h y hy
      rcases List.mem_cons.1 hy with e | e
      · subst e; exact ⟨_, h⟩
      · exact ih (mono _ _ h) y e
  have hm : y ∈ [0, 1, 2, 3, 4] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨b, hb⟩ := pick _ hr y hm
  unfold trvB at hb
  rw [frc_eq, frc_eq, ec, ey, er] at hb
  have hZ : ∀ j, Rix T N H (W.J v c) j → (Nat.land (Nat.land (nth 0 X (5 * v.toNat + c)) (nth 0 T (50 * s.toNat + 25 * d.toNat + 5 * c + y))) (nth 0 X (5 * v.toNat + y))).testBit j = true := by
    intro j hj
    rw [land_bit, land_bit, h.x v c hc j hj, hj.nx s d c y hself hy, h.x v y hy5 j (hJ ▸ hj)]; rfl
  generalize hZe : Nat.land (Nat.land (nth 0 X (5 * v.toNat + c)) (nth 0 T (50 * s.toNat + 25 * d.toNat + 5 * c + y))) (nth 0 X (5 * v.toNat + y)) = Z at hb hZ
  rw [emp_false hi.i0 (hZ i hi)] at hb
  have hb := (bif_and hb).1
  rw [frc_eq, stK_eq, stK_eq] at hb
  have hZ' : ∀ j, Rix T N H (W.J v c) j → (salt Z).testBit j = true := fun j hj => by rw [salt_bit hj.i0]; exact hZ j hj
  have h1 := (h.setX hc hZ').setX (v := v) hy5 (by rw [hJ]; exact hZ')
  by_cases hyc : y = c
  · subst hyc
    rw [show Nat.beq y y = true from Nat.beq_refl y] at hb
    obtain ⟨F', B', h2, h3⟩ := arr_ok hy5 h1 hb
    exact ⟨_, F', B', h2, h3⟩
  · rw [beq_ne hyc] at hb
    simp only [frc_eq, stK_eq] at hb
    have ec' : Nat.add (ax (!v)) c = 5 * (!v).toNat + c := by rw [ax_eq]; rfl
    have ey' : Nat.add (ax (!v)) y = 5 * (!v).toNat + y := by rw [ax_eq]; rfl
    rw [ec', ey'] at hb
    have cr := h.ok.cross v c y hc (fun e => hyc e.symm) hym
    have cr' : c ∉ (W.J (!v) y).l.map Prod.fst := fun hm => cr (by have := h.ok.line (!v) y c hy5 hm; rw [this]; exact h.ok.self _ _ hy5)
    have hP : ∀ j, Rix T N H (W.J (!v) c) j → (Nat.land (nth 0 ((X.set (5 * v.toNat + c) (salt Z)).set (5 * v.toNat + y) (salt Z)) (5 * (!v).toNat + c)) (nth 0 N y)).testBit j = true := fun j hj => by
      rw [land_bit, h1.x _ c hc j hj, hj.no y hy5 cr]; rfl
    have hQ : ∀ j, Rix T N H (W.J (!v) y) j → (Nat.land (nth 0 ((X.set (5 * v.toNat + c) (salt Z)).set (5 * v.toNat + y) (salt Z)) (5 * (!v).toNat + y)) (nth 0 N c)).testBit j = true := fun j hj => by
      rw [land_bit, h1.x _ y hy5 j hj, hj.no c hc cr']; rfl
    obtain ⟨j1, hj1⟩ := rix_of hT (h.ok.ok (!v) c hc) (fun e => by have := h.ok.self (!v) c hc; rw [e] at this; cases this)
    obtain ⟨j2, hj2⟩ := rix_of hT (h.ok.ok (!v) y hy5) (fun e => by have := h.ok.self (!v) y hy5; rw [e] at this; cases this)
    rw [emp_false hj1.i0 (hP j1 hj1), emp_false hj2.i0 (hQ j2 hj2)] at hb
    have h2 := (h1.setX hc (Z := salt _) (fun j hj => by rw [salt_bit hj.i0]; exact hP j hj)).setX (v := !v) hy5 (Z := salt _) (fun j hj => by rw [salt_bit hj.i0]; exact hQ j hj)
    obtain ⟨F', B', h3, h4⟩ := arr_ok hy5 h2 hb
    exact ⟨_, F', B', h3, h4⟩

end
end Aheui
#print axioms Aheui.trav_ok
