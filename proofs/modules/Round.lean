import Scan
/-! # 되풀이할 때까지 따라가기
  빈 큐로 `밯` 에 온 때부터 `ㅊ` 이 0 을 보지 않는 동안의 길은 자리와 큐의 길이만으로 정해진다. `goK` 는 모든 배치에서 그 길을 따라가,
  큐가 비거나 같은 자리로 (길이가 같거나, 모자란 적 없이 길어져서) 돌아올 때까지 본다. 돌아왔을 때의 명령 순서가 `tb` 에 있어야 참이다. -/
namespace Aheui
noncomputable section

/-- 지나온 자리: 자리 번호, 길이, 모자라 튕겼는가, `다` 를 했는가, `ㅊ` 을 했는가, 그때까지의 명령 -/
inductive Ent where | mk (key len : Nat) (uf a b : Bool) (h : Nat)

def kyK (c : Nat) (v s d : Bool) : Nat := Nat.add (Nat.mul 8 c) (Nat.add (Bool.rec 0 4 v) (Nat.add (Bool.rec 0 2 s) (Bool.rec 0 1 d)))
def ky (p : Ps) : Nat := kyK p.c p.v p.s p.d
theorem ky_inj {p q : Ps} (h : ky p = ky q) : p = q := by
  obtain ⟨c, v, s, d⟩ := p; obtain ⟨c', v', s', d'⟩ := q
  have e : ∀ c (v s d : Bool), kyK c v s d = 8 * c + (4 * v.toNat + (2 * s.toNat + d.toNat)) := by intro c v s d; cases v <;> cases s <;> cases d <;> rfl
  unfold ky at h; simp only [e] at h
  have hv : v = v' ∧ s = s' ∧ d = d' ∧ c = c' := by cases v <;> cases v' <;> cases s <;> cases s' <;> cases d <;> cases d' <;> simp at h ⊢ <;> omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hv; rfl

/-- 명령열을 수 하나로. `상` 은 적지 않는다. -/
def hK (c h : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.mul 8 h) (Nat.succ c)) h (Nat.ble 4 c)
def cde (l : List Nat) : Nat := l.foldl (fun h c => hK c h) 0
theorem cde_snoc (l c) : cde (l ++ [c]) = hK c (cde l) := by unfold cde; rw [List.foldl_append]; rfl

def lnK (c n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) n (Nat.rec (motive := fun _ => Nat) (Nat.pred n) (fun c _ => Nat.rec (motive := fun _ => Nat) (Nat.succ n)
  (fun c _ => Nat.rec (motive := fun _ => Nat) (Nat.pred n) (fun c _ => Nat.rec (motive := fun _ => Nat) (Nat.succ n) (fun _ _ => n) c) c) c) c) (Nat.ble (nC c) n)
theorem lnK_eq (c n) : lnK c n = lnC c n := by
  unfold lnK lnC
  rw [ble_dec']
  by_cases h : nC c ≤ n
  · rw [decide_eq_true h, if_pos h]
    match c with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | k+4 => rfl
  · rw [decide_eq_false h, if_neg h]

/-- 지나온 자리를 새것부터 훑는다. 되풀이를 찾으면 거기서 답이 정해지고, 없으면 k 이다. -/
def scanK (tb : Nat → Nat → Bool) (key len h : Nat) (k : Bool) (l : List Ent) : Bool → Bool → Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool → Bool → Bool) (fun _ _ _ => k) (fun e _ ih uf a b => Ent.rec (motive := fun _ => Bool) (fun key' len' uf' a' b' h' =>
    let uf := bif' uf true uf'
    let a := bif' a true a'
    let b := bif' b true b'
    bif' (bif' (Nat.beq key' key) (bif' (Nat.beq len' len) true (bif' (Nat.ble len' len) (bif' uf false true) false)) false)
      (bif' (bif' a b false) (tb h' h) true) (ih uf a b)) e) l

/-- 같은 자리를 지난 적이 있는가 -/
def seenK (key : Nat) (l : List Ent) : Bool := List.rec (motive := fun _ => Bool) false (fun e _ ih => Ent.rec (motive := fun _ => Bool) (fun key' _ _ _ _ _ => bif' (Nat.beq key' key) true ih) e) l
/-- 되풀이를 찾았을 때 볼 것: 지나온 자리, 지금 자리의 번호, 배치에 대해 아는 것, 앞부분과 전체의 명령열 -/
abbrev TB := List Ent → Nat → (XA XB : List Nat) → (Z m F : Nat) → Bool → Nat → Nat → Bool
/-- 이어 갈 함수에 길이, 읽은 수, 명령열, 지나온 자리를 더한 것 -/
abbrev G2 := (len rd h : Nat) → List Ent → K2
def op4 (ih : G2) (T : List (List Nat)) (N : List Nat) (len rd h : Nat) (past : List Ent) (XA XB : List Nat) (Z m F c : Nat) (a ov os od : Bool) (key n : Nat) (f : Bool) : Bool :=
  frc (hK c h) fun h' => lv2 (ih n rd h' (.mk key len (!f) (bif' (Nat.beq c 2) f false) (bif' (Nat.beq c 0) f false) h :: past)) T N XA XB Z m F c a ov os (Bool.rec (!od) od f)
def op3 (ih : G2) (T : List (List Nat)) (N : List Nat) (len rd h : Nat) (past : List Ent) (XA XB : List Nat) (Z m F c : Nat) (a ov os od : Bool) (key : Nat) : Bool :=
  frc (Nat.add rd (Bool.rec 0 1 (Nat.beq c 1))) fun rd => bif' (Nat.ble rd 17) (frc (lnK c len) fun n => bif' (Nat.beq n 0) true (op4 ih T N len rd h past XA XB Z m F c a ov os od key n (Nat.ble (nC c) len))) false
/-- 한 자리. 처음 온 칸이면 되풀이를 찾지 않는다. -/
def stpG (ih : G2) (T : List (List Nat)) (N : List Nat) (tb : TB) : G2 := fun len rd h past XA XB Z m F c a v s d first ov os od => frc (kyK c v s d) fun key =>
      bif' first (op3 ih T N len rd h past XA XB Z m F c a ov os od key)
       (bif' (seenK key past) (scanK (tb past key XA XB Z m F a) key len h (op3 ih T N len rd h past XA XB Z m F c a ov os od key) past false false false) (op3 ih T N len rd h past XA XB Z m F c a ov os od key))
/-- 다음 칸과 떠나는 방향이 S 에 있을 때만 본다. 나머지는 다른 조각이 맡는다. -/
def sel2 (S : Nat) (ih : G2) : G2 := fun len rd h past XA XB Z m F y a v s d first ov os od =>
  bif' (Nat.testBit S (Nat.add (Nat.mul 8 y) (Nat.add (Bool.rec 0 4 ov) (Nat.add (Bool.rec 0 2 os) (Bool.rec 0 1 od))))) (ih len rd h past XA XB Z m F y a v s d first ov os od) true
def go2 (T : List (List Nat)) (N : List Nat) (tb : TB) (fuel : Nat) : G2 :=
  Nat.rec (motive := fun _ => G2) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ ih => stpG ih T N tb) fuel
/-- 탐색의 한 조각: 처음 몇 걸음은 path 가 정한 쪽으로만 간다 -/
def go2S (T : List (List Nat)) (N : List Nat) (tb : TB) (path : List Nat) : G2 :=
  List.rec (motive := fun _ => G2) (go2 T N tb 40) (fun S _ ih => stpG (sel2 S ih) T N tb) path

/-- 명령마다 큐가 비지 않았다 -/
def Ful : List Nat → Nat → Prop
  | [], _ => True
  | c :: l, n => 1 ≤ lnC c n ∧ Ful l (lnC c n)
theorem Ful_app : ∀ {l l' n}, Ful (l ++ l') n ↔ Ful l n ∧ Ful l' (lnL l n) := by
  intro l; induction l with
  | nil => intro l' n; simp [Ful, lnL]
  | cons c l ih => intro l' n; simp only [List.cons_append, Ful, lnL, ih, and_assoc]

/-- `다` 가 없거나 `ㅊ` 이 없다 (모자라 튕기는 것 말고는) -/
def Idle (l : List (Nat × Bool)) : Prop := (∀ x ∈ l, x.1 = 0 → x.2 = false) ∨ (∀ x ∈ l, x.1 = 2 → x.2 = false)

/-- 따라간 결과: 갈 칸이 없거나, 큐가 비거나, 되풀이한다 -/
inductive Out (W : Wd) (Q : List Nat → List Nat → Ps → Prop) (p0 : Ps) : Prop where
  | dead {cs p} : W.Path p0 (fl cs 0) p → Ful (cs ++ [p.c]) 0 → (cs ++ [p.c]).length ≤ 60 → (cs ++ [p.c]).count 1 ≤ 17 → W.mv p (decide (nC p.c ≤ lnL cs 0)) = none → Out W Q p0
  | empty {cs p} : W.Path p0 (fl cs 0) p → Ful cs 0 → (cs ++ [p.c]).length ≤ 60 → (cs ++ [p.c]).count 1 ≤ 17 → lnC p.c (lnL cs 0) = 0 → Out W Q p0
  | lasso {u v p} : W.Path p0 (fl u 0) p → W.Path p (fl v (lnL u 0)) p → v ≠ [] → Ful (u ++ v) 0 → (u ++ v).length ≤ 60 → (u ++ v).count 1 ≤ 17 → Steady v (lnL u 0) →
      Idle (fl v (lnL u 0)) ∨ Q u v p → Out W Q p0

variable {T : List (List Nat)} {N H : List Nat} {W : Wd} {tb : TB} {Q : List Nat → List Nat → Ps → Prop} {p0 : Ps}

/-- 지나온 자리의 목록이 실제로 지나온 길을 적은 것이다 -/
inductive Bk (W : Wd) (p0 : Ps) : List Ent → List Nat → Ps → Prop where
  | nil : Bk W p0 [] [] p0
  | cons {l cs p p' f} : Bk W p0 l cs p → f = decide (nC p.c ≤ lnL cs 0) → W.mv p f = some p' →
      Bk W p0 (.mk (ky p) (lnL cs 0) (!f) (bif' (Nat.beq p.c 2) f false) (bif' (Nat.beq p.c 0) f false) (cde cs) :: l) (cs ++ [p.c]) p'

theorem Bk.path {l cs p} (h : Bk W p0 l cs p) : W.Path p0 (fl cs 0) p := by
  induction h with
  | nil => exact .nil
  | cons _ hf hm ih => rw [fl_app]; exact ih.app (by subst hf; exact .cons hm .nil)

theorem scan_ok {tb : Nat → Nat → Bool} {l cs p} (hB : Bk W p0 l cs p) : ∀ {w q k uf a b}, W.Path p (fl w (lnL cs 0)) q → (uf = false → ∀ x ∈ fl w (lnL cs 0), x.2 = true) → (a = false → ∀ x ∈ fl w (lnL cs 0), x.1 = 2 → x.2 = false) →
    (b = false → ∀ x ∈ fl w (lnL cs 0), x.1 = 0 → x.2 = false) → scanK tb (ky q) (lnL (cs ++ w) 0) (cde (cs ++ w)) k l uf a b = true →
    k = true ∨ ∃ u v, cs ++ w = u ++ v ∧ v ≠ [] ∧ W.Path p0 (fl u 0) q ∧ W.Path q (fl v (lnL u 0)) q ∧ Steady v (lnL u 0) ∧ (Idle (fl v (lnL u 0)) ∨ tb (cde u) (cde (u ++ v)) = true) := by
  induction hB with
  | nil => intro w q k uf a b _ _ _ _ h; exact .inl h
  | @cons l cs p p' f hB hf hm ih =>
    intro w q k uf a b hp h1 h2 h3 h
    have hl : fl (p.c :: w) (lnL cs 0) = (p.c, f) :: fl w (lnL (cs ++ [p.c]) 0) := by rw [lnL_app]; subst hf; rfl
    have hp' : W.Path p (fl (p.c :: w) (lnL cs 0)) q := by rw [hl]; exact .cons hm hp
    have he : cs ++ [p.c] ++ w = cs ++ p.c :: w := by simp
    rw [he] at h
    have h : (bif' (bif' (Nat.beq (ky p) (ky q)) (bif' (Nat.beq (lnL cs 0) (lnL (cs ++ p.c :: w) 0)) true (bif' (Nat.ble (lnL cs 0) (lnL (cs ++ p.c :: w) 0)) (bif' (bif' uf true (!f)) false true) false)) false)
      (bif' (bif' (bif' a true (bif' (Nat.beq p.c 2) f false)) (bif' b true (bif' (Nat.beq p.c 0) f false)) false) (tb (cde cs) (cde (cs ++ p.c :: w))) true)
      (scanK tb (ky q) (lnL (cs ++ p.c :: w) 0) (cde (cs ++ p.c :: w)) k l (bif' uf true (!f)) (bif' a true (bif' (Nat.beq p.c 2) f false)) (bif' b true (bif' (Nat.beq p.c 0) f false)))) = true := h
    have g1 : (bif' uf true (!f)) = false → ∀ x ∈ fl (p.c :: w) (lnL cs 0), x.2 = true := fun e x hx => by
      rw [hl] at hx
      cases uf with
      | true => cases e
      | false =>
        have e : (!f) = false := e
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using e
        · exact h1 rfl x hx
    have g2 : (bif' a true (bif' (Nat.beq p.c 2) f false)) = false → ∀ x ∈ fl (p.c :: w) (lnL cs 0), x.1 = 2 → x.2 = false := fun e x hx hc => by
      rw [hl] at hx
      cases a with
      | true => cases e
      | false =>
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only at hc; rw [hc] at e; exact e
        · exact h2 rfl x hx hc
    have g3 : (bif' b true (bif' (Nat.beq p.c 0) f false)) = false → ∀ x ∈ fl (p.c :: w) (lnL cs 0), x.1 = 0 → x.2 = false := fun e x hx hc => by
      rw [hl] at hx
      cases b with
      | true => cases e
      | false =>
        rcases List.mem_cons.1 hx with rfl | hx
        · simp only at hc; rw [hc] at e; exact e
        · exact h3 rfl x hx hc
    rw [he]
    generalize hc : (bif' (Nat.beq (ky p) (ky q)) (bif' (Nat.beq (lnL cs 0) (lnL (cs ++ p.c :: w) 0)) true (bif' (Nat.ble (lnL cs 0) (lnL (cs ++ p.c :: w) 0)) (bif' (bif' uf true (!f)) false true) false)) false) = C at h
    cases C with
    | false => exact ih hp' g1 g2 g3 h
    | true =>
      right
      have hc := bif_and hc
      have hpq : p = q := ky_inj (Nat.eq_of_beq_eq_true hc.1)
      subst hpq
      refine ⟨cs, p.c :: w, rfl, by simp, hB.path, hp', ?_, ?_⟩
      · have hc2 := hc.2
        rw [lnL_app] at hc2
        cases e : Nat.beq (lnL cs 0) (lnL (p.c :: w) (lnL cs 0)) with
        | true => exact .inl (Nat.eq_of_beq_eq_true e).symm
        | false =>
          rw [e] at hc2
          have hc2 := bif_and hc2
          refine .inr ⟨Nat.le_of_ble_eq_true hc2.1, g1 ?_⟩
          have := hc2.2
          generalize (bif' uf true (!f)) = z at this ⊢
          cases z <;> first | rfl | cases this
      · generalize ha : (bif' a true (bif' (Nat.beq p.c 2) f false)) = A at h g2
        generalize hb : (bif' b true (bif' (Nat.beq p.c 0) f false)) = B at h g3
        cases A with
        | false => exact .inl (.inr (g2 rfl))
        | true => cases B with
          | false => exact .inl (.inl (g3 rfl))
          | true => exact .inr h

/-- 지금까지 따라온 것이 맞는 상태 -/
structure Now (T : List (List Nat)) (N H : List Nat) (W : Wd) (p0 : Ps) (len rd h : Nat) (past : List Ent) (XA XB : List Nat) (Z m F : Nat) (a : Bool) (p : Ps) (o : Bool × Bool × Bool) (cs : List Nat) : Prop where
  st : Cs T N H W XA XB Z m F a p.c
  bk : Bk W p0 past cs p
  ax : p.v = a ∨ p.v = false ∧ p.s = false ∧ p.d = false
  o : o = (W.ty p.c).out p.v p.s p.d true
  len : len = lnL cs 0
  rd : rd = cs.count 1
  h : h = cde cs
  ful : Ful cs 0
  r17 : cs.count 1 ≤ 17

/-- `tb` 가 참이면 그 되풀이에서 Q 가 성립한다 -/
def TbOk (T : List (List Nat)) (N H : List Nat) (W : Wd) (tb : TB) (Q : List Nat → List Nat → Ps → Prop) (p0 : Ps) : Prop := ∀ {len rd h past XA XB Z m F a p o cs u v},
  Now T N H W p0 len rd h past XA XB Z m F a p o cs → cs = u ++ v → tb past (ky p) XA XB Z m F a (cde u) (cde (u ++ v)) = true → Q u v p

/-- 한 자리: 이어 가는 함수 ih 가 다음 자리마다 옳으면 여기서도 옳다 -/
theorem stp_ok (hT : TabOk T N H) (hQ : TbOk T N H W tb Q p0) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) {ih : G2} {len rd h past XA XB Z m F a first p o cs}
    (hn : Now T N H W p0 len rd h past XA XB Z m F a p o cs) (h60 : cs.length < 60)
    (IH : ∀ {len' rd' h' past' XA' XB' Z' m' F' a' first' p' o'}, W.mv p (decide (nC p.c ≤ lnL cs 0)) = some p' → ih len' rd' h' past' XA' XB' Z' m' F' p'.c a' p'.v p'.s p'.d first' o'.1 o'.2.1 o'.2.2 = true →
      Now T N H W p0 len' rd' h' past' XA' XB' Z' m' F' a' p' o' (cs ++ [p.c]) → Out W Q p0)
    (hg : stpG ih T N tb len rd h past XA XB Z m F p.c a p.v p.s p.d first o.1 o.2.1 o.2.2 = true) : Out W Q p0 := by
  have hnow := hn
  obtain ⟨hC, hB, hax, ho, hlen, hrd, hh, hpos, h17⟩ := hn
  have hp := hC.hc
  have hg : (frc (kyK p.c p.v p.s p.d) fun key => bif' first (op3 ih T N len rd h past XA XB Z m F p.c a o.1 o.2.1 o.2.2 key)
       (bif' (seenK key past) (scanK (tb past key XA XB Z m F a) key len h (op3 ih T N len rd h past XA XB Z m F p.c a o.1 o.2.1 o.2.2 key) past false false false) (op3 ih T N len rd h past XA XB Z m F p.c a o.1 o.2.1 o.2.2 key))) = true := hg
  rw [frc_eq] at hg
  subst hlen; subst hh; subst hrd
  -- 되풀이를 찾았거나, 명령을 하고 이어 간다
  have h0 : op3 ih T N (lnL cs 0) (cs.count 1) (cde cs) past XA XB Z m F p.c a o.1 o.2.1 o.2.2 (kyK p.c p.v p.s p.d) = true ∨ Out W Q p0 := by
    cases first with
    | true => exact .inl hg
    | false =>
      have hg : (bif' (seenK (kyK p.c p.v p.s p.d) past) _ _) = true := hg
      cases e : seenK (kyK p.c p.v p.s p.d) past with
      | false => rw [e] at hg; exact .inl hg
      | true =>
        rw [e] at hg
        have h0 := scan_ok hB (w := []) (q := p) (k := _) (uf := false) (a := false) (b := false) .nil (fun _ x hx => by cases hx) (fun _ x hx => by cases hx) (fun _ x hx => by cases hx) (by rw [List.append_nil]; exact hg)
        rcases h0 with hk | ⟨u, v, e, h1, h2, h3, h4, h5⟩
        · exact .inl hk
        · rw [List.append_nil] at e; subst e
          exact .inr (.lasso h2 h3 h1 hpos (by omega) h17 h4 (h5.imp id fun h => hQ hnow rfl h))
  rcases h0 with hk | h0
  · unfold op3 at hk
    rw [frc_eq] at hk
    have hk := bif_and hk
    have hcn : Nat.add (cs.count 1) (Bool.rec 0 1 (Nat.beq p.c 1)) = (cs ++ [p.c]).count 1 := by
      rw [List.count_append]
      cases e : Nat.beq p.c 1 with
      | true => rw [Nat.eq_of_beq_eq_true e]; rfl
      | false => have : p.c ≠ 1 := fun h => by rw [h] at e; cases e
                 simp [this]
    have hcnt : (cs ++ [p.c]).count 1 ≤ 17 := by rw [← hcn]; exact Nat.le_of_ble_eq_true hk.1
    have hle : (cs ++ [p.c]).length ≤ 60 := by simp; omega
    have hk := hk.2
    rw [frc_eq, lnK_eq] at hk
    cases hn : Nat.beq (lnC p.c (lnL cs 0)) 0 with
    | true => exact .empty hB.path hpos hle hcnt (Nat.eq_of_beq_eq_true hn)
    | false =>
      rw [hn] at hk
      have hn1 : 1 ≤ lnC p.c (lnL cs 0) := by
        rcases Nat.eq_zero_or_pos (lnC p.c (lnL cs 0)) with h | h
        · rw [h] at hn; cases hn
        · exact h
      have hpos' : Ful (cs ++ [p.c]) 0 := Ful_app.2 ⟨hpos, hn1, trivial⟩
      have hk : op4 ih T N (lnL cs 0) (Nat.add (cs.count 1) (Bool.rec 0 1 (Nat.beq p.c 1))) (cde cs) past XA XB Z m F p.c a o.1 o.2.1 o.2.2 (kyK p.c p.v p.s p.d) (lnC p.c (lnL cs 0)) (Nat.ble (nC p.c) (lnL cs 0)) = true := hk
      unfold op4 at hk
      rw [frc_eq, ble_dec'] at hk
      generalize hfe : decide (nC p.c ≤ lnL cs 0) = f at hk IH
      have ho2 : (W.ty p.c).out p.v p.s p.d f = (o.1, o.2.1, (Bool.rec (!o.2.2) o.2.2 f : Bool)) := by
        rw [ho]; cases W.ty p.c <;> cases f <;> simp [Vw.out]
      cases hm : W.mv p f with
      | none => exact .dead hB.path hpos' hle hcnt (by rw [hfe]; exact hm)
      | some p' =>
        have hm' := hm
        unfold Wd.mv at hm'
        rw [ho2] at hm'; simp only at hm'
        cases hy : (W.J o.1 p.c).nxt o.2.1 (Bool.rec (!o.2.2) o.2.2 f) p.c with
        | none => rw [hy] at hm'; cases hm'
        | some y =>
          rw [hy] at hm'
          have hm' : W.at' y o.1 o.2.1 (Bool.rec (!o.2.2) o.2.2 f) = p' := Option.some.inj hm'
          obtain ⟨hy5, XA', XB', Z', m', F', first', hC', hk'⟩ := lv_ok hT hl hN hC hy hk
          have hc' : p'.c = y := by rw [← hm']; unfold Wd.at'; split <;> rfl
          rw [hm'] at hk'
          have hout : (W.ty y).out o.1 o.2.1 (Bool.rec (!o.2.2) o.2.2 f) true = (W.ty p'.c).out p'.v p'.s p'.d true := by
            rw [hc', ← hm']; unfold Wd.at'; cases e : W.ty y <;> simp [Vw.out]
          rw [hout] at hk'
          have hv' : p'.v = o.1 ∨ p'.v = false ∧ p'.s = false ∧ p'.d = false := by
            rw [← hm']; unfold Wd.at'; split
            · exact .inr ⟨rfl, rfl, rfl⟩
            · exact .inl rfl
          exact IH hm hk' ⟨by rw [hc']; exact hC', hB.cons hfe.symm hm, hv', rfl, by rw [lnL_app]; rfl, hcn, (cde_snoc _ _).symm, hpos', hcnt⟩
  · exact h0

/-- **되풀이할 때까지 따라가기가 참이면, 그 상태와 맞는 배치는 모두 `Out` 이다.** -/
theorem go_ok (hT : TabOk T N H) (hQ : TbOk T N H W tb Q p0) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) : ∀ fuel {len rd h past XA XB Z m F a first p o cs},
    Now T N H W p0 len rd h past XA XB Z m F a p o cs → cs.length + fuel ≤ 60 → go2 T N tb fuel len rd h past XA XB Z m F p.c a p.v p.s p.d first o.1 o.2.1 o.2.2 = true → Out W Q p0 := by
  intro fuel; induction fuel with
  | zero => intro len rd h past XA XB Z m F a first p o cs _ _ hg; cases hg
  | succ fuel ih =>
    intro len rd h past XA XB Z m F a first p o cs hn hf hg
    exact stp_ok hT hQ hl hN hn (by omega) (fun _ h1 h2 => ih h2 (by simp; omega) h1) hg

/-- 다음 자리의 번호: 칸과 떠나는 방향 -/
def Wd.cd (W : Wd) (p : Ps) : Nat := let o := (W.ty p.c).out p.v p.s p.d true; Nat.add (Nat.mul 8 p.c) (Nat.add (Bool.rec 0 4 o.1) (Nat.add (Bool.rec 0 2 o.2.1) (Bool.rec 0 1 o.2.2)))
/-- p 에서 길이 n 으로 떠난 길이 path 가 정한 쪽으로 간다 -/
def Hits (W : Wd) : List Nat → Ps → Nat → Prop
  | [], _, _ => True
  | S :: t, p, n => ∀ p', W.mv p (decide (nC p.c ≤ n)) = some p' → S.testBit (W.cd p') = true ∧ Hits W t p' (lnC p.c n)

theorem goS_ok (hT : TabOk T N H) (hQ : TbOk T N H W tb Q p0) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) : ∀ path {len rd h past XA XB Z m F a first p o cs},
    Now T N H W p0 len rd h past XA XB Z m F a p o cs → Hits W path p (lnL cs 0) → cs.length + path.length + 40 ≤ 60 → go2S T N tb path len rd h past XA XB Z m F p.c a p.v p.s p.d first o.1 o.2.1 o.2.2 = true → Out W Q p0 := by
  intro path; induction path with
  | nil => intro len rd h past XA XB Z m F a first p o cs hn _ hf hg; exact go_ok hT hQ hl hN 40 hn (by simpa using hf) hg
  | cons S t ih =>
    intro len rd h past XA XB Z m F a first p o cs hn hh hf hg
    simp only [List.length_cons] at hf
    refine stp_ok (ih := sel2 S (go2S T N tb t)) hT hQ hl hN hn (by omega) (fun {len' rd' h' past' XA' XB' Z' m' F' a' first' p' o'} hm h1 h2 => ?_) hg
    obtain ⟨h3, h4⟩ := hh p' hm
    have h1 : (bif' (Nat.testBit S (Nat.add (Nat.mul 8 p'.c) (Nat.add (Bool.rec 0 4 o'.1) (Nat.add (Bool.rec 0 2 o'.2.1) (Bool.rec 0 1 o'.2.2))))) (go2S T N tb t len' rd' h' past' XA' XB' Z' m' F' p'.c a' p'.v p'.s p'.d first' o'.1 o'.2.1 o'.2.2) true) = true := h1
    have e : Nat.testBit S (Nat.add (Nat.mul 8 p'.c) (Nat.add (Bool.rec 0 4 o'.1) (Nat.add (Bool.rec 0 2 o'.2.1) (Bool.rec 0 1 o'.2.2)))) = true := by rw [h2.o]; exact h3
    rw [e] at h1
    exact ih h2 (by rw [lnL_app]; exact h4) (by simp; omega) h1

/-! ### 조각들이 모든 경우를 덮는다 -/

def tl2 (k : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | [] :: ps => tl2 k ps
  | (A :: t) :: ps => if A.testBit k then t :: tl2 k ps else tl2 k ps
def cvr : Nat → List (List Nat) → Bool
  | 0, _ => false
  | n+1, ps => ps.any List.isEmpty || (List.range 40).all fun k => cvr n (tl2 k ps)
theorem tl2_mem {k t} : ∀ {ps : List (List Nat)}, t ∈ tl2 k ps → ∃ A, A :: t ∈ ps ∧ A.testBit k = true := by
  intro ps; induction ps with
  | nil => intro h; cases h
  | cons p ps ih =>
    intro h
    cases p with
    | nil => obtain ⟨A, h1, h2⟩ := ih h; exact ⟨A, List.mem_cons_of_mem _ h1, h2⟩
    | cons A u =>
      unfold tl2 at h
      split at h
      · rename_i hA
        rcases List.mem_cons.1 h with rfl | h
        · exact ⟨A, List.mem_cons_self .., hA⟩
        · obtain ⟨A, h1, h2⟩ := ih h; exact ⟨A, List.mem_cons_of_mem _ h1, h2⟩
      · obtain ⟨A, h1, h2⟩ := ih h; exact ⟨A, List.mem_cons_of_mem _ h1, h2⟩
theorem cvr_ne : ∀ {n ps}, cvr n ps = true → ∃ p, p ∈ ps := by
  intro n; induction n with
  | zero => intro ps h; cases h
  | succ n ih =>
    intro ps h
    unfold cvr at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, h1, _⟩ := List.any_eq_true.1 h; exact ⟨p, h1⟩
    · obtain ⟨t, ht⟩ := ih (List.all_eq_true.1 h 0 (by decide))
      obtain ⟨A, h1, _⟩ := tl2_mem ht; exact ⟨_, h1⟩
theorem at_c (W : Wd) (y v s d) : (W.at' y v s d).c = y := by unfold Wd.at'; split <;> rfl
theorem mv_lt {p p' f} (hW : W.Ok) (hp : p.c < 5) (h : W.mv p f = some p') : p'.c < 5 := by
  unfold Wd.mv at h; simp only at h
  cases e : (W.J ((W.ty p.c).out p.v p.s p.d f).1 p.c).nxt ((W.ty p.c).out p.v p.s p.d f).2.1 ((W.ty p.c).out p.v p.s p.d f).2.2 p.c with
  | none => rw [e] at h; cases h
  | some y =>
    rw [e] at h
    have : p'.c = y := by have h := Option.some.inj h; rw [← h]; exact at_c ..
    rw [this]; exact (hW.ok _ _ hp).lt y (rail_nxt_mem e)
theorem cvr_ok (hW : W.Ok) : ∀ {n ps p len}, p.c < 5 → cvr n ps = true → ∃ q ∈ ps, Hits W q p len := by
  intro n; induction n with
  | zero => intro ps p len _ h; cases h
  | succ n ih =>
    intro ps p len hp h
    unfold cvr at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, h1, h2⟩ := List.any_eq_true.1 h
      exact ⟨q, h1, by rw [List.isEmpty_iff.1 h2]; trivial⟩
    · cases e : W.mv p (decide (nC p.c ≤ len)) with
      | none =>
        obtain ⟨t, ht⟩ := cvr_ne (List.all_eq_true.1 h 0 (by decide))
        obtain ⟨A, h1, h2⟩ := tl2_mem ht
        exact ⟨_, h1, fun p' hm => by rw [e] at hm; cases hm⟩
      | some p' =>
        have hp' := mv_lt hW hp e
        have hc : W.cd p' < 40 := by
          unfold Wd.cd; simp only
          generalize (W.ty p'.c).out p'.v p'.s p'.d true = o
          obtain ⟨a, b, c⟩ := o
          cases a <;> cases b <;> cases c <;> show 8 * p'.c + _ < 40 <;> simp <;> omega
        obtain ⟨t, ht, hh⟩ := ih (len := lnC p.c len) hp' (List.all_eq_true.1 h _ (List.mem_range.2 hc))
        obtain ⟨A, h1, h2⟩ := tl2_mem ht
        exact ⟨_, h1, fun p2 hm => by rw [e] at hm; cases hm; exact ⟨h2, hh⟩⟩

/-! ### 시작 -/

/-- `밯` 의 모음: 0 이면 정해져 있고(가로의 앞쪽으로 떠난다), 1 이면 통과, 2 이면 반사 -/
def stF (s : Bool) (a : Nat) : Nat := Nat.mul 256 (Nat.rec (Bool.rec 6 8 s) (fun a _ => Nat.rec 20 (fun _ _ => 24) a) a)
/-- 시작의 한 조각 -/
def strt (T : List (List Nat)) (N H : List Nat) (tb : TB) (s : Bool) (a : Nat) (path : List Nat) : Bool :=
  go2S T N tb path 0 0 0 [] H H (nth 0 H 1) 2 (stF s a) 1 false false (Nat.rec false (fun _ _ => s) a) (Nat.rec false (fun _ _ => true) a) true false s (Nat.rec true (fun a _ => Nat.rec true (fun _ _ => false) a) a)
/-- 빈 큐로 `밯` 에 온 자리 -/
def Stt (W : Wd) (p : Ps) (s : Bool) (a : Nat) : Prop := match a with
  | 0 => W.ty 1 = .firm false s true ∧ p = ⟨1, false, false, false⟩
  | 1 => (∃ b, W.ty 1 = .slide false b) ∧ p = ⟨1, false, s, true⟩
  | _ => (∃ b, W.ty 1 = .slide true b) ∧ p = ⟨1, false, s, true⟩

theorem strt_ok (hT : TabOk T N H) (hQ : TbOk T N H W tb Q p0) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) (hH : H.length = 5) (hW : W.Ok) {s a} (ha : a < 3) (hs : Stt W p0 s a) {ps n}
    (hc : cvr n ps = true) (hall : ∀ q ∈ ps, q.length ≤ 20 ∧ strt T N H tb s a q = true) : Out W Q p0 := by
  have hc1 : p0.c = 1 := by match a, ha, hs with | 0, _, h => rw [h.2] | 1, _, h => rw [h.2] | 2, _, h => rw [h.2]
  obtain ⟨q, h1, h2⟩ := cvr_ok (len := 0) hW (by rw [hc1]; decide) hc
  obtain ⟨h3, h4⟩ := hall q h1
  have small : ∀ x z, x < 256 → z < 5 → fld (Nat.mul 256 x) z = if z = 1 then x else 0 := fun x z hx hz => by
    rw [fld_eq]; show 256 * x / 2^(8*z) % 256 = _
    match z, hz with
    | 0, _ => simp
    | 1, _ => simp; omega
    | 2, _ => simp; omega
    | 3, _ => simp; omega
    | 4, _ => simp; omega
  have mk : ∀ F o, Fok (W.ty 1) (fld F 1) → (∀ z, z < 5 → z ≠ 1 → fld F z = 0) → p0.v = false → o = (W.ty p0.c).out p0.v p0.s p0.d true →
      Now T N H W p0 0 0 0 [] H H (nth 0 H 1) 2 F false p0 o [] := fun F o hF hF0 hv ho => by
   have m1 : ∀ z, z < 5 → Nat.testBit 2 z = true → W.J false z = W.J false p0.c := by
     intro z hz hm; rw [hc1]
     match z, hz, hm with
     | 0, _, hm => cases hm
     | 1, _, _ => rfl
     | 2, _, hm => cases hm
     | 3, _, hm => cases hm
     | 4, _, hm => cases hm
   have m2 : ∀ z, z < 5 → Fok (W.ty z) (fld F z) := by
     intro z hz
     by_cases h : z = 1
     · subst h; exact hF
     · exact .inl (hF0 z hz h)
   exact ⟨⟨hW, by rw [hc1]; decide, hH, hH, fun z hz i hi => hi.has z (hW.self _ z hz), fun z hz i hi => hi.has z (hW.self _ z hz),
      fun i hi => by rw [hc1] at hi; exact hi.has 1 (hW.self _ 1 (by decide)),
      m1, m2⟩, .nil, .inl hv, ho, rfl, rfl, rfl, trivial, by simp⟩
  match a, ha, hs with
  | 0, _, ⟨e1, e2⟩ =>
    refine goS_ok hT hQ hl hN q (p := p0) (first := true) (o := (false, s, true)) (mk (stF s 0) _ ?_ ?_ (by rw [e2]) (by rw [hc1, e1]; rfl)) h2 (by simp; omega) (by rw [e2]; exact h4)
    · rw [e1]; refine .inr ?_; cases s <;> rfl
    · intro z hz hne; cases s <;> (show fld (Nat.mul 256 _) z = 0; rw [small _ z (by decide) hz, if_neg hne])
  | 1, _, ⟨⟨b, e1⟩, e2⟩ =>
    refine goS_ok hT hQ hl hN q (p := p0) (first := true) (o := (false, s, true)) (mk (stF s 1) _ ?_ ?_ (by rw [e2]) (by rw [hc1, e1, e2]; rfl)) h2 (by simp; omega) (by rw [e2]; exact h4)
    · rw [e1]; exact .inr ⟨1, 0, by show fld (Nat.mul 256 20) 1 = 20; rw [small 20 1 (by decide) (by decide), if_pos rfl], .inr rfl, .inl rfl⟩
    · intro z hz hne; show fld (Nat.mul 256 20) z = 0; rw [small 20 z (by decide) hz, if_neg hne]
  | 2, _, ⟨⟨b, e1⟩, e2⟩ =>
    refine goS_ok hT hQ hl hN q (p := p0) (first := true) (o := (false, s, false)) (mk (stF s 2) _ ?_ ?_ (by rw [e2]) (by rw [hc1, e1, e2]; rfl)) h2 (by simp; omega) (by rw [e2]; exact h4)
    · rw [e1]; exact .inr ⟨2, 0, by show fld (Nat.mul 256 24) 1 = 24; rw [small 24 1 (by decide) (by decide), if_pos rfl], .inr rfl, .inl rfl⟩
    · intro z hz hne; show fld (Nat.mul 256 24) z = 0; rw [small 24 z (by decide) hz, if_neg hne]

end
end Aheui
#print axioms Aheui.strt_ok
