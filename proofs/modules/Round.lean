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
theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  cases e : Nat.ble a b with
  | true => rw [decide_eq_true (Nat.le_of_ble_eq_true e)]
  | false => rw [decide_eq_false (fun h => by rw [Nat.ble_eq_true_of_le h] at e; cases e)]
theorem lnK_eq (c n) : lnK c n = lnC c n := by
  unfold lnK lnC
  rw [ble_dec]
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

def goK (T N : List Nat) (tb : Nat → Nat → Bool) (fuel : Nat) : (len rd h : Nat) → List Ent → Kt :=
  Nat.rec (motive := fun _ => (len rd h : Nat) → List Ent → Kt) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ ih len rd h past X F B c v s d ov os od => frc (kyK c v s d) fun key =>
      scanK tb key len h (frc (Nat.add rd (Bool.rec 0 1 (Nat.beq c 1))) fun rd => bif' (Nat.ble rd 17) (frc (lnK c len) fun n => bif' (Nat.beq n 0) true
        (frc (hK c h) fun h' => (fun f : Bool => trav T N X F B c ov os (Bool.rec (!od) od f) (ih n rd h' (.mk key len (!f) (bif' (Nat.beq c 2) f false) (bif' (Nat.beq c 0) f false) h :: past))) (Nat.ble (nC c) len))) false)
        past false false false) fuel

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
inductive Out (W : Wd) (tb : Nat → Nat → Bool) (p0 : Ps) : Prop where
  | dead {cs p} : W.Path p0 (fl cs 0) p → Ful (cs ++ [p.c]) 0 → (cs ++ [p.c]).length ≤ 60 → (cs ++ [p.c]).count 1 ≤ 17 → W.mv p (decide (nC p.c ≤ lnL cs 0)) = none → Out W tb p0
  | empty {cs p} : W.Path p0 (fl cs 0) p → Ful cs 0 → (cs ++ [p.c]).length ≤ 60 → (cs ++ [p.c]).count 1 ≤ 17 → lnC p.c (lnL cs 0) = 0 → Out W tb p0
  | lasso {u v p} : W.Path p0 (fl u 0) p → W.Path p (fl v (lnL u 0)) p → v ≠ [] → Ful (u ++ v) 0 → (u ++ v).length ≤ 60 → (u ++ v).count 1 ≤ 17 → Steady v (lnL u 0) →
      Idle (fl v (lnL u 0)) ∨ tb (cde u) (cde (u ++ v)) = true → Out W tb p0

variable {T N H : List Nat} {W : Wd} {X F B : List Nat} {tb : Nat → Nat → Bool} {p0 : Ps}

/-- 지나온 자리의 목록이 실제로 지나온 길을 적은 것이다 -/
inductive Bk (W : Wd) (p0 : Ps) : List Ent → List Nat → Ps → Prop where
  | nil : Bk W p0 [] [] p0
  | cons {l cs p p' f} : Bk W p0 l cs p → f = decide (nC p.c ≤ lnL cs 0) → W.mv p f = some p' →
      Bk W p0 (.mk (ky p) (lnL cs 0) (!f) (bif' (Nat.beq p.c 2) f false) (bif' (Nat.beq p.c 0) f false) (cde cs) :: l) (cs ++ [p.c]) p'

theorem Bk.path {l cs p} (h : Bk W p0 l cs p) : W.Path p0 (fl cs 0) p := by
  induction h with
  | nil => exact .nil
  | cons _ hf hm ih => rw [fl_app]; exact ih.app (by subst hf; exact .cons hm .nil)

theorem scan_ok {l cs p} (hB : Bk W p0 l cs p) : ∀ {w q k uf a b}, W.Path p (fl w (lnL cs 0)) q → (uf = false → ∀ x ∈ fl w (lnL cs 0), x.2 = true) → (a = false → ∀ x ∈ fl w (lnL cs 0), x.1 = 2 → x.2 = false) →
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

/-- **되풀이할 때까지 따라가기가 참이면, 그 상태와 맞는 배치는 모두 `Out` 이다.** -/
theorem go_ok (hT : TabOk T N H) : ∀ fuel {len rd h past X F B cs p o}, goK T N tb fuel len rd h past X F B p.c p.v p.s p.d o.1 o.2.1 o.2.2 = true → Cs T N H W X F B → Bk W p0 past cs p → p.c < 5 →
    o = (W.ty p.c).out p.v p.s p.d true → len = lnL cs 0 → rd = cs.count 1 → h = cde cs → Ful cs 0 → cs.length + fuel ≤ 60 → cs.count 1 ≤ 17 → Out W tb p0 := by
  intro fuel; induction fuel with
  | zero => intro len rd h past X F B cs p o hg; cases hg
  | succ fuel ih =>
    intro len rd h past X F B cs p o hg hC hB hp ho hlen hrd hh hpos hf h17
    have hg : (frc (kyK p.c p.v p.s p.d) fun key => scanK tb key len h (frc (Nat.add rd (Bool.rec 0 1 (Nat.beq p.c 1))) fun rd => bif' (Nat.ble rd 17) (frc (lnK p.c len) fun n => bif' (Nat.beq n 0) true
        (frc (hK p.c h) fun h' => (fun f : Bool => trav T N X F B p.c o.1 o.2.1 (Bool.rec (!o.2.2) o.2.2 f) (goK T N tb fuel n rd h' (.mk key len (!f) (bif' (Nat.beq p.c 2) f false) (bif' (Nat.beq p.c 0) f false) h :: past))) (Nat.ble (nC p.c) len))) false)
        past false false false) = true := hg
    rw [frc_eq] at hg
    subst hlen; subst hh; subst hrd
    have h0 := scan_ok hB (w := []) (q := p) (k := _) (uf := false) (a := false) (b := false) .nil (fun _ x hx => by cases hx) (fun _ x hx => by cases hx) (fun _ x hx => by cases hx) (by rw [List.append_nil]; exact hg)
    rcases h0 with hk | ⟨u, v, e, h1, h2, h3, h4, h5⟩
    · rw [frc_eq] at hk
      have hk := bif_and hk
      have hcnt : (cs ++ [p.c]).count 1 ≤ 17 := by
        have := Nat.le_of_ble_eq_true hk.1
        rw [List.count_append]
        cases e : Nat.beq p.c 1 with
        | true => rw [e] at this; rw [Nat.eq_of_beq_eq_true e]; exact this
        | false =>
          have : p.c ≠ 1 := fun h => by rw [h] at e; cases e
          simp [this]; exact h17
      have hle : (cs ++ [p.c]).length ≤ 60 := by simp; omega
      have hk := hk.2
      rw [frc_eq, lnK_eq] at hk
      cases hn : Nat.beq (lnC p.c (lnL cs 0)) 0 with
      | true => exact .empty hB.path hpos hle hcnt (Nat.eq_of_beq_eq_true hn)
      | false =>
        rw [hn, frc_eq] at hk
        have hn1 : 1 ≤ lnC p.c (lnL cs 0) := by
          rcases Nat.eq_zero_or_pos (lnC p.c (lnL cs 0)) with h | h
          · rw [h] at hn; cases hn
          · exact h
        have hpos' : Ful (cs ++ [p.c]) 0 := Ful_app.2 ⟨hpos, hn1, trivial⟩
        have hk : trav T N X F B p.c o.1 o.2.1 (Bool.rec (!o.2.2) o.2.2 (Nat.ble (nC p.c) (lnL cs 0))) (goK T N tb fuel (lnC p.c (lnL cs 0)) (Nat.add (cs.count 1) (Bool.rec 0 1 (Nat.beq p.c 1))) (hK p.c (cde cs))
          (.mk (kyK p.c p.v p.s p.d) (lnL cs 0) (!(Nat.ble (nC p.c) (lnL cs 0))) (bif' (Nat.beq p.c 2) (Nat.ble (nC p.c) (lnL cs 0)) false) (bif' (Nat.beq p.c 0) (Nat.ble (nC p.c) (lnL cs 0)) false) (cde cs) :: past)) = true := hk
        rw [ble_dec] at hk
        generalize hfe : decide (nC p.c ≤ lnL cs 0) = f at hk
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
            obtain ⟨hy5, X', F', B', hC', hk'⟩ := trav_ok hT hp hC hy hk
            have hc' : p'.c = y := by rw [← hm']; unfold Wd.at'; split <;> rfl
            rw [hm'] at hk'
            have hout : (W.ty y).out o.1 o.2.1 (Bool.rec (!o.2.2) o.2.2 f) true = (W.ty p'.c).out p'.v p'.s p'.d true := by
              rw [hc', ← hm']; unfold Wd.at'; cases e : W.ty y <;> simp [Vw.out]
            rw [hout] at hk'
            have hcn : Nat.add (cs.count 1) (Bool.rec 0 1 (Nat.beq p.c 1)) = (cs ++ [p.c]).count 1 := by
              rw [List.count_append]
              cases e : Nat.beq p.c 1 with
              | true => rw [Nat.eq_of_beq_eq_true e]; rfl
              | false => have : p.c ≠ 1 := fun h => by rw [h] at e; cases e
                         simp [this]
            refine ih hk' hC' (hB.cons hfe.symm hm) (by rw [hc']; exact hy5) rfl (by rw [lnL_app]; rfl) hcn (cde_snoc _ _).symm hpos' (by simp; omega) hcnt
    · rw [List.append_nil] at e; subst e
      exact .lasso h2 h3 h1 hpos (by omega) h17 h4 h5

end
end Aheui
#print axioms Aheui.go_ok
