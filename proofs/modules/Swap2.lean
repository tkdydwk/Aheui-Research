import Hold
import Rack
/-! # `나` 와 `파`: 숫자를 알아보려면 버려야 한다
  큐에 있는 숫자는 한 벌뿐이다. `ㅃ` 이 만든 사본은 맨 앞에 붙어 있고, `나` 로 ±1 이 아닌 값과 나누면 그 숫자는 없어지며 다시 나오지 않는다.
  그래서 두 숫자 a, b 의 자리만 바꾼 두 입력은, a 나 b 가 없어지기 전까지 똑같이 움직인다. 정답은 같으므로 그 전에 a 나 b 를 찍으면 한쪽이 틀린다. -/
namespace Aheui
open Wall

/-- a 와 b 를 맞바꾼다. 부호는 그대로이다. -/
def sw (a b v : Int) : Int := if v = a then b else if v = b then a else if v = -a then -b else if v = -b then -a else v
abbrev tk (a b v : Int) : Prop := v.natAbs = a.natAbs ∨ v.natAbs = b.natAbs

/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 나 파 -/
def Odw (o : Op) : Prop := o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel 21 ∨ o = .div ∨ o = .swap

/-- 크기가 x 인 값의 수 -/
def cn (x : Nat) (S : List Int) : Nat := S.countP fun v => decide (v.natAbs = x)
theorem cn_app {x S R} : cn x (S ++ R) = cn x S + cn x R := List.countP_append ..
theorem cn_cons {x v S} : cn x (v :: S) = cn x S + if v.natAbs = x then 1 else 0 := by unfold cn; rw [List.countP_cons]; simp
theorem cn_zero {x S} : cn x S = 0 ↔ ∀ v ∈ S, v.natAbs ≠ x := by unfold cn; rw [List.countP_eq_zero]; simp

/-- 맨 앞의 여벌을 빼면 크기가 a, b 인 값은 하나씩이다. l 은 큐, S 는 큐와 남은 입력을 이은 것이다. -/
def U2 (a b : Int) (l S : List Int) : Prop := ∃ j p R, S = List.replicate j p ++ R ∧ (j = 0 ∨ j + 1 ≤ l.length ∧ ∃ R', R = p :: R') ∧ cn a.natAbs R ≤ 1 ∧ cn b.natAbs R ≤ 1

variable {a b : Int}

theorem U2.of {l S} (h1 : cn a.natAbs S ≤ 1) (h2 : cn b.natAbs S ≤ 1) : U2 a b l S := ⟨0, 0, S, rfl, .inl rfl, h1, h2⟩
theorem U2.tail {x l S} (h : U2 a b (x :: l) (x :: S)) : U2 a b l S := by
  obtain ⟨j, p, R, h1, h2, h3, h4⟩ := h
  rcases j with _ | j
  · simp only [List.replicate_zero, List.nil_append] at h1; subst h1
    rw [cn_cons] at h3 h4; exact .of (by omega) (by omega)
  · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1
    rcases h2 with h2 | ⟨h2, h5⟩
    · omega
    · exact ⟨j, p, R, h1.2, .inr ⟨by simpa using h2, h5⟩, h3, h4⟩
theorem U2.dup {x l S} (h : U2 a b (x :: l) (x :: S)) : U2 a b (x :: x :: l) (x :: x :: S) := by
  obtain ⟨j, p, R, h1, h2, h3, h4⟩ := h
  rcases j with _ | j
  · simp only [List.replicate_zero, List.nil_append] at h1; subst h1
    exact ⟨1, x, x :: S, rfl, .inr ⟨by simp, S, rfl⟩, h3, h4⟩
  · have hp : p = x := by simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1; exact h1.1.symm
    subst hp
    rcases h2 with h2 | ⟨h2, h5⟩
    · omega
    · exact ⟨j+2, p, R, by rw [List.replicate_succ, List.cons_append, ← h1], .inr ⟨by simp at h2 ⊢; omega, h5⟩, h3, h4⟩
theorem U2.grow {l l' S} (h : U2 a b l S) (hl : l.length ≤ l'.length) : U2 a b l' S := by
  obtain ⟨j, p, R, h1, h2, h3, h4⟩ := h
  exact ⟨j, p, R, h1, h2.imp id fun h => ⟨by omega, h.2⟩, h3, h4⟩
/-- 큐의 끝에 다른 값을 넣는다. -/
theorem U2.ins {t u z} (h : U2 a b t (t ++ u)) (hz : ¬ tk a b z) : U2 a b (t ++ [z]) (t ++ z :: u) := by
  obtain ⟨j, p, R, h1, h2, h3, h4⟩ := h
  have hz' : z.natAbs ≠ a.natAbs ∧ z.natAbs ≠ b.natAbs := not_or.1 hz
  rcases h2 with rfl | ⟨h2, R', rfl⟩
  · simp only [List.replicate_zero, List.nil_append] at h1; subst h1
    rw [cn_app] at h3 h4
    exact .of (by rw [cn_app, cn_cons, if_neg hz'.1]; omega) (by rw [cn_app, cn_cons, if_neg hz'.2]; omega)
  · obtain ⟨t', e1, e2⟩ := split_rep (j := j) (a := p) h1 (by omega)
    rcases t' with _ | ⟨x, t'⟩
    · rw [e1] at h2; simp only [List.append_nil, List.length_replicate] at h2; omega
    · simp only [List.cons_append, List.cons.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      refine ⟨j, x, x :: (t' ++ z :: u), by rw [e1]; simp, .inr ⟨by simp; omega, _, rfl⟩, ?_, ?_⟩
      · rw [cn_cons, cn_app] at h3 ⊢; rw [cn_cons, if_neg hz'.1]; omega
      · rw [cn_cons, cn_app] at h4 ⊢; rw [cn_cons, if_neg hz'.2]; omega
/-- 맨 앞의 둘이 다르면 여벌이 없다. -/
theorem U2.two {p q l S} (h : U2 a b l (p :: q :: S)) (hpq : p ≠ q) : cn a.natAbs (p :: q :: S) ≤ 1 ∧ cn b.natAbs (p :: q :: S) ≤ 1 := by
  obtain ⟨j, x, R, h1, h2, h3, h4⟩ := h
  rcases j with _ | j
  · simp only [List.replicate_zero, List.nil_append] at h1; subst h1; exact ⟨h3, h4⟩
  · exfalso
    rcases h2 with h2 | ⟨_, R', rfl⟩
    · omega
    · rw [rep_snoc] at h1; rcases j with _ | j <;> simp [List.replicate_succ] at h1 <;> exact hpq (h1.1.trans h1.2.1.symm)

theorem dv_tab : ∀ p < 115, ∀ q < 115, p = 56 ∨ p = 57 ∨ p = 58 ∨ ((((q : Nat) : Int) - 57).fdiv (((p : Nat) : Int) - 57)).natAbs ≤ 29 := by decide +kernel
theorem dv_big {p q : Int} (hp : p.natAbs ≤ 57) (hq : q.natAbs ≤ 57) (h0 : p ≠ 0) (h1 : p.natAbs ≠ 1) : (q.fdiv p).natAbs ≤ 29 := by
  have := dv_tab (p + 57).toNat (by omega) (q + 57).toNat (by omega)
  rw [show (((p + 57).toNat : Nat) : Int) - 57 = p by omega, show (((q + 57).toNat : Nat) : Int) - 57 = q by omega] at this
  omega
theorem dv_one {q : Int} (hq : q.natAbs ≤ 57) : q.fdiv 1 = q ∧ q.fdiv (-1) = -q := by
  have t : ∀ n < 115, (((n : Nat) : Int) - 57).fdiv 1 = ((n : Nat) : Int) - 57 ∧ (((n : Nat) : Int) - 57).fdiv (-1) = -(((n : Nat) : Int) - 57) := by decide
  have := t (q + 57).toNat (by omega)
  rwa [show (((q + 57).toNat : Nat) : Int) - 57 = q by omega] at this
theorem dv_self {q : Int} (hq : q.natAbs ≤ 57) (h0 : q ≠ 0) : q.fdiv q = 1 := by
  have t : ∀ n < 115, n = 57 ∨ (((n : Nat) : Int) - 57).fdiv (((n : Nat) : Int) - 57) = 1 := by decide
  have := (t (q + 57).toNat (by omega)).resolve_left (by omega)
  rwa [show (((q + 57).toNat : Nat) : Int) - 57 = q by omega] at this

variable {w : Int → Int} {g : List (List Char)}

section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Odw (fetch g k))
include hw hok

/-- 없어진 숫자는 다시 나오지 않는다. -/
theorem gone2 {c : Char} (hc : 49 ≤ c.toNat ∧ c.toNat ≤ 57) : ∀ n k l i T, (∀ v ∈ l, v.natAbs ≤ 57 ∧ v.natAbs ≠ c.toNat) → (∀ x ∈ i, x.toNat ≤ 57 ∧ x ≠ c) → veval w g n k 21 l i = some T → c ∉ T := by
  intro n; induction n with
  | zero => intro k l i T _ _ h; cases h
  | succ n ih =>
    intro k l i T hl hi h
    have go : ∀ {f o l' i'}, vexec w (fetch g k) 21 l i = .ok f o 21 l' i' → c ∉ o → (∀ v ∈ l', v.natAbs ≤ 57 ∧ v.natAbs ≠ c.toNat) → (∀ x ∈ i', x.toNat ≤ 57 ∧ x ≠ c) → c ∉ T := by
      intro f o l' i' e ho h1 h2
      obtain ⟨y, e1, rfl⟩ := veval_ok e h
      simp [ho, ih _ _ _ _ h1 h2 e1]
    have n0 : c ∉ ([] : List Char) := by simp
    have snoc : ∀ {v : Int} {l' : List Int}, (v.natAbs ≤ 57 ∧ v.natAbs ≠ c.toNat) → (∀ x ∈ l', x.natAbs ≤ 57 ∧ x.natAbs ≠ c.toNat) → ∀ x ∈ ins 21 v l', x.natAbs ≤ 57 ∧ x.natAbs ≠ c.toNat := by
      intro v l' h1 h2 x hx
      rcases in_ins.1 hx with hx | hx
      · rw [hx]; exact h1
      · exact h2 x hx
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact go (f := true) (by rw [e]; rfl) n0 hl hi
    · simp only [veval, e, vexec] at h; cases h; simp
    · cases l with
      | nil => exact go (f := false) (by rw [e]; rfl) n0 hl hi
      | cons a t =>
        refine go (f := true) (by rw [e]; rfl) (fun hm => ?_) (fun v hv => hl v (by simp [hv])) hi
        have := chr_code (v := a) (c := c) (by omega) (List.mem_singleton.1 hm).symm
        have := (hl a (by simp)).2; omega
    · cases l with
      | nil => exact go (f := false) (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (f := true) (by rw [e]; rfl) n0 (fun v hv => hl v (by simp [hv])) hi
    · cases l with
      | nil => exact go (f := false) (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (f := decide (a ≠ 0)) (by rw [e]; rfl) n0 (fun v hv => hl v (by simp [hv])) hi
    · cases i with
      | nil => exact go (f := true) (by rw [e]; rfl) n0 (snoc (by omega) hl) hi
      | cons d r =>
        have := hi d (by simp)
        refine go (f := true) (by rw [e]; rfl) n0 (snoc ⟨by omega, fun h => this.2 (Char.ext (UInt32.toNat_inj.1 (show d.toNat = c.toNat by omega)))⟩ hl) (fun x hx => hi x (by simp [hx]))
    · cases l with
      | nil => exact go (f := false) (by rw [e]; rfl) n0 hl hi
      | cons a t => exact go (f := true) (by rw [e]; rfl) n0 (fun v hv => hl v (by simpa using hv)) hi
    · exact go (f := true) (by rw [e]; rfl) n0 hl hi
    · rcases l with _ | ⟨p, _ | ⟨q, t⟩⟩
      · exact go (f := false) (by rw [e]; rfl) n0 hl hi
      · exact go (f := false) (by rw [e]; rfl) n0 hl hi
      · have hp := hl p (by simp); have hq := hl q (by simp)
        by_cases h0 : p = 0
        · simp only [veval, e, h0, vexec, vbin, binFun, if_true] at h; cases h
        · refine go (f := true) (l' := ins 21 (w (q.fdiv p)) t) (by rw [e]; simp only [vexec, vbin, binFun, if_neg h0]) n0 (snoc ?_ fun x hx => hl x (by simp [hx])) hi
          have := div_small hp.1 hq.1 h0
          rw [hw _ (by omega) (by omega)]; omega
    · rcases l with _ | ⟨p, _ | ⟨q, t⟩⟩
      · exact go (f := false) (by rw [e]; rfl) n0 hl hi
      · exact go (f := false) (by rw [e]; rfl) n0 hl hi
      · exact go (f := true) (by rw [e]; rfl) n0 (fun x hx => hl x (by simp only [List.mem_cons] at hx ⊢; rcases hx with h | h | h <;> simp [h])) hi
end


section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Odw (fetch g k)) {ca cb : Char} (ha : 50 ≤ ca.toNat ∧ ca.toNat ≤ 57) (hb : 50 ≤ cb.toNat ∧ cb.toNat ≤ 57) (hab : ca.toNat ≠ cb.toNat)
include hw hok ha hb hab

/-- 두 숫자의 자리만 바꾼 두 실행은 같은 답을 찍을 수 없다. -/
theorem pair_no : ∀ n n' k l i i' T T' v v', cds i' = (cds i).map (sw ca.toNat cb.toNat) → (∀ x ∈ l ++ cds i, x.natAbs ≤ 57) → U2 ca.toNat cb.toNat l (l ++ cds i) →
    T ++ nlv v = T' ++ nlv v' → (∀ c ∈ T, c.toNat ≤ 57) → ca ∈ T → cb ∈ T → veval w g n k 21 l i = some T → veval w g n' k 21 (l.map (sw ca.toNat cb.toNat)) i' = some T' → False := by
  intro n; induction n with
  | zero => intro n' k l i i' T T' v v' _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro n' k l i i' T T' v v' hi hV hU hT hc hA hB h h'
    rcases n' with _ | n'
    · cases h'
    -- 두 숫자가 다 있는 동안만 보면 된다
    have dead : ∀ {n k l i T}, (∀ x ∈ l ++ cds i, x.natAbs ≤ 57) → ca ∈ T → cb ∈ T → veval w g n k 21 l i = some T → ¬ ((∀ x ∈ l ++ cds i, x.natAbs ≠ ca.toNat) ∨ ∀ x ∈ l ++ cds i, x.natAbs ≠ cb.toNat) := by
      intro n k l i T h1 h2 h3 h4 h5
      have cv : ∀ (c : Char), (∀ x ∈ l ++ cds i, x.natAbs ≠ c.toNat) → (∀ v ∈ l, v.natAbs ≤ 57 ∧ v.natAbs ≠ c.toNat) ∧ ∀ x ∈ i, x.toNat ≤ 57 ∧ x ≠ c := fun c h => by
        refine ⟨fun v hv => ⟨h1 v (by simp [hv]), h v (by simp [hv])⟩, fun x hx => ?_⟩
        have hm : ((x.toNat : Nat) : Int) ∈ l ++ cds i := List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)
        have q1 := h1 _ hm; have q2 := h _ hm
        exact ⟨by omega, fun e => by subst e; omega⟩
      rcases h5 with h5 | h5
      · exact gone2 hw hok (c := ca) (by omega) _ _ _ _ _ (cv ca h5).1 (cv ca h5).2 h4 h2
      · exact gone2 hw hok (c := cb) (by omega) _ _ _ _ _ (cv cb h5).1 (cv cb h5).2 h4 h3
    have swk : ∀ {x : Int}, ¬ tk (ca.toNat : Int) cb.toNat x → sw ca.toNat cb.toNat x = x := fun {x} h => by unfold sw; split; omega; split; omega; split; omega; split; omega; rfl
    have swz : ∀ x : Int, x = 0 ↔ sw ca.toNat cb.toNat x = 0 := fun x => by unfold sw; split; omega; split; omega; split; omega; split <;> omega
    -- 나란히 한 걸음
    have go : ∀ {f l1 i1 i1'}, vexec w (fetch g k) 21 l i = .ok f [] 21 l1 i1 → vexec w (fetch g k) 21 (l.map (sw ca.toNat cb.toNat)) i' = .ok f [] 21 (l1.map (sw ca.toNat cb.toNat)) i1' →
        cds i1' = (cds i1).map (sw ca.toNat cb.toNat) → (∀ x ∈ l1 ++ cds i1, x.natAbs ≤ 57) → U2 ca.toNat cb.toNat l1 (l1 ++ cds i1) → False := fun e1 e2 h1 h2 h3 => by
      obtain ⟨y, r1, r2⟩ := veval_ok e1 h; obtain ⟨y', r1', r2'⟩ := veval_ok e2 h'
      rw [List.nil_append] at r2 r2'; subst r2; subst r2'
      exact ih _ _ _ _ _ _ _ _ _ h1 h2 h3 hT hc hA hB r1 r1'
    -- 숫자 하나가 없어진 걸음
    have die : ∀ {f l1 i1}, vexec w (fetch g k) 21 l i = .ok f [] 21 l1 i1 → (∀ x ∈ l1 ++ cds i1, x.natAbs ≤ 57) → ((∀ x ∈ l1 ++ cds i1, x.natAbs ≠ ca.toNat) ∨ ∀ x ∈ l1 ++ cds i1, x.natAbs ≠ cb.toNat) → False := fun e1 h1 h2 => by
      obtain ⟨y, r1, r2⟩ := veval_ok e1 h
      rw [List.nil_append] at r2; subst r2
      exact dead h1 hA hB r1 h2
    have same : ∀ {f}, vexec w (fetch g k) 21 l i = .ok f [] 21 l i → vexec w (fetch g k) 21 (l.map (sw ca.toNat cb.toNat)) i' = .ok f [] 21 (l.map (sw ca.toNat cb.toNat)) i' → False := fun e1 e2 => go e1 e2 hi hV hU
    have m1 : ¬ tk (ca.toNat : Int) cb.toNat (-1) := by omega
    have Vt : ∀ {x t}, l = x :: t → ∀ y ∈ t ++ cds i, y.natAbs ≤ 57 := fun e y hy => hV y (by rw [e, List.cons_append]; exact List.mem_cons_of_mem _ hy)
    have Ut : ∀ {x t}, l = x :: t → U2 ca.toNat cb.toNat t (t ++ cds i) := fun e => by rw [e, List.cons_append] at hU; exact hU.tail
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact same (f := true) (by rw [e]; rfl) (by rw [e]; rfl)
    · simp only [veval, e, vexec] at h; cases h; cases hA
    · rcases hl : l with _ | ⟨x, t⟩
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · obtain ⟨y, r1, rfl⟩ := veval_ok (f := true) (o := [chr x]) (s' := 21) (l' := t) (i' := i) (by rw [e, hl]; rfl) h
        obtain ⟨y', r1', rfl⟩ := veval_ok (f := true) (o := [chr (sw ca.toNat cb.toNat x)]) (s' := 21) (l' := t.map (sw ca.toNat cb.toNat)) (i' := i') (by rw [e, hl]; rfl) h'
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hT
        have c57 := hc (chr x) (by simp)
        have hx : x = (chr x).toNat := chr_code (by omega) rfl
        have hx' : sw ca.toNat cb.toNat x = (chr x).toNat := chr_code (by omega) hT.1.symm
        have nt : ¬ tk (ca.toNat : Int) cb.toNat x := fun ht => by
          rw [← hx] at hx'; unfold sw at hx'
          split at hx'; omega; split at hx'; omega; split at hx'; omega; split at hx' <;> omega
        have keep : ∀ {c : Char}, (c = ca ∨ c = cb) → c ∈ [chr x] ++ y → c ∈ y := fun h1 h2 => by
          rcases List.mem_cons.1 h2 with q | q
          · exfalso; apply nt; rw [hx, ← q]; rcases h1 with h1 | h1 <;> subst h1
            · exact .inl rfl
            · exact .inr rfl
          · exact q
        exact ih _ _ _ _ _ _ _ _ _ hi (Vt hl) (Ut hl) hT.2 (fun c h => hc c (by simp [h])) (keep (.inl rfl) hA) (keep (.inr rfl) hB) r1 r1'
    · rcases hl : l with _ | ⟨x, t⟩
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · exact go (f := true) (l1 := t) (by rw [e, hl]; rfl) (by rw [e, hl]; rfl) hi (Vt hl) (Ut hl)
    · rcases hl : l with _ | ⟨x, t⟩
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · refine go (f := decide (x ≠ 0)) (l1 := t) (by rw [e, hl]; rfl) ?_ hi (Vt hl) (Ut hl)
        rw [e, hl, show decide (x ≠ 0) = decide (sw ca.toNat cb.toNat x ≠ 0) from decide_eq_decide.2 (not_congr (swz x))]; rfl
    · rcases hc' : i with _ | ⟨c, r⟩
      · have hi0 : i' = [] := by rw [hc'] at hi; simpa [cds] using hi
        subst hc'; subst hi0
        have l0 : ∀ l : List Int, l ++ cds [] = l := fun l => by simp [cds]
        rw [l0] at hV hU
        refine go (f := true) (l1 := l ++ [-1]) (i1 := []) (i1' := []) (by rw [e]; rfl) (by rw [e, List.map_append, List.map_cons, List.map_nil, swk m1]; rfl) rfl ?_ ?_
        · rw [l0]; intro x hx
          rcases List.mem_append.1 hx with q | q
          · exact hV x q
          · rw [List.mem_singleton.1 q]; decide
        · have := U2.ins (t := l) (u := []) (z := -1) (by rw [List.append_nil]; exact hU) m1
          rw [l0]; exact this
      · rcases i' with _ | ⟨c', r'⟩
        · rw [hc'] at hi; simp [cds] at hi
        · rw [hc'] at hi; simp only [cds, List.map_cons, List.cons.injEq] at hi
          refine go (f := true) (l1 := l ++ [(c.toNat : Int)]) (i1 := r) (i1' := r') (by rw [e, hc']; rfl) (by rw [e, List.map_append, List.map_cons, List.map_nil, ← hi.1]; rfl) hi.2 ?_ ?_
          · intro x hx; exact hV x (by rw [hc']; simpa [cds] using hx)
          · have : U2 ca.toNat cb.toNat (l ++ [(c.toNat : Int)]) (l ++ cds i) := hU.grow (by simp)
            rw [hc'] at this; simpa [cds] using this
    · rcases hl : l with _ | ⟨x, t⟩
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · refine go (f := true) (l1 := x :: x :: t) (by rw [e, hl]; rfl) (by rw [e, hl]; rfl) hi (fun y hy => hV y (by rw [hl]; simpa using hy)) ?_
        rw [hl] at hU; exact hU.dup
    · exact same (f := true) (by rw [e]; rfl) (by rw [e]; rfl)
    · rcases hl : l with _ | ⟨p, _ | ⟨q, t⟩⟩
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · have vp := hV p (by rw [hl]; simp); have vq := hV q (by rw [hl]; simp)
        by_cases h0 : p = 0
        · simp only [veval, e, hl, h0, vexec, vbin, binFun, if_true] at h; cases h
        have h0' : sw ca.toNat cb.toNat p ≠ 0 := fun h => h0 ((swz p).2 h)
        have ds := div_small vp vq h0
        have ex1 : vexec w (fetch g k) 21 l i = .ok true [] 21 (t ++ [q.fdiv p]) i := by
          rw [e, hl]; simp only [vexec, vbin, binFun, if_neg h0]; rw [hw _ (by omega) (by omega)]; rfl
        have Vz : ∀ z : Int, z.natAbs ≤ 57 → ∀ x ∈ (t ++ [z]) ++ cds i, x.natAbs ≤ 57 := fun z hz x hx => by
          rw [List.append_assoc] at hx
          rcases List.mem_append.1 hx with r | r
          · exact hV x (by rw [hl]; simp [r])
          · rcases List.mem_cons.1 r with r | r
            · rw [r]; exact hz
            · exact hV x (List.mem_append_right _ r)
        have asc : ∀ z : Int, (t ++ [z]) ++ cds i = t ++ z :: cds i := fun z => by simp
        have hU2 := hU; rw [hl, List.cons_append, List.cons_append] at hU2
        by_cases hpq : p = q
        · -- 같은 값끼리 나누면 1 이다
          have ss : ∀ {x : Int}, x.natAbs ≤ 57 → x ≠ 0 → x.fdiv x = 1 := dv_self
          subst hpq
          have n1 : ¬ tk (ca.toNat : Int) cb.toNat 1 := by omega
          rw [ss vp h0] at ex1
          have vs : (sw ca.toNat cb.toNat p).natAbs ≤ 57 := by unfold sw; split; omega; split; omega; split; omega; split <;> omega
          refine go ex1 ?_ hi (Vz 1 (by decide)) (by rw [asc]; exact hU2.tail.tail.ins n1)
          rw [e, hl]; simp only [List.map_cons, vexec, vbin, binFun, if_neg h0', ss vs h0', hw 1 (by omega) (by omega), List.map_append, List.map_nil, swk n1]; rfl
        · have cnt := hU2.two hpq
          rw [cn_cons, cn_cons, cn_cons, cn_cons] at cnt
          have abA : (ca.toNat : Int).natAbs = ca.toNat := rfl
          have abB : (cb.toNat : Int).natAbs = cb.toNat := rfl
          -- x 가 없어졌다
          have none : ∀ c : Char, cn (c.toNat : Int).natAbs (t ++ cds i) = 0 → (q.fdiv p).natAbs ≠ c.toNat → ∀ x ∈ (t ++ [q.fdiv p]) ++ cds i, x.natAbs ≠ c.toNat := fun c h1 h2 x hx => by
            rw [asc] at hx
            rcases List.mem_append.1 hx with r | r
            · exact cn_zero.1 h1 x (by simp [r])
            · rcases List.mem_cons.1 r with r | r
              · rw [r]; exact h2
              · exact cn_zero.1 h1 x (by simp [r])
          by_cases p1 : p.natAbs = 1
          · -- ±1 로 나누면 그대로 뒤로 간다
            have pn : ¬ tk (ca.toNat : Int) cb.toNat p := by omega
            have sneg : ∀ x : Int, sw ca.toNat cb.toNat (-x) = -(sw ca.toNat cb.toNat x) := fun x => by
              unfold sw
              by_cases x1 : x = ca.toNat
              · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos x1]
              by_cases x2 : x = cb.toNat
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg x1, if_pos x2]
              by_cases x3 : x = -ca.toNat
              · rw [if_pos (by omega), if_neg x1, if_neg x2, if_pos x3]; omega
              by_cases x4 : x = -cb.toNat
              · rw [if_neg (by omega), if_pos (by omega), if_neg x1, if_neg x2, if_neg x3, if_pos x4]; omega
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg x1, if_neg x2, if_neg x3, if_neg x4]
            have vs : (sw ca.toNat cb.toNat q).natAbs ≤ 57 := by unfold sw; split; omega; split; omega; split; omega; split <;> omega
            have hz : (q.fdiv p).natAbs = q.natAbs ∧ (sw ca.toNat cb.toNat q).fdiv p = sw ca.toNat cb.toNat (q.fdiv p) := by
              rcases (by omega : p = 1 ∨ p = -1) with r | r
              · rw [r, (dv_one vq).1, (dv_one vs).1]; exact ⟨rfl, rfl⟩
              · rw [r, (dv_one vq).2, (dv_one vs).2, sneg]; exact ⟨by omega, rfl⟩
            have qa : (sw ca.toNat cb.toNat (q.fdiv p)).natAbs ≤ 57 := by rw [← hz.2]; exact (div_small vp vs h0).1
            refine go ex1 ?_ hi (Vz _ ds.1) ?_
            · rw [e, hl]; simp only [List.map_cons, vexec, vbin, binFun, swk pn, if_neg h0, hz.2, List.map_append, List.map_nil]
              rw [hw _ (by omega) (by omega)]; rfl
            · rw [asc]
              refine .of ?_ ?_ <;> rw [cn_app, cn_cons, hz.1]
              · have := cnt.1; rw [cn_app] at this; omega
              · have := cnt.2; rw [cn_app] at this; omega
          · have db := dv_big vp vq h0 p1
            by_cases tp : tk (ca.toNat : Int) cb.toNat p
            · refine die ex1 (Vz _ ds.1) ?_
              rcases tp with tp | tp
              · exact .inl (none ca (by rw [if_pos tp] at cnt; omega) (by omega))
              · exact .inr (none cb (by rw [if_pos tp] at cnt; omega) (by omega))
            · by_cases tq : tk (ca.toNat : Int) cb.toNat q
              · refine die ex1 (Vz _ ds.1) ?_
                rcases tq with tq | tq
                · exact .inl (none ca (by rw [if_pos tq] at cnt; omega) (by omega))
                · exact .inr (none cb (by rw [if_pos tq] at cnt; omega) (by omega))
              · have nz : ¬ tk (ca.toNat : Int) cb.toNat (q.fdiv p) := by omega
                refine go ex1 ?_ hi (Vz _ ds.1) (by rw [asc]; exact hU2.tail.tail.ins nz)
                rw [e, hl]; simp only [List.map_cons, vexec, vbin, binFun, swk tp, swk tq, if_neg h0, hw _ (show -1000 ≤ q.fdiv p by omega) (by omega), List.map_append, List.map_nil, swk nz]; rfl
    · rcases hl : l with _ | ⟨p, _ | ⟨q, t⟩⟩
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · subst hl; exact same (f := false) (by rw [e]; rfl) (by rw [e]; rfl)
      · have Vs : ∀ x ∈ (q :: p :: t) ++ cds i, x.natAbs ≤ 57 := fun x hx => hV x (by rw [hl]; simp only [List.cons_append, List.mem_cons] at hx ⊢; rcases hx with r | r | r <;> simp [r])
        refine go (f := true) (l1 := q :: p :: t) (by rw [e, hl]; rfl) (by rw [e, hl]; rfl) hi Vs ?_
        rw [hl] at hU
        by_cases hpq : p = q
        · rw [hpq] at hU ⊢; exact hU
        · have c : cn (ca.toNat : Int).natAbs (p :: q :: (t ++ cds i)) ≤ 1 ∧ cn (cb.toNat : Int).natAbs (p :: q :: (t ++ cds i)) ≤ 1 := hU.two hpq
          have pq : ∀ x, cn x (q :: p :: (t ++ cds i)) = cn x (p :: q :: (t ++ cds i)) := fun x => by simp only [cn_cons]; omega
          exact .of (l := q :: p :: t) (S := q :: p :: (t ++ cds i)) (by rw [pq]; exact c.1) (by rw [pq]; exact c.2)
end


/-! ### 입력 -/

/-- 두 숫자가 모두 없는 수. 음수를 먼저 적는다. -/
def padp (c d : Char) : List Int := (((List.range 917).map fun n : Nat => (n : Int) - 917) ++ (List.range 1000).map fun n : Nat => (n : Int)).filter fun v => decide (v ≠ 100 ∧ c ∉ showInt v ∧ d ∉ showInt v)
def digs : List Char := ['2', '3', '4', '5', '6', '7', '8', '9']
theorem padp_ok : ∀ c ∈ digs, ∀ d ∈ digs, c ≠ d → 899 ≤ (padp c d).length ∧ ((padp c d).head?.getD 0) ≤ -700 ∧ ((padp c d).take 10).countP neg = 10 := by decide +kernel
theorem digs_ok : ∀ c ∈ digs, (50 ≤ c.toNat ∧ c.toNat ≤ 57) ∧ showInt ((c.toNat : Int) - 48) = [c] := by decide

/-- 짧은 줄에 없는 숫자가 둘은 있다. -/
theorem fresh2 {rl : List Char} (h : rl.length ≤ 5) : ∃ c ∈ digs, ∃ d ∈ digs, c ≠ d ∧ c ∉ rl ∧ d ∉ rl := by
  apply Classical.byContradiction; intro hn
  have one : ∀ c ∈ digs, c ∉ rl → ∀ d ∈ digs, d ∈ c :: rl := fun c hc h1 d hd => by
    apply Classical.byContradiction; intro h2
    simp only [List.mem_cons, not_or] at h2
    exact hn ⟨c, hc, d, hd, fun e => h2.1 e.symm, h1, h2.2⟩
  by_cases hc : ∃ c ∈ digs, c ∉ rl
  · obtain ⟨c, hc, h1⟩ := hc
    have := nd_le digs (c :: rl) (by decide) (one c hc h1)
    simp [digs] at this; omega
  · have := nd_le digs rl (by decide) fun d hd => Classical.byContradiction fun h => hc ⟨d, hd, h⟩
    simp [digs] at this; omega

theorem padp_pad {c d : Char} (hc : c ∈ digs) (hd : d ∈ digs) (hcd : c ≠ d) : Pad [(c.toNat : Int) - 48, (d.toNat : Int) - 48] (padp c d) ∧ ∀ v ∈ padp c d, c ∉ showInt v ∧ d ∉ showInt v := by
  obtain ⟨h1, h2, h3⟩ := padp_ok c hc d hd hcd
  obtain ⟨c1, c2⟩ := digs_ok c hc; obtain ⟨d1, d2⟩ := digs_ok d hd
  have hne : c.toNat ≠ d.toNat := fun e => hcd (Char.ext (UInt32.toNat_inj.1 e))
  have mem : ∀ v ∈ padp c d, (-917 ≤ v ∧ v ≤ 1000) ∧ v ≠ 100 ∧ c ∉ showInt v ∧ d ∉ showInt v := fun v hv => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hv
    refine ⟨?_, by simpa using b⟩
    rcases List.mem_append.1 a with a | a
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 a; have := List.mem_range.1 hn; omega
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 a; have := List.mem_range.1 hn; omega
  refine ⟨⟨by simp, h1, ?_, h3, fun v hv => ?_, pads_nd, ?_, fun v hv => ?_⟩, fun v hv => (mem v hv).2.2⟩
  · generalize padp c d = P at h1 h2
    rcases P with _ | ⟨z, Q⟩
    · simp at h1
    · exact ⟨z, Q, rfl, h2⟩
  · have := mem v hv; exact ⟨by omega, by omega, this.2.1⟩
  · simp; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by omega, by omega, fun h => (mem _ h).2.2.1 (by rw [c2]; simp)⟩
    · exact ⟨by omega, by omega, fun h => (mem _ h).2.2.2 (by rw [d2]; simp)⟩

/-- 두 글자가 모두 남아 있다. -/
def bab (c d : Char) : Base := ⟨fun T => c ∈ T ∧ d ∈ T, fun h a => ⟨h.subset a.1, h.subset a.2⟩⟩

/-- **산술이 `나` 뿐이면 `파` 를 함께 써도 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 이다. 한글은 2^20 자까지 된다. -/
theorem no_div_swap {src : List Char} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Odw (fetch (rows src) k)) : False := by
  have hokw : ∀ k, Okw [.div] (fetch (rows src) k) := fun k => by
    rcases hok k with e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> simp [Okw, Okn, Okay, arith]
  obtain ⟨A, rl, c, o, k, pA, h2, h3, h57, hcut⟩ := cut_in h hc hokw
  obtain ⟨x, hx, y, hy, hxy, xr, yr⟩ := fresh2 h3
  obtain ⟨x1, x2⟩ := digs_ok x hx; obtain ⟨y1, y2⟩ := digs_ok y hy
  obtain ⟨P, Pm⟩ := padp_pad hx hy hxy
  have P' : Pad [(y.toNat : Int) - 48, (x.toNat : Int) - 48] (padp x y) :=
    ⟨by simp, P.lp, P.hd, P.ng, P.rg, P.nd, by have := P.nm; simp at this ⊢; omega, fun v hv => P.rm v (by simp at hv ⊢; exact hv.symm)⟩
  have hne : x.toNat ≠ y.toNat := fun e => hxy (Char.ext (UInt32.toNat_inj.1 e))
  letI := bab x y
  have hb : ∀ M : List Int, (x.toNat : Int) - 48 ∈ M → (y.toNat : Int) - 48 ∈ M → ∀ {v} (L : List Int) T, L.Pairwise (· ≤ ·) → (∀ z ∈ M, z ∈ L) → T ++ nlv v = text L → (bab x y).P T := by
    intro M m1 m2 v L T _ hm e
    have one : ∀ {c : Char}, 50 ≤ c.toNat → showInt ((c.toNat : Int) - 48) = [c] → (c.toNat : Int) - 48 ∈ M → c ∈ T := fun {c} c1 c2 m => by
      have : c ∈ T ++ nlv v := by
        rw [e]; exact List.mem_flatMap.2 ⟨_, hm _ m, List.mem_append_left _ (by rw [c2]; simp)⟩
      rcases List.mem_append.1 this with h | h
      · exact h
      · exfalso; cases v <;> simp [nlv] at h; subst h; exact absurd c1 (by decide)
    exact ⟨one x1.1 x2 m1, one y1.1 y2 m2⟩
  obtain ⟨n, T, a1, a2, _, v, a3⟩ := use_in h hokw pA h2 hcut P (hb _ (by simp) (by simp))
  obtain ⟨n', T', b1, _, _, v', b3⟩ := use_in h hokw pA h2 hcut P' (hb _ (by simp) (by simp))
  have hS : sort (xs6 [(x.toNat : Int) - 48, (y.toNat : Int) - 48] (padp x y) A true) = sort (xs6 [(y.toNat : Int) - 48, (x.toNat : Int) - 48] (padp x y) A true) := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Int.le_antisymm h1 h2) (srt_pw _) (srt_pw _) (((srt_perm _).trans ?_).trans (srt_perm _).symm)
    unfold xs6
    exact .append_left _ (.append_right _ (.swap ..))
  have hT : T ++ nlv v = T' ++ nlv v' := by
    have : (o ++ T) ++ nlv v = (o ++ T') ++ nlv v' := by rw [a3, b3, hS]
    simpa [List.append_assoc] using this
  have tc : ∀ c ∈ T, c.toNat ≤ 57 := fun c hc => by
    refine (text_rng (L := sort (xs6 [(x.toNat : Int) - 48, (y.toNat : Int) - 48] (padp x y) A true)) (fun v hv => ?_) c ?_).2
    · exact (xs6_valid (e := true) P pA).2.2.1 v ((srt_perm _).mem_iff.1 hv)
    · rw [← a3]; simp [hc]
  -- 두 입력은 두 숫자의 자리만 다르다
  generalize hYs : text ((padp x y).take (900 - [(x.toNat : Int) - 48, (y.toNat : Int) - 48].length - A.length)) ++ text [zz true] = Ys at a1
  have hYs' : text ((padp x y).take (900 - [(y.toNat : Int) - 48, (x.toNat : Int) - 48].length - A.length)) ++ text [zz true] = Ys := hYs
  rw [hYs'] at b1
  have t1 : text [(x.toNat : Int) - 48, (y.toNat : Int) - 48] = [x, '\n', y, '\n'] := by simp [text, x2, y2]
  have t2 : text [(y.toNat : Int) - 48, (x.toNat : Int) - 48] = [y, '\n', x, '\n'] := by simp [text, x2, y2]
  rw [t1] at a1; rw [t2] at b1
  have far : ∀ c ∈ rl ++ Ys, c.toNat ≤ 57 ∧ c ≠ x ∧ c ≠ y := fun c hc => by
    have nl : ∀ z : Char, z.toNat < 50 → z.toNat ≤ 57 ∧ z ≠ x ∧ z ≠ y := fun z hz => ⟨by omega, fun e => by subst e; omega, fun e => by subst e; omega⟩
    rcases List.mem_append.1 hc with q | q
    · exact ⟨h57 c q, fun e => xr (e ▸ q), fun e => yr (e ▸ q)⟩
    · rw [← hYs] at q
      rcases List.mem_append.1 q with q | q
      · obtain ⟨z, hz, q'⟩ := List.mem_flatMap.1 q
        have hz := List.mem_of_mem_take hz
        have R := P.rg z hz
        rcases List.mem_append.1 q' with q' | q'
        · refine ⟨(text_rng (L := [z]) (fun u hu => by rw [List.mem_singleton.1 hu]; omega) c (by simp [text, q'])).2, fun e => (Pm z hz).1 (e ▸ q'), fun e => (Pm z hz).2 (e ▸ q')⟩
        · exact nl c (by rw [List.mem_singleton.1 q']; decide)
      · have : text [zz true] = ['-','1','0','0','0','\n'] := by decide
        rw [this] at q
        have g : ∀ z ∈ ['-','1','0','0','0','\n'], z.toNat < 50 := by decide
        exact nl c (g c q)
  have tl : ∀ {c p : Char}, c.toNat = p.toNat → c = p := fun h => Char.ext (UInt32.toNat_inj.1 h)
  have idm : ∀ L : List Char, (∀ c ∈ L, c ≠ x ∧ c ≠ y) → (cds L).map (sw x.toNat y.toNat) = cds L := fun L hL => by
    refine (List.map_congr_left (g := id) fun v hv => ?_).trans (List.map_id _)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    have := hL c hc
    have e1 : c.toNat ≠ x.toNat := fun e => this.1 (tl e); have e2 : c.toNat ≠ y.toNat := fun e => this.2 (tl e)
    show sw _ _ _ = (c.toNat : Int)
    unfold sw; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have cz : ∀ (p : Char) (L : List Char), (∀ c ∈ L, c ≠ p) → cn (p.toNat : Int).natAbs (cds L) = 0 := fun p L hL => cn_zero.2 fun v hv => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
    exact fun e => hL c hc (tl (by simpa using e))
  have nx : ('\n' : Char).toNat = 10 := by decide
  have cS : cds (rl ++ ([x, '\n', y, '\n'] ++ Ys)) = cds rl ++ ((x.toNat : Int) :: 10 :: (y.toNat : Int) :: 10 :: cds Ys) := by simp [cds, nx]
  have cS' : cds (rl ++ ([y, '\n', x, '\n'] ++ Ys)) = cds rl ++ ((y.toNat : Int) :: 10 :: (x.toNat : Int) :: 10 :: cds Ys) := by simp [cds, nx]
  refine pair_no nice_wrap64.small hok x1 y1 hne n n' k [] _ _ T T' v v' ?_ (fun u hu => ?_) (.of ?_ ?_) hT tc a2.zero.1 a2.zero.2 a1 b1
  · rw [cS, cS', List.map_append, idm rl fun c hc => (far c (by simp [hc])).2]
    simp only [List.map_cons]
    rw [idm Ys fun c hc => (far c (by simp [hc])).2]
    have e1 : sw x.toNat y.toNat x.toNat = y.toNat := by unfold sw; rw [if_pos rfl]
    have e2 : sw x.toNat y.toNat y.toNat = x.toNat := by unfold sw; rw [if_neg (by omega), if_pos rfl]
    have e3 : sw x.toNat y.toNat 10 = 10 := by unfold sw; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e1, e2, e3]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (show u ∈ cds _ from hu)
    have : c.toNat ≤ 57 := by
      rcases List.mem_append.1 hc with q | q
      · exact (far c (by simp [q])).1
      · simp only [List.cons_append, List.nil_append, List.mem_cons] at q
        rcases q with q | q | q | q | q
        · subst q; omega
        · subst q; decide
        · subst q; omega
        · subst q; decide
        · exact (far c (by simp [q])).1
    simpa using this
  · rw [List.nil_append, cS]; simp only [cn_app, cn_cons]
    rw [cz x rl fun c hc => (far c (by simp [hc])).2.1, cz x Ys fun c hc => (far c (by simp [hc])).2.1]
    simp [show ¬ 10 = x.toNat by omega, show ¬ y.toNat = x.toNat by omega]
  · rw [List.nil_append, cS]; simp only [cn_app, cn_cons]
    rw [cz y rl fun c hc => (far c (by simp [hc])).2.2, cz y Ys fun c hc => (far c (by simp [hc])).2.2]
    simp [show ¬ 10 = y.toNat by omega, hne]

end Aheui
#print axioms Aheui.no_div_swap
