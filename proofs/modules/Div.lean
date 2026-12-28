import Rigid
/-! # `나` 만 쓰는 코드의 한계
  나눗셈으로는 숫자 글자(48–57)를 새로 만들 수도, 큐에서 베낄 수도 없다. 큐에서 숫자 글자를 살려서 뒤로 보내는 길은
  바로 앞의 ±1 로 나누는 것뿐이다. 그래서 맨 앞에 나온 숫자 글자는 그 자리에서 출력되거나 사라진다. 코드의 길이와 상관없다. -/
namespace Aheui

/-! ### 유한한 계산 -/

def rng : List Int := (List.range 115).map (fun n : Nat => (n : Int) - 57)

theorem mem_rng {v : Int} (h : -57 ≤ v ∧ v ≤ 57) : v ∈ rng :=
  List.mem_map.2 ⟨(v + 57).toNat, List.mem_range.2 (by omega), by omega⟩

def okN (n b : Nat) : Bool := Nat.ble n 57 && (n != 54 || b == 54) && (n != 50 || b == 50)

def okD (b a : Int) : Bool :=
  a == 0 || match b.fdiv a with
    | .ofNat n => okN n b.natAbs
    | .negSucc n => okN (n+1) b.natAbs

theorem okN_spec {n b : Nat} (h : okN n b = true) : n ≤ 57 ∧ (n = 54 → b = 54) ∧ (n = 50 → b = 50) := by
  simp only [okN, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Nat.ble_eq] at h
  omega

set_option maxRecDepth 100000 in
theorem tab1 : (rng.all fun b => rng.all fun a => okD b a) = true := by decide +kernel

/-- 두 토큰의 값: `d` 는 6·7·8, `z` 는 1·3·4·5 -/
structure Asg where
  d : Fin 3
  z : Fin 4
  deriving DecidableEq

def Asg.val (a : Asg) : Bool → Int
  | false => 54 + (a.d.val : Int)
  | true => if a.z.val = 0 then 49 else 50 + (a.z.val : Int)

def sg (s : Bool) (v : Int) : Int := if s then -v else v

def tri (t : Bool) (i : Fin 3) : Asg := if t then ⟨0, ⟨i.val+1, by omega⟩⟩ else ⟨i, 2⟩

def col (f : Int → Int) (t : Bool) : Bool :=
  f ((tri t 0).val t) == f ((tri t 1).val t) || f ((tri t 1).val t) == f ((tri t 2).val t) 

set_option maxRecDepth 100000 in
theorem tab2 : (rng.all fun x => [false, true].all fun t => [false, true].all fun s =>
    col (fun v => x.fdiv (sg s v)) t && (x == 0 || x == 1 || x == -1 || col (fun v => (sg s v).fdiv x) t)) = true := by decide +kernel

theorem fdiv_ok {b a : Int} (hb : -57 ≤ b ∧ b ≤ 57) (ha : -57 ≤ a ∧ a ≤ 57) (h0 : a ≠ 0) :
    (-57 ≤ b.fdiv a ∧ b.fdiv a ≤ 57) ∧ (b.fdiv a = 54 ∨ b.fdiv a = -54 → b = 54 ∨ b = -54) ∧ (b.fdiv a = 50 ∨ b.fdiv a = -50 → b = 50 ∨ b = -50) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 tab1 b (mem_rng hb)) a (mem_rng ha)
  simp only [okD, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h h0
  · generalize b.fdiv a = q at h ⊢
    cases q with
    | ofNat n => have := okN_spec h; simp only [Int.ofNat_eq_natCast]; omega
    | negSucc n => have := okN_spec h; omega

/-! ### 큐의 값과 남은 입력을 토큰으로 적기 -/

inductive It where
  | c (v : Int)
  | t (b s : Bool)

inductive Sy where
  | c (ch : Char)
  | t (b : Bool)

def It.val (a : Asg) : It → Int
  | .c v => v
  | .t b s => sg s (a.val b)

def Sy.chr (a : Asg) : Sy → Char
  | .c ch => ch
  | .t b => Char.ofNat (a.val b).toNat

theorem all_asg {Q : Asg → Prop} (h : ∀ d z, Q ⟨d, z⟩) (a : Asg) : Q a := by cases a; exact h _ _

theorem chr_tok (a : Asg) (b : Bool) : (((Sy.t b).chr a).toNat : Int) = a.val b :=
  all_asg (Q := fun a => (((Sy.t b).chr a).toNat : Int) = a.val b) (by cases b <;> decide) a

theorem val_rng (a : Asg) (b : Bool) : 49 ≤ a.val b ∧ a.val b ≤ 56 :=
  all_asg (Q := fun a => 49 ≤ a.val b ∧ a.val b ≤ 56) (by cases b <;> decide) a

def nq (b : Bool) : List It → Nat
  | [] => 0
  | .c _ :: l => nq b l
  | .t b' _ :: l => (if b' = b then 1 else 0) + nq b l

def ni (b : Bool) : List Sy → Nat
  | [] => 0
  | .c _ :: l => ni b l
  | .t b' :: l => (if b' = b then 1 else 0) + ni b l

theorem nq_app (b l l') : nq b (l ++ l') = nq b l + nq b l' := by
  induction l with
  | nil => simp [nq]
  | cons x l ih => cases x <;> simp [nq, ih, Nat.add_assoc]

theorem tri_other (t : Bool) (i j : Fin 3) (b : Bool) (h : b ≠ t) : (tri t i).val b = (tri t j).val b := by
  cases t <;> cases b <;> simp at h <;> rfl

theorem tri_ne {t : Bool} {i j : Fin 3} (h : i ≠ j) : tri t i ≠ tri t j := by
  intro e; apply h
  cases t <;> simp [tri] at e <;> omega

theorem map_q {t : Bool} (i j : Fin 3) : ∀ {l : List It}, nq t l = 0 → l.map (It.val (tri t i)) = l.map (It.val (tri t j)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    cases x with
    | c v => simp only [List.map_cons, ih (by simpa [nq] using h)]; rfl
    | t b s =>
      simp only [nq] at h
      have hb : b ≠ t := by intro e; rw [if_pos e] at h; omega
      simp only [List.map_cons, ih (by omega), It.val, tri_other t i j b hb]

theorem map_i {t : Bool} (i j : Fin 3) : ∀ {l : List Sy}, ni t l = 0 → l.map (Sy.chr (tri t i)) = l.map (Sy.chr (tri t j)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    cases x with
    | c v => simp only [List.map_cons, ih (by simpa [ni] using h)]; rfl
    | t b =>
      simp only [ni] at h
      have hb : b ≠ t := by intro e; rw [if_pos e] at h; omega
      simp only [List.map_cons, ih (by omega), Sy.chr, tri_other t i j b hb]

/-! ### 답 -/

def xsOf (a : Asg) : List Int := [a.val false - 28, (a.val true - 48) * 10 + 4]
def Ans (a : Asg) (out : List Char) : Prop := Accept (xsOf a) out

theorem txt : ∀ (d : Fin 3) (z : Fin 4), (text (sort (xsOf ⟨d, z⟩))).length = 6 ∧
    (text (sort (xsOf ⟨d, z⟩))).head? = some (if z.val = 0 then '1' else '2') := by decide
theorem txt_inj : ∀ (d : Fin 3) (z : Fin 4) (d' : Fin 3) (z' : Fin 4), text (sort (xsOf ⟨d, z⟩)) = text (sort (xsOf ⟨d', z'⟩)) → d = d' ∧ z = z' := by
  decide +kernel

theorem ans_head {a out} (h : Ans a out) : out.head? = some (if a.z.val = 0 then '1' else '2') := by
  obtain ⟨d, z⟩ := a
  obtain ⟨h1, h2⟩ := txt d z
  rcases h with h | h
  · rw [h]; exact h2
  · rw [← h] at h1 h2
    cases out with
    | nil => simp at h1
    | cons c r => simpa using h2

theorem ans_inj {a b out} (h : Ans a out) (h' : Ans b out) : a = b := by
  obtain ⟨d, z⟩ := a; obtain ⟨d', z'⟩ := b
  have l1 := (txt d z).1; have l2 := (txt d' z').1
  have e : text (sort (xsOf ⟨d, z⟩)) = text (sort (xsOf ⟨d', z'⟩)) := by
    rcases h with h | h <;> rcases h' with h' | h'
    · rw [← h, ← h']
    · rw [← h] at l1; rw [← h'] at l2; simp at l2; omega
    · rw [← h] at l1; rw [← h'] at l2; simp at l1; omega
    · rw [← h, ← h']
  obtain ⟨e1, e2⟩ := txt_inj _ _ _ _ e
  rw [e1, e2]

/-! ### 모든 배정에서 함께 움직이는 실행 -/

variable {w : Int → Int} {g : List (List Char)}

def R1 (w : Int → Int) (g : List (List Char)) (a : Asg) (k : Ctl) (s : Nat) (L : List Int) (I : List Char) : Prop :=
  ∃ n out, veval w g n k s L I = some out ∧ Ans a out

theorem veval_step {n k s L I out f s' L' I'} (h : veval w g (n+1) k s L I = some out)
    (e : vexec w (fetch g k) s L I = .ok f [] s' L' I') : veval w g n (next g k f) s' L' I' = some out := by
  simp only [veval, e] at h
  cases h1 : veval w g n (next g k f) s' L' I' with
  | none => rw [h1] at h; cases h
  | some x => rw [h1] at h; simpa using h

theorem R1.step {a k s L I f s' L' I'} (h : R1 w g a k s L I)
    (e : vexec w (fetch g k) s L I = .ok f [] s' L' I') : R1 w g a (next g k f) s' L' I' := by
  obtain ⟨n, out, h, ha⟩ := h
  cases n with
  | zero => simp [veval] at h
  | succ n => exact ⟨n, out, veval_step h e, ha⟩

theorem R1.merge {a b k s L I} (h : R1 w g a k s L I) (h' : R1 w g b k s L I) : a = b := by
  obtain ⟨n, out, h, ha⟩ := h
  obtain ⟨n', out', h', ha'⟩ := h'
  have := veval_det _ _ _ _ _ _ _ _ h h'
  subst this; exact ans_inj ha ha'

theorem R1.print {a k s v L I} (hk : fetch g k = .printChr) (h : R1 w g a k s (v :: L) I) : Aheui.chr v = if a.z.val = 0 then '1' else '2' := by
  obtain ⟨n, out, h, ha⟩ := h
  have hd := ans_head ha
  cases n with
  | zero => simp [veval] at h
  | succ n =>
    simp only [veval, hk, vexec] at h
    cases h1 : veval w g n (next g k true) s L I with
    | none => rw [h1] at h; cases h
    | some x => rw [h1] at h; cases h; simpa using hd

theorem R1.halt {a k s L I} (hk : fetch g k = .halt) (h : R1 w g a k s L I) : False := by
  obtain ⟨n, out, h, ha⟩ := h
  have hd := ans_head ha
  cases n with
  | zero => simp [veval] at h
  | succ n => simp only [veval, hk, vexec] at h; cases h; simp at hd

theorem R1.stuck {a k s L I} (e : vexec w (fetch g k) s L I = .stuck) (h : R1 w g a k s L I) : False := by
  obtain ⟨n, out, h, ha⟩ := h
  cases n with
  | zero => simp [veval] at h
  | succ n => simp only [veval, e] at h; cases h

def Sol (w : Int → Int) (g : List (List Char)) (k : Ctl) (l : List It) (i : List Sy) : Prop :=
  ∀ a, R1 w g a k 21 (l.map (It.val a)) (i.map (Sy.chr a))

def Bq (l : List It) : Prop := ∀ v, It.c v ∈ l → -57 ≤ v ∧ v ≤ 57
def Bi (i : List Sy) : Prop := ∀ c, Sy.c c ∈ i → c.toNat ≤ 57

/-- 입력 하나를 읽어 큐에 넣는 값 -/
def rd1 : List Sy → It × List Sy
  | [] => (.c (-1), [])
  | .c ch :: i => (.c (ch.toNat : Int), i)
  | .t b :: i => (.t b false, i)

theorem rd_exec (a : Asg) (l : List It) (i : List Sy) :
    vexec w .readChr 21 (l.map (It.val a)) (i.map (Sy.chr a)) =
      .ok true [] 21 ((l ++ [(rd1 i).1]).map (It.val a)) ((rd1 i).2.map (Sy.chr a)) := by
  cases i with
  | nil => simp [vexec, rd1, ins, It.val]
  | cons x i =>
    cases x with
    | c ch => simp [vexec, rd1, ins, It.val, Sy.chr]
    | t b =>
      have := chr_tok a b
      simp only [List.map_cons, vexec, rd1, ins, if_true, List.map_append, List.map_nil, It.val, sg, this]; rfl

theorem rd_nq (b : Bool) (i : List Sy) : nq b [(rd1 i).1] + ni b (rd1 i).2 = ni b i := by
  rcases i with _ | ⟨x, i⟩
  · rfl
  · cases x <;> simp [rd1, nq, ni]

theorem rd_bi {i : List Sy} (h : Bi i) : Bi (rd1 i).2 := by
  rcases i with _ | ⟨x, i⟩
  · exact h
  · cases x <;> exact fun c hc => h c (by simp [rd1] at hc; simp [hc])

theorem bq_app {l l'} (h : Bq l) (h' : Bq l') : Bq (l ++ l') := by
  intro v hv; rcases List.mem_append.1 hv with x | x
  · exact h v x
  · exact h' v x

theorem rd_bq {i : List Sy} (h : Bi i) : Bq [(rd1 i).1] := by
  rcases i with _ | ⟨x, i⟩
  · intro v hv; simp [rd1] at hv; omega
  · cases x with
    | c ch => intro v hv; have := h ch (by simp); simp [rd1] at hv; omega
    | t b => intro v hv; simp [rd1] at hv

/-- 토큰 `t` 의 값이 바뀌어도 다음 상태가 같아지는 두 배정이 있으면 모순이다. -/
theorem collapse {t : Bool} {k l i f} (h : Sol w g k l i) (x y : Fin 3) (hxy : x ≠ y) (L : List Int) (I : List Char)
    (e : vexec w (fetch g k) 21 (l.map (It.val (tri t x))) (i.map (Sy.chr (tri t x))) = .ok f [] 21 L I)
    (e' : vexec w (fetch g k) 21 (l.map (It.val (tri t y))) (i.map (Sy.chr (tri t y))) = .ok f [] 21 L I) : False :=
  tri_ne hxy (((h (tri t x)).step e).merge ((h (tri t y)).step e'))

theorem tok_ne (a : Asg) (b s : Bool) : sg s (a.val b) ≠ 0 := by
  have := val_rng a b; unfold sg; split <;> omega
theorem tok_rng (a : Asg) (b s : Bool) : -57 ≤ sg s (a.val b) ∧ sg s (a.val b) ≤ 57 := by
  have := val_rng a b; unfold sg; split <;> omega

theorem col_pick {F : Int → Int} {t : Bool} (h : col F t = true) :
    ∃ x y : Fin 3, x ≠ y ∧ F ((tri t x).val t) = F ((tri t y).val t) := by
  simp only [col, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact ⟨0, 1, by decide, h⟩
  · exact ⟨1, 2, by decide, h⟩

theorem tab2' {x : Int} (hx : -57 ≤ x ∧ x ≤ 57) (t s : Bool) :
    (∃ i j : Fin 3, i ≠ j ∧ x.fdiv (sg s ((tri t i).val t)) = x.fdiv (sg s ((tri t j).val t))) ∧
    (x = 0 ∨ x = 1 ∨ x = -1 ∨ ∃ i j : Fin 3, i ≠ j ∧ (sg s ((tri t i).val t)).fdiv x = (sg s ((tri t j).val t)).fdiv x) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 tab2 x (mem_rng hx)) t (by cases t <;> simp)) s (by cases s <;> simp)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h1, ((h2 | h2) | h2) | h2⟩ := h
  · exact ⟨col_pick h1, .inl h2⟩
  · exact ⟨col_pick h1, .inr (.inl h2)⟩
  · exact ⟨col_pick h1, .inr (.inr (.inl h2))⟩
  · exact ⟨col_pick (F := fun v => x.fdiv (sg s v)) h1, .inr (.inr (.inr (col_pick (F := fun v => (sg s v).fdiv x) h2)))⟩

/-- `나` 의 실행 -/
theorem div_exec (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) {a b : Int} (ha : -57 ≤ a ∧ a ≤ 57) (hb : -57 ≤ b ∧ b ≤ 57) (h0 : a ≠ 0) (l I) :
    vexec w .div 21 (a :: b :: l) I = .ok true [] 21 (l ++ [b.fdiv a]) I := by
  have := (fdiv_ok hb ha h0).1
  simp only [vexec, binFun, vbin, if_neg h0, ins, if_true, hw _ (by omega : -1000 ≤ b.fdiv a) (by omega)]

variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Okay [.div] (fetch g k))
include hw hok

/-- 토큰이 맨 앞에 나오면 끝이다. -/
theorem expo (t s : Bool) : ∀ n m k rest i a out, nq t rest = 0 → ni t i = 0 → Bq rest → Bi i →
    veval w g n k 21 ((List.replicate (m+1) (It.t t s) ++ rest).map (It.val a)) (i.map (Sy.chr a)) = some out →
    Sol w g k (List.replicate (m+1) (It.t t s) ++ rest) i → False := by
  intro n
  induction n with
  | zero => intro m k rest i a out _ _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro m k rest i a out hq hi bq bi hr hs
    -- 맨 앞의 하나를 버리는 걸음
    have drop : ∀ f, (∀ a I, vexec w (fetch g k) 21 ((List.replicate (m+1) (It.t t s) ++ rest).map (It.val a)) I =
        .ok f [] 21 ((List.replicate m (It.t t s) ++ rest).map (It.val a)) I) → False := by
      intro f e
      cases m with
      | zero =>
        refine collapse (t := t) hs 0 1 (by decide) _ _ (e _ _) ?_
        rw [e]; simp only [List.replicate_zero, List.nil_append]
        rw [map_q 1 0 hq, map_i 1 0 hi]
      | succ m => exact ih m _ rest i a out hq hi bq bi (veval_step hr (e _ _)) (fun a => (hs a).step (e _ _))
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, _⟩
    · exact ih m _ rest i a out hq hi bq bi (veval_step hr (by rw [e]; rfl)) (fun a => (hs a).step (by rw [e]; rfl))
    · exact (hs a).halt e
    · have h := hs (tri t 0)
      simp only [List.replicate_succ, List.cons_append, List.map_cons] at h
      have h1 := h.print e
      have hz : (tri t 0).z.val ≠ 0 := by cases t <;> decide
      rw [if_neg hz] at h1
      refine chr_two ?_ h1
      cases t <;> cases s <;> decide
    · exact drop true (fun a I => by rw [e]; simp [List.replicate_succ, vexec])
    · refine drop true (fun a I => ?_)
      rw [e]; simp only [List.replicate_succ, List.cons_append, List.map_cons, vexec, It.val, tok_ne, ne_eq, not_false_eq_true, decide_true]
    · have hn := rd_nq t i
      have := ih m (next g k true) (rest ++ [(rd1 i).1]) (rd1 i).2 a out (by rw [nq_app]; omega) (by omega) (bq_app bq (rd_bq bi)) (rd_bi bi)
      rw [← List.append_assoc] at this
      exact this (veval_step hr (by rw [e]; exact rd_exec _ _ _)) (fun a => (hs a).step (by rw [e]; exact rd_exec _ _ _))
    · exact ih (m+1) _ rest i a out hq hi bq bi (veval_step (f := true) hr (by rw [e]; simp [List.replicate_succ, vexec]))
        (fun a => (hs a).step (f := true) (by rw [e]; simp [List.replicate_succ, vexec]))
    · exact ih m _ rest i a out hq hi bq bi (veval_step hr (by rw [e]; rfl)) (fun a => (hs a).step (by rw [e]; rfl))
    · have e : fetch g k = .div := by simpa using eA
      have hn1 : nq t (rest ++ [It.c 1]) = 0 := by rw [nq_app, hq]; rfl
      have hb1 : Bq (rest ++ [It.c 1]) := bq_app bq (by intro v hv; simp at hv; omega)
      have two : ∀ m', m = m' + 1 → ∀ a I, vexec w (fetch g k) 21 ((List.replicate (m+1) (It.t t s) ++ rest).map (It.val a)) I =
          .ok true [] 21 ((List.replicate m' (It.t t s) ++ (rest ++ [It.c 1])).map (It.val a)) I := by
        intro m' em a I
        subst em
        rw [e]; simp only [List.replicate_succ, List.cons_append, List.map_cons, It.val]
        rw [div_exec hw (tok_rng a t s) (tok_rng a t s) (tok_ne a t s), Int.fdiv_self (tok_ne a t s)]
        simp [It.val]
      rcases m with _ | _ | m
      · cases rest with
        | nil => exact ih 0 _ [] i a out hq hi bq bi (veval_step hr (by rw [e]; rfl)) (fun a => (hs a).step (by rw [e]; rfl))
        | cons y rest =>
          have hy : (It.val (tri t 0) y) ∈ rng ∧ ∀ j, It.val (tri t j) y = It.val (tri t 0) y := by
            constructor
            · cases y with
              | c v => exact mem_rng (bq v (by simp))
              | t b s' => exact mem_rng (tok_rng _ _ _)
            · intro j
              have := map_q (l := [y]) j 0 (by cases y <;> simp [nq] at hq ⊢; exact fun h => hq.1 h)
              simpa using this
          have hq' : nq t rest = 0 := by cases y <;> simp [nq] at hq <;> simp [hq]
          have hy1 : -57 ≤ It.val (tri t 0) y ∧ It.val (tri t 0) y ≤ 57 := by
            cases y with
            | c v => exact bq v (by simp)
            | t b s' => exact tok_rng _ _ _
          obtain ⟨p, q, hpq, he⟩ := (tab2' hy1 t s).1
          have ex : ∀ j : Fin 3, vexec w (fetch g k) 21 ((List.replicate (0+1) (It.t t s) ++ y :: rest).map (It.val (tri t j))) (i.map (Sy.chr (tri t j))) =
              .ok true [] 21 (rest.map (It.val (tri t 0)) ++ [(It.val (tri t 0) y).fdiv (sg s ((tri t j).val t))]) (i.map (Sy.chr (tri t 0))) := by
            intro j
            rw [e]; simp only [Nat.zero_add, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, List.map_cons, hy.2 j]
            rw [map_q j 0 hq', map_i j 0 hi]
            exact div_exec hw (tok_rng _ _ _) hy1 (tok_ne _ _ _) _ _
          refine collapse (t := t) hs p q hpq _ _ (ex p) ?_
          rw [ex q, he]
      · refine collapse (t := t) hs 0 1 (by decide) _ _ (two 0 rfl _ _) ?_
        rw [two 0 rfl]; simp only [List.replicate_zero, List.nil_append]
        rw [map_q 1 0 hn1, map_i 1 0 hi]
      · exact ih m _ (rest ++ [It.c 1]) i a out hn1 hi hb1 bi (veval_step hr (two _ rfl _ _)) (fun a => (hs a).step (two _ rfl _ _))

/-- 큐에서 시작하면 풀 수 없다. -/
theorem queue_run : ∀ n k l i a out, (∀ t, nq t l + ni t i ≤ 1) → Bq l → Bi i →
    veval w g n k 21 (l.map (It.val a)) (i.map (Sy.chr a)) = some out → Sol w g k l i → False := by
  intro n
  induction n with
  | zero => intro k l i a out _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro k l i a out hn bq bi hr hs
    have same : ∀ {f l'}, (∀ a, vexec w (fetch g k) 21 (l.map (It.val a)) (i.map (Sy.chr a)) = .ok f [] 21 (l'.map (It.val a)) (i.map (Sy.chr a))) →
        (∀ t, nq t l' ≤ nq t l) → Bq l' → False :=
      fun e h1 h2 => ih _ _ i a out (fun t => Nat.le_trans (Nat.add_le_add_right (h1 t) _) (hn t)) h2 bi (veval_step hr (e a)) (fun a => (hs a).step (e a))
    -- 맨 앞이 토큰이면 앞의 정리
    by_cases hf : ∃ t s rest, l = .t t s :: rest
    · obtain ⟨t, s, rest, el⟩ := hf
      subst el
      have := hn t; simp [nq] at this
      exact expo hw hok t s (n+1) 0 k rest i a out (by omega) (by omega) (fun v hv => bq v (by simp [hv])) bi hr hs
    have hl : l = [] ∨ ∃ v rest, l = .c v :: rest := by
      rcases l with _ | ⟨x, rest⟩
      · exact .inl rfl
      · cases x with
        | c v => exact .inr ⟨v, rest, rfl⟩
        | t b s => exact absurd ⟨b, s, rest, rfl⟩ hf
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, _⟩
    · exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
    · exact (hs a).halt e
    · rcases hl with el | ⟨v, rest, el⟩ <;> subst el
      · exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
      · have h1 := (hs ⟨0, 0⟩).print e
        have h2 := (hs ⟨0, 1⟩).print e
        have h3 := h1.symm.trans h2; simp at h3
    · rcases hl with el | ⟨v, rest, el⟩ <;> subst el
      · exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
      · exact same (l' := rest) (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) (fun v hv => bq v (by simp [hv]))
    · rcases hl with el | ⟨v, rest, el⟩ <;> subst el
      · exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
      · exact same (f := decide (v ≠ 0)) (l' := rest) (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) (fun v hv => bq v (by simp [hv]))
    · refine ih _ (l ++ [(rd1 i).1]) (rd1 i).2 a out (fun t => ?_) (bq_app bq (rd_bq bi)) (rd_bi bi)
        (veval_step hr (by rw [e]; exact rd_exec _ _ _)) (fun a => (hs a).step (by rw [e]; exact rd_exec _ _ _))
      have := rd_nq t i; have := hn t; rw [nq_app]; omega
    · rcases hl with el | ⟨v, rest, el⟩ <;> subst el
      · exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
      · exact same (l' := .c v :: .c v :: rest) (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) (fun v hv => bq v (by simpa using hv))
    · exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
    · have e : fetch g k = .div := by simpa using eA
      rcases hl with el | ⟨x, rest, el⟩ <;> subst el
      · exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
      cases rest with
      | nil => exact same (fun a => by rw [e]; rfl) (fun _ => Nat.le_refl _) bq
      | cons y rest =>
        have hx := bq x (by simp)
        have br : Bq rest := fun v hv => bq v (by simp [hv])
        by_cases h0 : x = 0
        · refine (hs a).stuck ?_
          rw [e, h0]; simp [vexec, binFun, vbin, It.val]
        cases y with
        | c v =>
          have hv := bq v (by simp)
          refine same (f := true) (l' := rest ++ [.c (v.fdiv x)]) (fun a => ?_) (fun t => by rw [nq_app]; simp [nq]) (bq_app br ?_)
          · rw [e]; simp only [List.map_cons, It.val, List.map_append, List.map_nil]; exact div_exec hw hx hv h0 _ _
          · intro u hu; simp at hu; rw [hu]; exact (fdiv_ok hv hx h0).1
        | t b s =>
          have fin : ∀ s', (∀ v : Int, (sg s v).fdiv x = sg s' v) → False := by
            intro s' hs'
            refine same (f := true) (l' := rest ++ [.t b s']) (fun a => ?_) (fun t => by rw [nq_app]; simp [nq]; omega) (bq_app br (by intro v hv; simp at hv))
            rw [e]; simp only [List.map_cons, It.val, List.map_append, List.map_nil]
            rw [div_exec hw hx (tok_rng _ _ _) h0, hs']
          rcases (tab2' hx b s).2 with h | h | h | ⟨p, q, hpq, he⟩
          · exact h0 h
          · exact fin s (fun v => by rw [h]; simp)
          · refine fin (!s) (fun v => ?_)
            rw [h]; cases s <;> simp [sg, Int.fdiv_neg]
          · have h1 := hn b; simp [nq] at h1
            have ex : ∀ j : Fin 3, vexec w (fetch g k) 21 ((It.c x :: It.t b s :: rest).map (It.val (tri b j))) (i.map (Sy.chr (tri b j))) =
                .ok true [] 21 (rest.map (It.val (tri b 0)) ++ [(sg s ((tri b j).val b)).fdiv x]) (i.map (Sy.chr (tri b 0))) := by
              intro j
              rw [e]; simp only [List.map_cons, It.val]
              rw [map_q j 0 (by omega), map_i j 0 (by omega)]
              exact div_exec hw hx (tok_rng _ _ _) h0 _ _
            refine collapse (t := b) hs p q hpq _ _ (ex p) ?_
            rw [ex q, he]

/-! ### 스택에서 시작하기 -/

def ND (v : Int) : Prop := (-57 ≤ v ∧ v ≤ 57) ∧ v ≠ 54 ∧ v ≠ -54
def ZD (v : Int) : Prop := (-57 ≤ v ∧ v ≤ 57) ∧ v ≠ 50 ∧ v ≠ -50

omit hok in
theorem div_val {f} (hf : binFun w .div = some f) {b a v : Int} (hb : -57 ≤ b ∧ b ≤ 57) (ha : -57 ≤ a ∧ a ≤ 57) (e : f b a = some v) :
    (-57 ≤ v ∧ v ≤ 57) ∧ (v = 54 ∨ v = -54 → b = 54 ∨ b = -54) ∧ (v = 50 ∨ v = -50 → b = 50 ∨ b = -50) := by
  cases hf
  simp only at e; split at e
  · cases e
  · rename_i h0
    have h := fdiv_ok hb ha h0
    rw [hw _ (by omega) (by omega)] at e; cases e; exact h

omit hok in
theorem worlds_div : WorldsS w [.div] ND ND ZD := by
  refine ⟨by unfold ND; omega, by unfold ZD; omega, by unfold ND; omega, by unfold ZD; omega, fun _ h => h, ?_, ?_, ?_⟩
  · intro o ho f hf b a v hb ha e
    simp at ho; subst ho; unfold ND at *
    have := div_val hw hf hb.1 ha.1 e; omega
  · intro o ho f hf b a v h e
    simp at ho; subst ho; unfold ZD at *
    have := div_val hw hf (b := b) (a := a) (by omega) (by omega) e; omega
  · intro o ho f hf b a v hb ha e
    simp at ho; subst ho; unfold ND ZD at *
    have := div_val hw hf hb.1 (a := a) (by omega) e; omega

def tailS : List Sy := [.t false, .c '\n', .t true, .c '4', .c '\n']

theorem front : ∀ n k (l : List Int) (q : List Char) a out, (∀ v ∈ l, ND v) → (∀ c ∈ q, ND (c.toNat : Int)) →
    veval w g n k 0 l ((q.map Sy.c ++ tailS).map (Sy.chr a)) = some out →
    (∀ a, R1 w g a k 0 l ((q.map Sy.c ++ tailS).map (Sy.chr a))) → False := by
  intro n
  induction n with
  | zero => intro k l q a out _ _ h; simp [veval] at h
  | succ n ih =>
    intro k l q a out hl hq hr hs
    have same : ∀ {f l'}, (∀ I, vexec w (fetch g k) 0 l I = .ok f [] 0 l' I) → (∀ v ∈ l', ND v) → False :=
      fun e h1 => ih _ _ q a out h1 hq (veval_step hr (e _)) (fun a => (hs a).step (e _))
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, _⟩
    · exact same (fun _ => by rw [e]; rfl) hl
    · exact (hs a).halt e
    · cases l with
      | nil => exact same (fun _ => by rw [e]; rfl) hl
      | cons v rest =>
        have h1 := (hs ⟨0, 0⟩).print e
        have h2 := (hs ⟨0, 1⟩).print e
        have h3 := h1.symm.trans h2; simp at h3
    · cases l with
      | nil => exact same (fun _ => by rw [e]; rfl) hl
      | cons v rest => exact same (l' := rest) (fun _ => by rw [e]; rfl) (fun v hv => hl v (by simp [hv]))
    · cases l with
      | nil => exact same (fun _ => by rw [e]; rfl) hl
      | cons v rest => exact same (l' := rest) (fun _ => by rw [e]; rfl) (fun v hv => hl v (by simp [hv]))
    · cases q with
      | nil =>
        have h := (hs ⟨0, 2⟩).step (f := true) (s' := 0) (L' := 54 :: l) (I' := ['\n', '4', '4', '\n']) (by rw [e]; rfl)
        obtain ⟨n', out', h, ha⟩ := h
        have hF := stack_fails (worlds_div hw) hok n' _ [] 1 l ['\n', '4', '4', '\n'] out' (by simp) hl (by
          intro c hc; simp at hc; rcases hc with x | x | x <;> subst x <;> unfold ND ZD <;> decide) h
        refine hF (ans_head ha) ?_
        have : '6' ∈ text (sort (xsOf ⟨0, 2⟩)) := by decide
        exact six_of_accept this ha
      | cons c q =>
        exact ih _ ((c.toNat : Int) :: l) q a out (by
          intro v hv; rcases List.mem_cons.1 hv with x | x
          · exact x ▸ hq c (by simp)
          · exact hl v x) (fun c hc => hq c (by simp [hc])) (veval_step hr (by rw [e]; rfl)) (fun a => (hs a).step (by rw [e]; rfl))
    · cases l with
      | nil => exact same (fun _ => by rw [e]; rfl) hl
      | cons v rest => exact same (l' := v :: v :: rest) (fun _ => by rw [e]; rfl) (fun v hv => hl v (by simpa using hv))
    · refine queue_run hw hok n (next g k true) [] (q.map Sy.c ++ tailS) a out ?_ (by intro v hv; simp at hv) ?_
        (veval_step hr (by rw [e]; rfl)) (fun a => (hs a).step (by rw [e]; rfl))
      · intro t
        have : ∀ q : List Char, ni t (q.map Sy.c ++ tailS) = 1 := by
          intro q; induction q with
          | nil => cases t <;> rfl
          | cons c q ih => simpa [ni] using ih
        rw [this]; simp [nq]
      · intro c hc
        rcases List.mem_append.1 hc with h | h
        · obtain ⟨c', h1, h2⟩ := List.mem_map.1 h
          cases h2; have := hq _ h1; unfold ND at this; omega
        · simp [tailS] at h
          have : c = '4' ∨ c = '\n' := by rcases h with x | x | x <;> simp [x]
          rcases this with x | x <;> subst x <;> decide
    · have e : fetch g k = .div := by simpa using eA
      rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · exact same (fun _ => by rw [e]; rfl) hl
      · exact same (fun _ => by rw [e]; rfl) hl
      · have hx := hl x (by simp); have hy := hl y (by simp)
        by_cases h0 : x = 0
        · refine (hs a).stuck ?_
          rw [e, h0]; simp [vexec, binFun, vbin]
        · have h := fdiv_ok hy.1 hx.1 h0
          refine same (f := true) (l' := y.fdiv x :: rest) (fun _ => ?_) ?_
          · rw [e]; simp only [vexec, binFun, vbin, if_neg h0, ins, hw _ (by omega : -1000 ≤ y.fdiv x) (by omega)]; rfl
          · intro v hv; rcases List.mem_cons.1 hv with z | z
            · unfold ND at *; rw [z]; omega
            · exact hl v (by simp [z])

omit hok in
/-- 산술이 `나` 하나뿐이고 나머지가 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 뿐이면, 글자가 몇 개든 풀이가 아니다. -/
theorem no_div (src : List Char) (hok : ∀ k, Okay [.div] (fetch (rows src) k)) : ¬ Solves w src := by
  intro h
  have key : ∀ a : Asg, Valid (xsOf a) ∧ inputText (xsOf a) = ((['2', '\n', '2'] : List Char).map Sy.c ++ tailS).map (Sy.chr a) :=
    all_asg (by unfold Valid; decide)
  have hs : ∀ a, R1 w (rows src) a start 0 [] (((['2', '\n', '2'] : List Char).map Sy.c ++ tailS).map (Sy.chr a)) := by
    intro a
    obtain ⟨n, out, he, ha⟩ := h _ (key a).1
    rw [eval_view hok n start (mem0 (xsOf a)) 0 [] (inputText (xsOf a)) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, (key a).2] at he
    exact ⟨n, out, he, ha⟩
  obtain ⟨n, out, h1, _⟩ := hs ⟨0, 0⟩
  refine front hw hok n start [] ['2', '\n', '2'] _ out (by simp) ?_ h1 hs
  intro c hc; simp at hc; rcases hc with x | x | x <;> subst x <;> unfold ND <;> decide

end Aheui
#print axioms Aheui.no_div
