import Dup
/-! # BOJ 2750 을 푸는 아희 코드의 길이 하한 -/
namespace Aheui

/-! ### 구체적인 입력들 -/

theorem valid5 : Valid [5] := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x hx; simp at hx; subst hx; decide

theorem valid1234 : Valid [1,2,3,4] := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x hx; simp at hx; rcases hx with h | h | h | h <;> subst h <;> decide

theorem valid3s : Valid [9,27,81] := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x hx; simp at hx; rcases hx with h | h | h <;> subst h <;> decide

theorem validI : ∀ k : K, Valid [2, yv k] := by
  intro k
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro x hx; simp at hx
    match k with
    | 0 => rcases hx with h | h <;> subst h <;> decide
    | 1 => rcases hx with h | h <;> subst h <;> decide
    | 2 => rcases hx with h | h <;> subst h <;> decide
  · match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide

theorem nl_accept {xs : List Int} {out} (h : Accept xs out) : nl (text (sort xs)) ≤ nl out + 1 := by
  rcases h with h | h
  · rw [h]; omega
  · rw [← h, nl_append]; exact Nat.le_refl _

theorem len_accept {xs : List Int} {out} (h : Accept xs out) : out.length ≤ (text (sort xs)).length := by
  rcases h with h | h
  · rw [h]; exact Nat.le_refl _
  · rw [← h, List.length_append]; omega

variable {w : Int → Int} {src : List Char}

/-- 쓰이지 않은 명령은 실행되지도 않는다. -/
theorem fetch_ne {o : Op} (ho : o ≠ .nop) (hu : ¬ Uses src o) (k : Ctl) : fetch (rows src) k ≠ o := by
  intro h
  rcases fetch_uses src k with e | e
  · exact ho (h ▸ e)
  · exact hu (h ▸ e)

/-! ### 필요한 명령 1: ㅎ(끝냄) -/

theorem need_halt (h : Solves w src) : Uses src .halt := by
  apply Classical.byContradiction
  intro hu
  obtain ⟨n, out, he, _⟩ := h _ valid5
  have : ∀ n k m, eval w (rows src) n k m = none := by
    intro n
    induction n with
    | zero => intro k m; rfl
    | succ n ih =>
      intro k m
      simp only [eval]
      split
      · rename_i e
        exfalso
        have hne := fetch_ne (by decide) hu k
        generalize fetch (rows src) k = o at e hne
        cases hb : binFun w o with
        | some g => rw [exec_bin hb] at e; unfold bin at e; split at e <;> try split at e
                    all_goals cases e
        | none =>
          cases o <;> simp [binFun] at hb <;> simp only [exec] at e
          case halt => exact hne rfl
          all_goals (try split at e) <;> cases e
      · rfl
      · rw [ih]; rfl
  rw [this] at he; cases he

/-! ### 필요한 명령 2: 맣(글자 출력) -/

theorem need_printChr (h : Solves w src) : Uses src .printChr := by
  apply Classical.byContradiction
  intro hu
  obtain ⟨n, out, he, ha⟩ := h _ valid1234
  have h0 : nl out = 0 := by
    refine eval_inv (P := fun _ => True) (J := fun _ => True) (fun k => ?_) n _ _ _ ?_ he
    · exact ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => ⟨trivial, trivial⟩,
        fun _ => ⟨trivial, fun _ _ _ => ⟨trivial, trivial⟩⟩, fun e => absurd e (fetch_ne (by decide) hu k)⟩
    · exact ⟨fun _ _ _ => trivial, trivial, trivial⟩
  have := nl_accept ha
  have h2 : nl (text (sort [1,2,3,4])) = 4 := by decide
  omega

/-! ### N=1 과 N=4 를 나란히 실행했을 때의 모순 -/

theorem pair_absurd {V J} (h : Solves w src) (hok : ∀ k, OK2 w V J (fetch (rows src) k))
    (h0 : V 0 0) (hJ : J (inputText [5]) (inputText [1,2,3,4])) : False := by
  obtain ⟨n, out, he, ha⟩ := h _ valid5
  obtain ⟨n', out', he', ha'⟩ := h _ valid1234
  have h1 := eval_pair hok n n' start (mem0 [5]) (mem0 [1,2,3,4]) out out' ⟨rfl, fun _ => .nil, h0, hJ⟩ he he'
  have h2 := nl_accept ha'
  have h3 := len_accept ha
  have h4 : nl (text (sort [1,2,3,4])) = 4 := by decide
  have h5 : (text (sort [5])).length = 2 := by decide
  omega

/-! ### 필요한 명령 3: 입력 (방 또는 밯) -/

theorem need_read (h : Solves w src) : Uses src .readNum ∨ Uses src .readChr := by
  apply Classical.byContradiction
  intro hu
  have hu1 : ¬ Uses src .readNum := fun e => hu (.inl e)
  have hu2 : ¬ Uses src .readChr := fun e => hu (.inr e)
  refine pair_absurd (V := Eq) (J := fun _ _ => True) h (fun k => ?_) rfl trivial
  refine ⟨?_, ?_, fun _ _ => rfl, fun e => absurd e (fetch_ne (by decide) hu1 k),
    fun e => absurd e (fetch_ne (by decide) hu2 k)⟩
  · intro f _ b a b' a' v v' h1 h2 h3 h4; subst h1; subst h2; rw [h3] at h4; exact Option.some.inj h4
  · intro _ a a' e; rw [e]

/-! ### 필요한 명령 4: ㅊ(조건) -/

theorem need_br (h : Solves w src) : Uses src .br := by
  apply Classical.byContradiction
  intro hu
  refine pair_absurd (V := fun _ _ => True) (J := fun _ _ => True) h (fun k => ?_) trivial trivial
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun e => absurd e (fetch_ne (by decide) hu k),
    fun _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩,
    fun _ => ⟨trivial, fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩,
      fun _ _ _ _ _ => ⟨trivial, trivial⟩⟩⟩

/-! ### 필요한 명령 5: 산술/비교 연산 (다 따 타 나 라 자 중 하나) -/

def arith : List Op := [.add, .mul, .sub, .div, .mod, .cmp]

theorem binFun_arith {o f} (h : binFun w o = some f) : o ∈ arith := by
  cases o <;> simp [binFun] at h <;> simp [arith]

def tails : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => (c :: cs) :: tails cs

/-- 이 입력의 어느 지점에서 읽어도 값은 0 이 아니고, 남은 입력은 다시 이 입력의 꼬리이다. -/
def NZ (i : List Char) : Prop :=
  (∀ t ∈ tails i, match parseNum t with | none => True | some (v, r) => v ≠ 0 ∧ r ∈ tails i) ∧
  (∀ t ∈ tails i, match t with | [] => True | c :: r => (c.toNat : Int) ≠ 0 ∧ r ∈ tails i)

instance (i) : Decidable (NZ i) := by
  unfold NZ
  have d1 : DecidablePred fun t => (match parseNum t with | none => True | some (v, r) => v ≠ 0 ∧ r ∈ tails i) := by
    intro t; simp only; split <;> infer_instance
  have d2 : DecidablePred fun t : List Char => (match t with | [] => True | c :: r => (c.toNat : Int) ≠ 0 ∧ r ∈ tails i) := by
    intro t; simp only; split <;> infer_instance
  infer_instance

theorem need_arith (h : Solves w src) : ∃ o ∈ arith, Uses src o := by
  apply Classical.byContradiction
  intro hu
  have hn : ∀ o ∈ arith, ¬ Uses src o := fun o ho e => hu ⟨o, ho, e⟩
  have nz1 : NZ (inputText [5]) := by decide
  have nz4 : NZ (inputText [1,2,3,4]) := by decide
  refine pair_absurd (V := fun a b => (a = 0 ↔ b = 0))
    (J := fun i j => i ∈ tails (inputText [5]) ∧ j ∈ tails (inputText [1,2,3,4])) h (fun k => ?_)
    Iff.rfl ⟨by decide, by decide⟩
  refine ⟨?_, fun _ _ _ e => e, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro f hf
    exact absurd rfl (fetch_ne (by have := binFun_arith hf; intro e; rw [e] at this; revert this; decide)
      (hn _ (binFun_arith hf)) k)
  · intro _ i i' v v' r r' hj h1 h2
    have a := nz1.1 _ hj.1; have b := nz4.1 _ hj.2
    rw [h1] at a; rw [h2] at b
    exact ⟨⟨fun e => absurd e a.1, fun e => absurd e b.1⟩, a.2, b.2⟩
  · intro _
    refine ⟨Iff.rfl, ?_, ?_, ?_⟩
    · intro c r hj; have a := nz1.2 _ hj.1
      exact ⟨⟨fun e => absurd e a.1, fun e => absurd e (by decide)⟩, a.2, hj.2⟩
    · intro c r hj; have b := nz4.2 _ hj.2
      exact ⟨⟨fun e => absurd e (by decide), fun e => absurd e b.1⟩, hj.1, b.2⟩
    · intro c r c' r' hj; have a := nz1.2 _ hj.1; have b := nz4.2 _ hj.2
      exact ⟨⟨fun e => absurd e a.1, fun e => absurd e b.1⟩, a.2, b.2⟩

/-! ### 필요한 명령 6: ㅃ(복제) -/

theorem need_dup (h : Solves w src) : Uses src .dup := by
  apply Classical.byContradiction
  intro hu
  have : ∀ k : K, ∃ n out, eval w (rows src) n start (mem0 [2, yv k]) = some out ∧ Accept [2, yv k] out :=
    fun k => h _ (validI k)
  obtain ⟨ns, hns⟩ := Classical.axiomOfChoice this
  obtain ⟨outs, ho⟩ := Classical.axiomOfChoice hns
  have hinp : ∀ k : K, inputText [2, yv k] = (I k).drop 0 := by decide
  have hc := dup_free (w := w) (fetch_ne (by decide) hu) (ns 0) ns start (fun k => mem0 [2, yv k]) outs
    (Nat.le_refl _) (.inr ⟨fun _ _ => rfl, fun _ _ _ => rfl, 0, by decide, hinp⟩) (fun k => (ho k).1)
  have t0 : text (sort [2, yv 0]) = ['1','\n','2','\n'] := by decide
  have t1 : text (sort [2, yv 1]) = ['2','\n','3','\n'] := by decide
  have t2 : text (sort [2, yv 2]) = ['2','\n','4','\n'] := by decide
  have strip : ∀ {l : List Char} {a b c : Char}, l ++ ['\n'] = [a, b, c, '\n'] → l = [a, b, c] := by
    intro l a b c e
    have : l ++ ['\n'] = [a, b, c] ++ ['\n'] := e
    exact List.append_cancel_right this
  have a0 := (ho 0).2; have a1 := (ho 1).2; have a2 := (ho 2).2
  unfold Accept at a0 a1 a2
  rw [t0] at a0; rw [t1] at a1; rw [t2] at a2
  replace a0 : outs 0 = ['1','\n','2','\n'] ∨ outs 0 = ['1','\n','2'] := a0.imp id strip
  replace a1 : outs 1 = ['2','\n','3','\n'] ∨ outs 1 = ['2','\n','3'] := a1.imp id strip
  replace a2 : outs 2 = ['2','\n','4','\n'] ∨ outs 2 = ['2','\n','4'] := a2.imp id strip
  rcases hc with ⟨a, b, hne, he⟩ | ⟨A, B, D, hD, hP⟩
  · have key : outs 0 ≠ outs 1 ∧ outs 0 ≠ outs 2 ∧ outs 1 ≠ outs 2 := by
      refine ⟨?_, ?_, ?_⟩
      · rcases a0 with e | e <;> rcases a1 with e' | e' <;> rw [e, e'] <;> decide
      · rcases a0 with e | e <;> rcases a2 with e' | e' <;> rw [e, e'] <;> decide
      · rcases a1 with e | e <;> rcases a2 with e' | e' <;> rw [e, e'] <;> decide
    match a, b with
    | 0, 0 => exact hne rfl
    | 1, 1 => exact hne rfl
    | 2, 2 => exact hne rfl
    | 0, 1 => exact key.1 he
    | 1, 0 => exact key.1 he.symm
    | 0, 2 => exact key.2.1 he
    | 2, 0 => exact key.2.1 he.symm
    | 1, 2 => exact key.2.2 he
    | 2, 1 => exact key.2.2 he.symm
  · -- 첫 글자가 '1' 과 '2' 로 다르므로 A = []
    have h0 := hD 0; have h1 := hD 1
    have hA : A = [] := by
      cases A with
      | nil => rfl
      | cons x A' =>
        exfalso
        have e0 : (outs 0).head? = some x := by rw [h0]; rfl
        have e1 : (outs 1).head? = some x := by rw [h1]; rfl
        have f0 : (outs 0).head? = some '1' := by rcases a0 with e | e <;> rw [e] <;> rfl
        have f1 : (outs 1).head? = some '2' := by rcases a1 with e | e <;> rw [e] <;> rfl
        rw [f0] at e0; rw [f1] at e1
        exact absurd ((Option.some.inj e0).trans (Option.some.inj e1).symm) (by decide)
    subst hA
    rw [List.nil_append] at h0 h1
    -- 뒤집어서 B 의 길이가 1 이하임을 보인다
    have hB : B.length ≤ 1 := by
      have r0 : (outs 0).reverse = B.reverse ++ (D 0).reverse := by rw [h0, List.reverse_append]
      have r1 : (outs 1).reverse = B.reverse ++ (D 1).reverse := by rw [h1, List.reverse_append]
      rw [← List.length_reverse]
      generalize B.reverse = C at r0 r1
      match C with
      | [] => exact Nat.zero_le _
      | [x] => exact Nat.le_refl _
      | x :: y :: C =>
        exfalso
        rcases a0 with e | e <;> rcases a1 with e' | e' <;> rw [e] at r0 <;> rw [e'] at r1
        · have q0 := List.cons.inj (show '\n' :: '2' :: ['\n','1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '\n' :: '3' :: ['\n','2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd ((List.cons.inj q0.2).1.trans (List.cons.inj q1.2).1.symm) (by decide)
        · have q0 := List.cons.inj (show '\n' :: '2' :: ['\n','1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '3' :: '\n' :: ['2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd (q0.1.trans q1.1.symm) (by decide)
        · have q0 := List.cons.inj (show '2' :: '\n' :: ['1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '\n' :: '3' :: ['\n','2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd (q0.1.trans q1.1.symm) (by decide)
        · have q0 := List.cons.inj (show '2' :: '\n' :: ['1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '3' :: '\n' :: ['2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd (q0.1.trans q1.1.symm) (by decide)
    rcases hP with hP | hP
    · -- 줄바꿈이 없는 조각이라면
      have n0 : nl (outs 0) = nl (D 0) + nl B := by rw [h0, nl_append]
      have l0 : (outs 0).length = (D 0).length + B.length := by rw [h0, List.length_append]
      rw [hP 0] at n0
      have hnb := nl_le B
      rcases a0 with e | e
      · have : nl (outs 0) = 2 := by rw [e]; decide
        omega
      · -- outs 0 = "1\n2": B 는 마지막 글자 '2' 또는 빈 줄
        have : nl (outs 0) = 1 := by rw [e]; decide
        have hb1 : B.length = 1 := by omega
        have hb2 : nl B = 1 := by omega
        match B, hb1 with
        | [x], _ =>
          rw [e] at h0
          have : ['1','\n'] ++ ['2'] = D 0 ++ [x] := h0
          have := (List.append_inj' this rfl).2
          injection this with hx; subst hx
          revert hb2; decide
    · have l0 : (outs 0).length = (D 0).length + B.length := by rw [h0, List.length_append]
      rw [hP 0] at l0
      rcases a0 with e | e <;> rw [e] at l0 <;> simp at l0 <;> omega

/-! ## 정리 1: 어떤 코드든 한글 6자 이상 -/

theorem arith_ne {o : Op} (h : o ∈ arith) :
    o ≠ .nop ∧ o ≠ .halt ∧ o ≠ .printChr ∧ o ≠ .readNum ∧ o ≠ .readChr ∧ o ≠ .br ∧ o ≠ .dup ∧ o ≠ .printNum := by
  simp [arith] at h
  rcases h with e | e | e | e | e | e <;> subst e <;> decide

/-- **정리 1.** 산술의 정밀도(`w`)가 무엇이든, BOJ 2750 을 푸는 아희 코드에는 한글이 6자 이상 있다. -/
theorem lower6 (h : Solves w src) : 6 ≤ hangulCount src := by
  obtain ⟨o, ho, hu⟩ := need_arith h
  have n := arith_ne ho
  have mk : ∀ r : Op, (r = .readNum ∨ r = .readChr) → Uses src r → 6 ≤ hangulCount src := by
    intro r hr hru
    refine count_ops src [r, o, .halt, .printChr, .br, .dup] ?_ ?_
    · have : r ≠ o := by rcases hr with e | e <;> subst e <;> intro e' <;> simp_all
      rcases hr with e | e <;> subst e <;> simp_all
    · intro x hx
      simp at hx
      rcases hx with e | e | e | e | e | e <;> subst e
      · exact ⟨by rcases hr with e | e <;> subst e <;> decide, hru⟩
      · exact ⟨n.1, hu⟩
      · exact ⟨by decide, need_halt h⟩
      · exact ⟨by decide, need_printChr h⟩
      · exact ⟨by decide, need_br h⟩
      · exact ⟨by decide, need_dup h⟩
  rcases need_read h with e | e
  · exact mk _ (.inl rfl) e
  · exact mk _ (.inr rfl) e

/-! ## 정리 2: 입력을 `방`(수 읽기)으로만 받으면 7자 이상
  숫자 10 을 만들려면 {상수 넣기, 다 따 타 나 라 자} 중 서로 다른 두 가지가 필요하다. -/

def Maker (o : Op) : Prop := o ∈ arith ∨ ∃ n, o = .push n

def Pow3 (v : Int) : Prop := v = 0 ∨ ∃ k : Nat, v = 3 ^ k

theorem toNat_ofNat {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat; rw [dif_pos h]; rfl

theorem chr_nl {v : Int} (h : v ≠ 10) : chr v ≠ '\n' := by
  unfold chr
  split
  · rename_i hv
    intro e
    apply h
    have e2 : (Char.ofNat v.toNat).toNat = 10 := by rw [e]; rfl
    rw [toNat_ofNat hv.2] at e2
    omega
  · decide

/-- 입력 "3 9 27 81" 의 (방으로 읽을 때) 도달 가능한 나머지들 -/
def Rests : List (List Char) :=
  [inputText [9,27,81], text [9,27,81], text [27,81], text [81], []]

theorem rests_ok (P : Int → Prop) (p3 : P 3) (p9 : P 9) (p27 : P 27) (p81 : P 81) :
    ∀ i v r, i ∈ Rests → parseNum i = some (v, r) → P v ∧ r ∈ Rests := by
  intro i v r hi hp
  have e0 : parseNum (inputText [9,27,81]) = some (3, text [9,27,81]) := by decide
  have e1 : parseNum (text [9,27,81]) = some (9, text [27,81]) := by decide
  have e2 : parseNum (text [27,81]) = some (27, text [81]) := by decide
  have e3 : parseNum (text [81]) = some (81, []) := by decide
  have e4 : parseNum [] = none := by decide
  simp only [Rests, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with e | e | e | e | e <;> subst e
  · rw [e0] at hp; cases hp; exact ⟨p3, by simp [Rests]⟩
  · rw [e1] at hp; cases hp; exact ⟨p9, by simp [Rests]⟩
  · rw [e2] at hp; cases hp; exact ⟨p27, by simp [Rests]⟩
  · rw [e3] at hp; cases hp; exact ⟨p81, by simp [Rests]⟩
  · rw [e4] at hp; cases hp

/-- 값의 집합 P 가 (0, 입력들, 쓰인 명령들에 대해) 닫혀 있고 10 을 포함하지 않으면 모순 -/
theorem closed_absurd (h : Solves id src) (hr : ¬ Uses src .readChr) (P : Int → Prop)
    (p0 : P 0) (p3 : P 3) (p9 : P 9) (p27 : P 27) (p81 : P 81) (p10 : ¬ P 10)
    (hbin : ∀ o f, Uses src o → binFun id o = some f → ∀ b a v, P b → P a → f b a = some v → P v)
    (hpush : ∀ n, Uses src (.push n) → P (n : Int)) : False := by
  obtain ⟨n, out, he, ha⟩ := h _ valid3s
  have h0 : nl out = 0 := by
    refine eval_inv (P := P) (J := fun i => i ∈ Rests) (fun k => ?_) n _ _ _ ?_ he
    · have hu := fetch_uses src k
      refine ⟨?_, ?_, fun _ => rests_ok P p3 p9 p27 p81, fun e => absurd e (fetch_ne (by decide) hr k), ?_⟩
      · intro f hf
        rcases hu with e | e
        · rw [e] at hf; cases hf
        · exact hbin _ f e hf
      · intro n e
        rcases hu with e' | e'
        · rw [e'] at e; cases e
        · exact hpush n (e ▸ e')
      · intro _ v hv
        exact chr_nl fun e => p10 (e ▸ hv)
    · exact ⟨fun _ _ hv => (by cases hv), p0, (by simp [Rests, mem0])⟩
  have := nl_accept ha
  have h2 : nl (text (sort [9,27,81])) = 3 := by decide
  omega

theorem pow3_div {b a : Int} (hb : Pow3 b) (ha : Pow3 a) (h0 : a ≠ 0) : Pow3 (b.fdiv a) := by
  rcases ha with e | ⟨j, e⟩
  · exact absurd e h0
  · subst e
    rcases hb with e | ⟨i, e⟩
    · subst e; left; simp
    · subst e
      by_cases hij : j ≤ i
      · right; refine ⟨i - j, ?_⟩
        have : (3 : Int) ^ i = 3 ^ (i - j) * 3 ^ j := by rw [← Int.pow_add]; congr 1; omega
        rw [this]; exact Int.mul_fdiv_cancel _ h0
      · left
        have hlt : (3 : Int) ^ i < 3 ^ j := by
          have : (3 : Nat) ^ i < 3 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
          exact_mod_cast this
        have hnn : (0 : Int) ≤ 3 ^ i := Int.le_of_lt (Int.pow_pos (by decide))
        rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_trans hnn (Int.le_of_lt hlt))]
        exact Int.ediv_eq_zero_of_lt hnn hlt

theorem not_pow3_10 : ¬ Pow3 10 := by
  rintro (h | ⟨k, h⟩)
  · exact absurd h (by decide)
  · match k with
    | 0 => exact absurd h (by decide)
    | 1 => exact absurd h (by decide)
    | 2 => exact absurd h (by decide)
    | k + 3 =>
      have h1 : (3 : Int) ^ (k+3) = 3 ^ k * 27 := by rw [Int.pow_add]; rfl
      have h2 : (0 : Int) < 3 ^ k := Int.pow_pos (by decide)
      rw [h1] at h
      omega

theorem need_two_makers (h : Solves id src) (hr : ¬ Uses src .readChr) :
    ∃ a b, a ≠ b ∧ Maker a ∧ Maker b ∧ Uses src a ∧ Uses src b := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨o, ho, hu⟩ := need_arith h
  have only : ∀ x, Maker x → Uses src x → x = o := by
    intro x hx hxu
    apply Classical.byContradiction
    intro hne
    exact hn ⟨x, o, hne, hx, .inl ho, hxu, hu⟩
  have nopush : ∀ n, ¬ Uses src (.push n) := by
    intro n e
    have := only _ (.inr ⟨n, rfl⟩) e
    rw [← this] at ho; simp [arith] at ho
  have onlyb : ∀ x f, Uses src x → binFun id x = some f → x = o :=
    fun x f hx hf => only x (.inl (binFun_arith hf)) hx
  have dvd (hf3 : ∀ f, binFun id o = some f → ∀ b a v : Int, 3 ∣ b → 3 ∣ a → f b a = some v → 3 ∣ v) : False := by
    refine closed_absurd h hr (fun v => 3 ∣ v) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf; exact hf3 f (onlyb x f hx hf ▸ hf)
  simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e <;> subst e
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact Int.dvd_add h1 h2
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact Int.dvd_mul_of_dvd_left h1
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact Int.dvd_sub h1 h2
  · refine closed_absurd h hr Pow3 (.inl rfl) (.inr ⟨1, by decide⟩) (.inr ⟨2, by decide⟩) (.inr ⟨3, by decide⟩)
      (.inr ⟨4, by decide⟩) not_pow3_10 ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf
    have := onlyb x f hx hf; subst this
    intro b a v h1 h2 h3; cases hf
    simp only at h3
    split at h3
    · cases h3
    · rename_i h0; cases h3; exact pow3_div h1 h2 h0
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf
    simp only at h3
    split at h3
    · cases h3
    · cases h3
      show (3 : Int) ∣ b.fmod a
      rw [Int.fmod_def]
      exact Int.dvd_sub h1 (Int.dvd_mul_of_dvd_left h2)
  · refine closed_absurd h hr (fun v => v ≠ 10) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf
    have := onlyb x f hx hf; subst this
    intro b a v h1 h2 h3; cases hf
    simp only at h3
    cases h3; split <;> decide

theorem maker_ne {o : Op} (h : Maker o) :
    o ≠ .nop ∧ o ≠ .halt ∧ o ≠ .printChr ∧ o ≠ .readNum ∧ o ≠ .readChr ∧ o ≠ .br ∧ o ≠ .dup ∧ o ≠ .printNum := by
  rcases h with h | ⟨n, e⟩
  · exact arith_ne h
  · subst e; simp

/-- **정리 2.** 문자 입력(밯)을 쓰지 않는 풀이에는 한글이 7자 이상 있다. (무한 정밀도 정수) -/
theorem lower7 (h : Solves id src) (hr : ¬ Uses src .readChr) : 7 ≤ hangulCount src := by
  obtain ⟨a, b, hab, ha, hb, ua, ub⟩ := need_two_makers h hr
  have na := maker_ne ha; have nb := maker_ne hb
  have hread : Uses src .readNum := (need_read h).resolve_right hr
  refine count_ops src [a, b, .readNum, .halt, .printChr, .br, .dup] ?_ ?_
  · simp_all
  · intro x hx
    simp at hx
    rcases hx with e | e | e | e | e | e | e <;> subst e
    · exact ⟨na.1, ua⟩
    · exact ⟨nb.1, ub⟩
    · exact ⟨by decide, hread⟩
    · exact ⟨by decide, need_halt h⟩
    · exact ⟨by decide, need_printChr h⟩
    · exact ⟨by decide, need_br h⟩
    · exact ⟨by decide, need_dup h⟩

/-- **정리 3.** 입력은 방, 출력에 망을 쓰는 보통의 풀이에는 한글이 8자 이상 있다. -/
theorem lower8 (h : Solves id src) (hr : ¬ Uses src .readChr) (hp : Uses src .printNum) :
    8 ≤ hangulCount src := by
  obtain ⟨a, b, hab, ha, hb, ua, ub⟩ := need_two_makers h hr
  have na := maker_ne ha; have nb := maker_ne hb
  have hread : Uses src .readNum := (need_read h).resolve_right hr
  refine count_ops src [a, b, .readNum, .halt, .printChr, .br, .dup, .printNum] ?_ ?_
  · simp_all
  · intro x hx
    simp at hx
    rcases hx with e | e | e | e | e | e | e | e <;> subst e
    · exact ⟨na.1, ua⟩
    · exact ⟨nb.1, ub⟩
    · exact ⟨by decide, hread⟩
    · exact ⟨by decide, need_halt h⟩
    · exact ⟨by decide, need_printChr h⟩
    · exact ⟨by decide, need_br h⟩
    · exact ⟨by decide, need_dup h⟩
    · exact ⟨by decide, hp⟩

#print axioms lower6
#print axioms lower7
#print axioms lower8

end Aheui
