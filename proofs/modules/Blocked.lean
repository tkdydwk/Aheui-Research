import View
/-! # 맨 앞에 갇힌 글자

큐의 맨 앞이 자유 글자 x (사본 여러 벌일 수 있다)이고 바로 뒤가 다른 자유 글자 y 이면, x 는 잃지 않고는 맨 앞을 떠나지 못한다.
값이 (x₁, y₁), (x₂, y₂), (x₃, y₃) 인 세 실행을 나란히 돌린다. 다른 것은 모두 같다. y₁ = y₂ 이고, x 와 y 의 연산 결과는 첫째와 셋째가 같다.
* 마지막 x 를 버리면 첫째와 둘째가 같은 상태가 된다.
* x 와 y 로 연산하면 첫째와 셋째가 같은 상태가 된다.
* 사본끼리 연산하면 세 실행에서 같은 상수가 나와 뒤로 가고, x 는 그대로 맨 앞에 있다.
그래서 첫째의 출력이 둘째나 셋째와 같거나, 셋 다 **첫 글자로 x 를 찍는다**. 코드의 길이, 걸음 수, 뒤에 오는 입력에는 조건이 없다. -/
namespace Aheui

theorem vstep {w g n k s l i T f o s' l' i'} (h : veval w g n k s l i = some T) (e : vexec w (fetch g k) s l i = .ok f o s' l' i') :
    ∃ m T', veval w g m (next g k f) s' l' i' = some T' ∧ T = o ++ T' := by
  cases n with
  | zero => simp [veval] at h
  | succ n =>
    simp only [veval, e] at h
    cases e1 : veval w g n (next g k f) s' l' i' with
    | none => rw [e1] at h; cases h
    | some T' => rw [e1] at h; simp at h; exact ⟨n, T', e1, h.symm⟩

/-- 세 짝의 조건 -/
structure Trio (w : Int → Int) (A : List Op) (x1 y1 x2 x3 y3 : Int) : Prop where
  n1 : x1 ≠ 0
  n2 : x2 ≠ 0
  n3 : x3 ≠ 0
  self : ∀ o ∈ A, ∀ f, binFun w o = some f → f x2 x2 = f x1 x1 ∧ f x3 x3 = f x1 x1
  cross : ∀ o ∈ A, ∀ f, binFun w o = some f → f y3 x3 = f y1 x1

variable {w : Int → Int} {A : List Op} {g : List (List Char)} {x1 y1 x2 x3 y3 : Int}

/-- **맨 앞에 갇힌 글자.** -/
theorem blocked (K : Trio w A x1 y1 x2 x3 y3) (hok : ∀ k, Okay A (fetch g k)) :
    ∀ n n2 n3 k m B i T1 T2 T3, veval w g n k 21 (List.replicate (m+1) x1 ++ y1 :: B) i = some T1 →
      veval w g n2 k 21 (List.replicate (m+1) x2 ++ y1 :: B) i = some T2 → veval w g n3 k 21 (List.replicate (m+1) x3 ++ y3 :: B) i = some T3 →
      T1 = T2 ∨ T1 = T3 ∨ ∃ r1 r2 r3, T1 = chr x1 :: r1 ∧ T2 = chr x2 :: r2 ∧ T3 = chr x3 :: r3 := by
  intro n; induction n with
  | zero => intro n2 n3 k m B i T1 T2 T3 h; simp [veval] at h
  | succ n ih =>
    intro n2 n3 k m B i T1 T2 T3 h1 h2 h3
    -- 셋이 나란히 한 걸음 가고, 여전히 x 가 맨 앞에 있는 경우
    have go : ∀ {f m' B' i'},
        vexec w (fetch g k) 21 (List.replicate (m+1) x1 ++ y1 :: B) i = .ok f [] 21 (List.replicate (m'+1) x1 ++ y1 :: B') i' →
        vexec w (fetch g k) 21 (List.replicate (m+1) x2 ++ y1 :: B) i = .ok f [] 21 (List.replicate (m'+1) x2 ++ y1 :: B') i' →
        vexec w (fetch g k) 21 (List.replicate (m+1) x3 ++ y3 :: B) i = .ok f [] 21 (List.replicate (m'+1) x3 ++ y3 :: B') i' →
        T1 = T2 ∨ T1 = T3 ∨ ∃ r1 r2 r3, T1 = chr x1 :: r1 ∧ T2 = chr x2 :: r2 ∧ T3 = chr x3 :: r3 := by
      intro f m' B' i' e1 e2 e3
      simp only [veval, e1] at h1
      cases c1 : veval w g n (next g k f) 21 (List.replicate (m'+1) x1 ++ y1 :: B') i' with
      | none => rw [c1] at h1; cases h1
      | some U1 =>
        rw [c1] at h1; simp at h1; subst h1
        obtain ⟨_, U2, c2, d2⟩ := vstep h2 e2
        obtain ⟨_, U3, c3, d3⟩ := vstep h3 e3
        simp only [List.nil_append] at d2 d3; subst d2; subst d3
        exact ih _ _ _ _ _ _ _ _ _ c1 c2 c3
    -- 첫째와 둘째가 같은 상태가 되는 경우
    have same2 : ∀ {f l' i'},
        vexec w (fetch g k) 21 (List.replicate (m+1) x1 ++ y1 :: B) i = .ok f [] 21 l' i' →
        vexec w (fetch g k) 21 (List.replicate (m+1) x2 ++ y1 :: B) i = .ok f [] 21 l' i' → T1 = T2 := by
      intro f l' i' e1 e2
      obtain ⟨_, U1, c1, d1⟩ := vstep h1 e1
      obtain ⟨_, U2, c2, d2⟩ := vstep h2 e2
      rw [d1, d2, veval_det _ _ _ _ _ _ _ _ c1 c2]
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, e⟩
    · exact go (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
    · left
      cases n2 with
      | zero => simp [veval] at h2
      | succ n2 => simp only [veval, e, vexec] at h1 h2; cases h1; cases h2; rfl
    · right; right
      obtain ⟨_, U1, _, d1⟩ := vstep h1 (by rw [e]; rfl)
      obtain ⟨_, U2, _, d2⟩ := vstep h2 (by rw [e]; rfl)
      obtain ⟨_, U3, _, d3⟩ := vstep h3 (by rw [e]; rfl)
      exact ⟨U1, U2, U3, d1, d2, d3⟩
    · cases m with
      | zero => exact .inl (same2 (by rw [e]; rfl) (by rw [e]; rfl))
      | succ m => exact go (m' := m) (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
    · have b1 : decide (x1 ≠ 0) = true := by simp [K.n1]
      have b2 : decide (x2 ≠ 0) = true := by simp [K.n2]
      have b3 : decide (x3 ≠ 0) = true := by simp [K.n3]
      cases m with
      | zero =>
        exact .inl (same2 (f := true) (l' := y1 :: B) (i' := i) (by rw [e]; simp only [vexec, List.replicate, List.cons_append, List.nil_append, b1])
          (by rw [e]; simp only [vexec, List.replicate, List.cons_append, List.nil_append, b2]))
      | succ m =>
        exact go (f := true) (m' := m) (B' := B) (i' := i) (by rw [e]; simp only [vexec, List.replicate_succ, List.cons_append, b1])
          (by rw [e]; simp only [vexec, List.replicate_succ, List.cons_append, b2]) (by rw [e]; simp only [vexec, List.replicate_succ, List.cons_append, b3])
    · cases i with
      | nil => exact go (f := true) (m' := m) (B' := B ++ [-1]) (i' := []) (by rw [e]; simp [vexec, ins]) (by rw [e]; simp [vexec, ins]) (by rw [e]; simp [vexec, ins])
      | cons c r => exact go (f := true) (m' := m) (B' := B ++ [(c.toNat : Int)]) (i' := r) (by rw [e]; simp [vexec, ins]) (by rw [e]; simp [vexec, ins]) (by rw [e]; simp [vexec, ins])
    · exact go (m' := m+1) (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
    · exact go (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      have none1 : ∀ {l}, vbin f 21 l i = .stuck → l = List.replicate (m+1) x1 ++ y1 :: B → False := by
        intro l hv hl; subst hl; simp only [veval, vexec_bin hf, hv] at h1; cases h1
      rcases m with _ | _ | m
      · -- x 하나와 y
        have hc := K.cross _ eA f hf
        cases hv : f y1 x1 with
        | none => exact (none1 (by simp [vbin, List.replicate, hv]) rfl).elim
        | some v =>
          right; left
          rw [hv] at hc
          obtain ⟨_, U1, c1, d1⟩ := vstep h1 (f := true) (o := []) (s' := 21) (l' := B ++ [v]) (i' := i) (by rw [vexec_bin hf]; simp [vbin, List.replicate, hv, ins])
          obtain ⟨_, U3, c3, d3⟩ := vstep h3 (f := true) (o := []) (s' := 21) (l' := B ++ [v]) (i' := i) (by rw [vexec_bin hf]; simp [vbin, List.replicate, hc, ins])
          rw [d1, d3, veval_det _ _ _ _ _ _ _ _ c1 c3]
      · -- 마지막 두 사본
        obtain ⟨s2, _⟩ := K.self _ eA f hf
        cases hv : f x1 x1 with
        | none => exact (none1 (by simp [vbin, List.replicate, hv]) rfl).elim
        | some v =>
          rw [hv] at s2
          exact .inl (same2 (f := true) (l' := y1 :: B ++ [v]) (i' := i) (by rw [vexec_bin hf]; simp [vbin, List.replicate, hv, ins])
            (by rw [vexec_bin hf]; simp [vbin, List.replicate, s2, ins]))
      · obtain ⟨s2, s3⟩ := K.self _ eA f hf
        cases hv : f x1 x1 with
        | none => exact (none1 (by simp [vbin, List.replicate_succ, hv]) rfl).elim
        | some v =>
          rw [hv] at s2 s3
          exact go (f := true) (m' := m) (B' := B ++ [v]) (i' := i) (by rw [vexec_bin hf]; simp [vbin, List.replicate_succ, hv, ins])
            (by rw [vexec_bin hf]; simp [vbin, List.replicate_succ, s2, ins]) (by rw [vexec_bin hf]; simp [vbin, List.replicate_succ, s3, ins])

/-- **셋이 붙으면 진다.** 큐의 어디든 x, y, z 가 붙어 있으면, 앞의 것이 다 나간 뒤에 x 가 맨 앞에 서거나(뒤가 y)
바로 앞의 값과 함께 x 가 나가고 y 가 맨 앞에 선다(뒤가 z). 어느 쪽이든 `blocked` 이다.
다섯 실행을 나란히 돌린다: 처음, x 를 바꾼 둘, y 를 바꾼 둘. 첫 출력이 앞쪽의 값 p 이면 다섯이 모두 같은 글자로 시작한다. -/
theorem blocked3 {x y z xa xb yb yc yd zd : Int} (K1 : Trio w A x y xa xb yb) (K2 : Trio w A y z yc yd zd) (hok : ∀ k, Okay A (fetch g k)) :
    ∀ n na nb nc nd k P B i T Ta Tb Tc Td, veval w g n k 21 (P ++ x :: y :: z :: B) i = some T →
      veval w g na k 21 (P ++ xa :: y :: z :: B) i = some Ta → veval w g nb k 21 (P ++ xb :: yb :: z :: B) i = some Tb →
      veval w g nc k 21 (P ++ x :: yc :: z :: B) i = some Tc → veval w g nd k 21 (P ++ x :: yd :: zd :: B) i = some Td →
      (T = Ta ∨ T = Tb ∨ T = Tc ∨ T = Td) ∨ (∃ c r ra rb rc rd, T = c :: r ∧ Ta = c :: ra ∧ Tb = c :: rb ∧ Tc = c :: rc ∧ Td = c :: rd) ∨
      (∃ r ra rb, T = chr x :: r ∧ Ta = chr xa :: ra ∧ Tb = chr xb :: rb) ∨ (∃ r rc rd, T = chr y :: r ∧ Tc = chr yc :: rc ∧ Td = chr yd :: rd) := by
  intro n; induction n with
  | zero => intro na nb nc nd k P B i T Ta Tb Tc Td h; simp [veval] at h
  | succ n ih =>
    intro na nb nc nd k P B i T Ta Tb Tc Td h ha hb hc hd
    cases P with
    | nil =>
      rcases blocked K1 hok _ _ _ k 0 (z :: B) i T Ta Tb h ha hb with e | e | e
      · exact .inl (.inl e)
      · exact .inl (.inr (.inl e))
      · exact .inr (.inr (.inl e))
    | cons p P =>
    have go : ∀ {f P' B' i'}, (∀ u v s, vexec w (fetch g k) 21 (p :: P ++ u :: v :: s :: B) i = .ok f [] 21 (P' ++ u :: v :: s :: B') i') →
        (T = Ta ∨ T = Tb ∨ T = Tc ∨ T = Td) ∨ (∃ c r ra rb rc rd, T = c :: r ∧ Ta = c :: ra ∧ Tb = c :: rb ∧ Tc = c :: rc ∧ Td = c :: rd) ∨
        (∃ r ra rb, T = chr x :: r ∧ Ta = chr xa :: ra ∧ Tb = chr xb :: rb) ∨ (∃ r rc rd, T = chr y :: r ∧ Tc = chr yc :: rc ∧ Td = chr yd :: rd) := by
      intro f P' B' i' e
      simp only [veval, e x y z] at h
      cases c : veval w g n (next g k f) 21 (P' ++ x :: y :: z :: B') i' with
      | none => rw [c] at h; cases h
      | some U =>
        rw [c] at h; simp at h; subst h
        obtain ⟨_, Ua, ca, da⟩ := vstep ha (e _ _ _)
        obtain ⟨_, Ub, cb, db⟩ := vstep hb (e _ _ _)
        obtain ⟨_, Uc, cc, dc⟩ := vstep hc (e _ _ _)
        obtain ⟨_, Ud, cd, dd⟩ := vstep hd (e _ _ _)
        simp only [List.nil_append] at da db dc dd; subst da; subst db; subst dc; subst dd
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ c ca cb cc cd
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, e⟩
    · exact go fun u v s => by rw [e]; rfl
    · left; left
      cases na with
      | zero => simp [veval] at ha
      | succ na => simp only [veval, e, vexec] at h ha; cases h; cases ha; rfl
    · right; left
      obtain ⟨_, U, _, d⟩ := vstep h (by rw [e]; rfl)
      obtain ⟨_, Ua, _, da⟩ := vstep ha (by rw [e]; rfl)
      obtain ⟨_, Ub, _, db⟩ := vstep hb (by rw [e]; rfl)
      obtain ⟨_, Uc, _, dc⟩ := vstep hc (by rw [e]; rfl)
      obtain ⟨_, Ud, _, dd⟩ := vstep hd (by rw [e]; rfl)
      exact ⟨chr p, U, Ua, Ub, Uc, Ud, d, da, db, dc, dd⟩
    · exact go (P' := P) fun u v s => by rw [e]; rfl
    · exact go (P' := P) fun u v s => by rw [e]; rfl
    · cases i with
      | nil => exact go (f := true) (P' := p :: P) (B' := B ++ [-1]) (i' := []) fun u v s => by rw [e]; simp [vexec, ins]
      | cons c r => exact go (f := true) (P' := p :: P) (B' := B ++ [(c.toNat : Int)]) (i' := r) fun u v s => by rw [e]; simp [vexec, ins]
    · exact go (P' := p :: p :: P) fun u v s => by rw [e]; rfl
    · exact go (P' := p :: P) fun u v s => by rw [e]; rfl
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rcases P with _ | ⟨q, P⟩
      · -- 바로 앞의 값 p 와 x 를 함께 쓴다: 이제 맨 앞이 y, 바로 뒤가 z
        cases hv : f x p with
        | none => simp [veval, vexec_bin hf, vbin, hv] at h
        | some v =>
          have st : ∀ v' s, vexec w (fetch g k) 21 ([p] ++ x :: v' :: s :: B) i = .ok true [] 21 (List.replicate (0+1) v' ++ s :: (B ++ [v])) i := by
            intro v' s; rw [vexec_bin hf]; simp [vbin, hv, ins, List.replicate]
          obtain ⟨_, U, c, d⟩ := vstep h (st _ _)
          obtain ⟨_, Uc, cc, dc⟩ := vstep hc (st _ _)
          obtain ⟨_, Ud, cd, dd⟩ := vstep hd (st _ _)
          simp only [List.nil_append] at d dc dd; subst d; subst dc; subst dd
          rcases blocked K2 hok _ _ _ _ 0 _ i _ _ _ c cc cd with e | e | e
          · exact .inl (.inr (.inr (.inl e)))
          · exact .inl (.inr (.inr (.inr e)))
          · exact .inr (.inr (.inr e))
      · cases hv : f q p with
        | none => simp [veval, vexec_bin hf, vbin, hv] at h
        | some v => exact go (f := true) (P' := P) (B' := B ++ [v]) (i' := i) fun u v' s => by rw [vexec_bin hf]; simp [vbin, hv, ins]

/-- 갓 읽은 두 숫자 `56`, `66`, `67` 은 `타`·`나`·`라`·`자` 모두에서 조건을 지킨다. 넷을 섞어 써도 된다.
저장할 때 0 과 1 이 그대로이기만 하면 된다(64비트, 무한 정밀도). -/
theorem trio_raw {w : Int → Int} (h0 : w 0 = 0) (h1 : w 1 = 1) : Trio w [.sub, .div, .mod, .cmp] 53 54 54 54 55 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;> intro o ho f hf <;> simp at ho <;>
    rcases ho with e | e | e | e <;> subst e <;> simp only [binFun, Option.some.injEq] at hf <;> subst hf <;>
    simp [show Int.fdiv 54 54 = 1 from rfl, show Int.fdiv 53 53 = 1 from rfl, show Int.fdiv 54 53 = 1 from rfl, show Int.fdiv 55 54 = 1 from rfl,
      show Int.fmod 54 54 = 0 from rfl, show Int.fmod 53 53 = 0 from rfl, show Int.fmod 54 53 = 1 from rfl, show Int.fmod 55 54 = 1 from rfl, h0, h1]

/-- `타` 에서는 뒤로 옮겨져 부호와 상수가 바뀐 글자도 된다: 값이 p·a + c, q·b + d 이고 p, q 는 ±1. 셋째는 a 를 1, b 를 pq 만큼 늘린 것이다. -/
theorem trio_sub {w} (p q c d a a' b : Int) (hq : q = 1 ∨ q = -1) (h1 : p * a + c ≠ 0) (h2 : p * a' + c ≠ 0) (h3 : p * (a+1) + c ≠ 0) :
    Trio w [.sub] (p*a+c) (q*b+d) (p*a'+c) (p*(a+1)+c) (q*(b+p*q)+d) := by
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;> intro o ho f hf <;> simp at ho <;> subst ho <;> simp only [binFun, Option.some.injEq] at hf <;> subst hf
  · simp
  · have : q * (b + p * q) + d - (p * (a+1) + c) = q * b + d - (p * a + c) := by
      rcases hq with e | e <;> subst e <;> simp only [Int.mul_add, Int.mul_one, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> omega
    simp only [this]

#print axioms blocked
#print axioms blocked3
#print axioms trio_raw
#print axioms trio_sub
end Aheui
