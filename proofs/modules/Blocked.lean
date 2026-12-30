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

/-- 갓 읽은 두 숫자 `56`, `66`, `67` 은 `타`·`나`·`라`·`자` 모두에서 조건을 지킨다. 넷을 섞어 써도 된다.
저장할 때 0 과 1 이 그대로이기만 하면 된다(64비트, 무한 정밀도). -/
theorem trio_raw {w : Int → Int} (h0 : w 0 = 0) (h1 : w 1 = 1) : Trio w [.sub, .div, .mod, .cmp] 53 54 54 54 55 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;> intro o ho f hf <;> simp at ho <;>
    rcases ho with e | e | e | e <;> subst e <;> simp only [binFun, Option.some.injEq] at hf <;> subst hf <;>
    simp [show Int.fdiv 54 54 = 1 from rfl, show Int.fdiv 53 53 = 1 from rfl, show Int.fdiv 54 53 = 1 from rfl, show Int.fdiv 55 54 = 1 from rfl,
      show Int.fmod 54 54 = 0 from rfl, show Int.fmod 53 53 = 0 from rfl, show Int.fmod 54 53 = 1 from rfl, show Int.fmod 55 54 = 1 from rfl, h0, h1]

#print axioms blocked
#print axioms trio_raw
end Aheui
