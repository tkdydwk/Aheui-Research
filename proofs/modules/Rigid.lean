import Lower
/-! # `라`·`자`만, 또는 `따`만 쓰는 코드의 한계
  글자 `6`(54)은 입력에서 읽은 것 말고는 만들 수 없다는 사실만으로, 코드의 흐름을 보지 않고 풀이가 아님을 보인다. -/
namespace Aheui

/-! ### 저장 공간 하나만 보는 실행 -/

inductive VEff where
  | halt
  | stuck
  | ok (fwd : Bool) (out : List Char) (s : Nat) (l : List Int) (i : List Char)

def vbin (f : Int → Int → Option Int) (s : Nat) (l : List Int) (i : List Char) : VEff :=
  match l with
  | a :: b :: l => match f b a with
    | none => .stuck
    | some v => .ok true [] s (ins s v l) i
  | _ => .ok false [] s l i

def vexec (w : Int → Int) (o : Op) (s : Nat) (l : List Int) (i : List Char) : VEff :=
  match o with
  | .nop => .ok true [] s l i
  | .halt => .halt
  | .printChr => match l with
    | [] => .ok false [] s l i
    | a :: l => .ok true [chr a] s l i
  | .pop => match l with
    | [] => .ok false [] s l i
    | _ :: l => .ok true [] s l i
  | .br => match l with
    | [] => .ok false [] s l i
    | a :: l => .ok (decide (a ≠ 0)) [] s l i
  | .readChr => match i with
    | [] => .ok true [] s (ins s (-1) l) []
    | c :: r => .ok true [] s (ins s (c.toNat : Int) l) r
  | .dup => match l with
    | [] => .ok false [] s l i
    | a :: l => .ok true [] s (a :: a :: l) i
  | .sel _ => .ok true [] 21 (if s = 21 then l else []) i
  | o => match binFun w o with
    | none => .stuck
    | some f => vbin f s l i

def veval (w : Int → Int) (g : List (List Char)) : Nat → Ctl → Nat → List Int → List Char → Option (List Char)
  | 0, _, _, _, _ => none
  | n+1, k, s, l, i =>
    match vexec w (fetch g k) s l i with
    | .halt => some []
    | .stuck => none
    | .ok fwd out s' l' i' => (veval w g n (next g k fwd) s' l' i').map (out ++ ·)

/-- 쓸 수 있는 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상, 그리고 `A` 에 있는 산술·비교 -/
def Okay (A : List Op) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel 21 ∨
    (o ∈ A ∧ o ∈ arith)

structure View (m : Mem) (s : Nat) (l : List Int) (i : List Char) : Prop where
  sel : m.sel = s
  sto : m.sto s = l
  inp : m.inp = i
  q : (s = 0 ∧ m.sto 21 = []) ∨ s = 21

theorem view_set {m s l i} (h : View m s l i) (l' : List Int) : View (m.set s l') s l' i := by
  refine ⟨h.sel, by simp [Mem.set], h.inp, ?_⟩
  rcases h.q with ⟨h1, h2⟩ | h1
  · left; refine ⟨h1, ?_⟩; subst h1; simp [Mem.set, h2]
  · exact .inr h1

theorem view_push {m s l i} (h : View m s l i) (v : Int) : View (m.push s v) s (ins s v l) i := by
  have := view_set h (ins s v l)
  refine ⟨h.sel, ?_, h.inp, ?_⟩
  · have := this.sto; simp only [Mem.push, h.sto]; exact this
  · have := this.q; simp only [Mem.push, h.sto]; exact this

theorem arith_bin {w o} (h : o ∈ arith) : ∃ f, binFun w o = some f := by
  simp [arith] at h; rcases h with e | e | e | e | e | e <;> subst e <;> exact ⟨_, rfl⟩

theorem vexec_bin {w o f} (h : binFun w o = some f) (s l i) : vexec w o s l i = vbin f s l i := by
  cases o <;> simp [binFun] at h <;> subst h <;> rfl

/-- `exec` 와 `vexec` 가 어울린다. -/
def Sim : Eff → VEff → Prop
  | .halt, .halt => True
  | .stuck, .stuck => True
  | .ok f o m, .ok f' o' s l i => f = f' ∧ o = o' ∧ View m s l i
  | _, _ => False

theorem exec_view {w A o m s l i} (ho : Okay A o) (h : View m s l i) :
    Sim (exec w o m) (vexec w o s l i) := by
  have hs : m.sto m.sel = l := by rw [h.sel]; exact h.sto
  have h27 : m.sel ≠ 27 := by rw [h.sel]; rcases h.q with ⟨e, _⟩ | e <;> omega
  rcases ho with e | e | e | e | e | e | e | e | ⟨_, e⟩
  · subst e; exact ⟨rfl, rfl, h⟩
  · subst e; trivial
  · subst e; simp only [exec, vexec, hs]
    cases l with
    | nil => exact ⟨rfl, rfl, h⟩
    | cons a t => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact view_set h t
  · subst e; simp only [exec, vexec, hs]
    cases l with
    | nil => exact ⟨rfl, rfl, h⟩
    | cons a t => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact view_set h t
  · subst e; simp only [exec, vexec, hs]
    cases l with
    | nil => exact ⟨rfl, rfl, h⟩
    | cons a t => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact view_set h t
  · subst e; simp only [exec, vexec, h.inp]
    cases i with
    | nil => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact view_push h _
    | cons c r =>
      refine ⟨rfl, rfl, ?_⟩
      have h' : View { m with inp := r } s l r := ⟨h.sel, h.sto, rfl, h.q⟩
      have hp := view_push h' (c.toNat : Int)
      rw [← h.sel] at hp ⊢; exact hp
  · subst e; simp only [exec, vexec, hs]
    cases l with
    | nil => exact ⟨rfl, rfl, h⟩
    | cons a t => refine ⟨rfl, rfl, ?_⟩; simp only [h27, if_false]; rw [h.sel]; exact view_set h _
  · subst e; simp only [exec, vexec]
    refine ⟨rfl, rfl, rfl, ?_, h.inp, .inr rfl⟩
    rcases h.q with ⟨e1, e2⟩ | e1
    · subst e1; simpa using e2
    · subst e1; simpa using h.sto
  · obtain ⟨f, hf⟩ := arith_bin (w := w) e
    rw [exec_bin hf, vexec_bin hf]; unfold bin; rw [hs]
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact ⟨rfl, rfl, h⟩
    · exact ⟨rfl, rfl, h⟩
    · simp only [vbin]
      cases f b a with
      | none => trivial
      | some v => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact view_set h _

theorem eval_view {w g A} (hok : ∀ k, Okay A (fetch g k)) :
    ∀ n k m s l i, View m s l i → eval w g n k m = veval w g n k s l i := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k m s l i h
    have hs := exec_view (w := w) (hok k) h
    simp only [eval, veval]
    cases e1 : exec w (fetch g k) m <;> cases e2 : vexec w (fetch g k) s l i <;> rw [e1, e2] at hs
    all_goals first | exact hs.elim | rfl | skip
    obtain ⟨a, b, c⟩ := hs
    subst a; subst b
    simp only; rw [ih _ _ _ _ _ c]

/-! ### 한 실행의 성질: 이제부터는 `x` 를 출력할 수 없다 -/

structure Closed (w : Int → Int) (A : List Op) (N : Int → Prop) : Prop where
  eof : N (-1)
  bin : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, N b → N a → f b a = some v → N v

theorem veval_det {w g} : ∀ n n' k s l i a b, veval w g n k s l i = some a → veval w g n' k s l i = some b → a = b := by
  intro n
  induction n with
  | zero => intro n' k s l i a b h; simp [veval] at h
  | succ n ih =>
    intro n' k s l i a b h h'
    cases n' with
    | zero => simp [veval] at h'
    | succ n' =>
      simp only [veval] at h h'
      cases e : vexec w (fetch g k) s l i with
      | halt => rw [e] at h h'; cases h; cases h'; rfl
      | stuck => rw [e] at h; cases h
      | ok f o s' l' i' =>
        rw [e] at h h'; simp only at h h'
        cases h1 : veval w g n (next g k f) s' l' i' with
        | none => rw [h1] at h; cases h
        | some x =>
          cases h2 : veval w g n' (next g k f) s' l' i' with
          | none => rw [h2] at h'; cases h'
          | some y => rw [h1] at h; rw [h2] at h'; cases h; cases h'; rw [ih _ _ _ _ _ _ _ h1 h2]


theorem chr_six {v : Int} (h : v ≠ 54) : chr v ≠ '6' := by
  unfold chr; split
  · rename_i hv
    intro e
    have : (Char.ofNat v.toNat).toNat = ('6' : Char).toNat := by rw [e]
    rw [toNat_ofNat hv.2] at this
    have e6 : ('6' : Char).toNat = 54 := rfl
    omega
  · decide

theorem chr_two {v : Int} (h : v ≠ 50) : chr v ≠ '2' := by
  unfold chr; split
  · rename_i hv
    intro e
    have : (Char.ofNat v.toNat).toNat = ('2' : Char).toNat := by rw [e]
    rw [toNat_ofNat hv.2] at this
    have e6 : ('2' : Char).toNat = 50 := rfl
    omega
  · decide

/-- 값의 세 세계. `N`: 54 가 없는 세계. `P`: 54 를 읽기 전의 세계. `Z`: 스택에서 54 위에 쌓이는 값들의 세계(50 이 없다).
  `z` 는 마지막 수의 첫 글자. -/
structure Worlds (w : Int → Int) (A : List Op) (P N Z : Int → Prop) (z : Int) : Prop where
  n54 : ¬ N 54
  z50 : ¬ Z 50
  neof : N (-1)
  zeof : Z (-1)
  pn : ∀ v, P v → N v
  nz : N z
  nn : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, N b → N a → f b a = some v → N v
  pp : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, (P b ∨ b = 54) → (P a ∨ a = 54) → f b a = some v → P v
  zz : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, (Z a ∧ (Z b ∨ b = 54) ∨ a = 54 ∧ b = 54) → f b a = some v → Z v
  pz : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, P b → (Z a ∨ a = 54) → f b a = some v → N v
  az : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ a v, (P a ∨ a = 54) → f z a = some v → N v

/-- 스택 쪽 논증에 필요한 부분만 모은 것 -/
structure WorldsS (w : Int → Int) (A : List Op) (P N Z : Int → Prop) : Prop where
  n54 : ¬ N 54
  z50 : ¬ Z 50
  neof : N (-1)
  zeof : Z (-1)
  pn : ∀ v, P v → N v
  nn : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, N b → N a → f b a = some v → N v
  zz : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, (Z a ∧ (Z b ∨ b = 54) ∨ a = 54 ∧ b = 54) → f b a = some v → Z v
  pz : ∀ o ∈ A, ∀ f, binFun w o = some f → ∀ b a v, P b → (Z a ∨ a = 54) → f b a = some v → N v

theorem Worlds.toS {w A P N Z z} (W : Worlds w A P N Z z) : WorldsS w A P N Z :=
  ⟨W.n54, W.z50, W.neof, W.zeof, W.pn, W.nn, W.zz, W.pz⟩

theorem ins_all {Q : Int → Prop} {s : Nat} {v : Int} {l : List Int} (hv : Q v) (hl : ∀ x ∈ l, Q x) :
    ∀ x ∈ ins s v l, Q x := by
  intro x hx
  unfold ins at hx; split at hx
  · rcases List.mem_append.1 hx with h | h
    · exact hl x h
    · simp at h; exact h ▸ hv
  · rcases List.mem_cons.1 hx with h | h
    · exact h ▸ hv
    · exact hl x h

variable {w : Int → Int} {A : List Op} {P N Z : Int → Prop} {z : Int} {g : List (List Char)}

/-- 54 가 없는 세계에서는 `6` 을 출력할 수 없다. -/
theorem no_six (W : WorldsS w A P N Z) (hok : ∀ k, Okay A (fetch g k)) :
    ∀ n k s l i out, (∀ v ∈ l, N v) → (∀ c ∈ i, N (c.toNat : Int)) →
      veval w g n k s l i = some out → '6' ∉ out := by
  intro n
  induction n with
  | zero => intro k s l i out _ _ h; simp [veval] at h
  | succ n ih =>
    intro k s l i out hl hi h
    have go : ∀ f o s' l' i', '6' ∉ o → (∀ v ∈ l', N v) → (∀ c ∈ i', N (c.toNat : Int)) →
        (veval w g n (next g k f) s' l' i').map (o ++ ·) = some out → '6' ∉ out := by
      intro f o s' l' i' ho h1 h2 h3
      cases e : veval w g n (next g k f) s' l' i' with
      | none => rw [e] at h3; cases h3
      | some y => rw [e] at h3; cases h3; simp [ho, ih _ _ _ _ _ h1 h2 e]
    simp only [veval] at h
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, e⟩
    · rw [e] at h; exact go _ [] _ _ _ List.not_mem_nil hl hi h
    · rw [e] at h; cases h; simp
    · rw [e] at h
      cases l with
      | nil => exact go _ [] _ _ _ List.not_mem_nil hl hi h
      | cons a t =>
        refine go _ _ _ _ _ ?_ (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hi h
        have : a ≠ 54 := fun e => W.n54 (e ▸ hl a List.mem_cons_self)
        simpa using (chr_six this).symm
    · rw [e] at h
      cases l with
      | nil => exact go _ [] _ _ _ List.not_mem_nil hl hi h
      | cons a t => exact go _ [] _ _ _ List.not_mem_nil (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hi h
    · rw [e] at h
      cases l with
      | nil => exact go _ [] _ _ _ List.not_mem_nil hl hi h
      | cons a t => exact go _ [] _ _ _ List.not_mem_nil (fun v hv => hl v (List.mem_cons_of_mem _ hv)) hi h
    · rw [e] at h
      cases i with
      | nil => exact go _ [] _ _ _ List.not_mem_nil (ins_all W.neof hl) (by simp) h
      | cons c r =>
        exact go _ [] _ _ _ List.not_mem_nil (ins_all (hi c List.mem_cons_self) hl)
          (fun x hx => hi x (List.mem_cons_of_mem _ hx)) h
    · rw [e] at h
      cases l with
      | nil => exact go _ [] _ _ _ List.not_mem_nil hl hi h
      | cons a t => exact go _ [] _ _ _ List.not_mem_nil (by
          intro v hv; rcases List.mem_cons.1 hv with x | x
          · exact x ▸ hl a List.mem_cons_self
          · exact hl v x) hi h
    · rw [e] at h
      exact go _ [] _ _ _ List.not_mem_nil (by intro v hv; split at hv; exact hl v hv; cases hv) hi h
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rw [vexec_bin hf] at h
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact go _ [] _ _ _ List.not_mem_nil hl hi h
      · exact go _ [] _ _ _ List.not_mem_nil hl hi h
      · simp only [vbin] at h
        cases hv : f b a with
        | none => rw [hv] at h; cases h
        | some v =>
          rw [hv] at h
          refine go _ [] _ _ _ List.not_mem_nil (ins_all (W.nn _ eA f hf b a v (hl b (by simp)) (hl a (by simp)) hv) ?_) hi h
          intro x hx; exact hl x (by simp [hx])

/-- 답 `26…` 의 첫 글자가 `2` 이고 뒤에 `6` 이 나온다는 것의 부정 -/
def Fails (out : List Char) : Prop := out.head? = some '2' → '6' ∉ out

/-- 스택에서 54 를 읽은 뒤: 54 의 자리를 없애지 않고는 `2` 를 먼저 출력할 수 없고, 없애면 `6` 을 출력할 수 없다. -/
theorem stack_fails (W : WorldsS w A P N Z) (hok : ∀ k, Okay A (fetch g k)) :
    ∀ n k u m r i out, (∀ v ∈ u, Z v) → (∀ v ∈ r, P v) → (∀ c ∈ i, N (c.toNat : Int) ∧ Z (c.toNat : Int)) →
      veval w g n k 0 (u ++ (List.replicate m 54 ++ r)) i = some out → Fails out := by
  intro n
  induction n with
  | zero => intro k u m r i out _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro k u m r i out hu hr hi h
    -- 54 의 자리도 그 위의 값도 없는 경우
    by_cases h0 : u = [] ∧ m = 0
    · obtain ⟨e1, e2⟩ := h0; subst e1; subst e2
      intro _
      exact no_six W hok _ _ _ _ _ _ (by simpa using fun v hv => W.pn v (hr v hv)) (fun c hc => (hi c hc).1) h
    have hiN : ∀ c ∈ i, N (c.toNat : Int) := fun c hc => (hi c hc).1
    have go : ∀ f u' m' i', (∀ v ∈ u', Z v) → (∀ c ∈ i', N (c.toNat : Int) ∧ Z (c.toNat : Int)) →
        (veval w g n (next g k f) 0 (u' ++ (List.replicate m' 54 ++ r)) i').map (([] : List Char) ++ ·) = some out →
        Fails out := by
      intro f u' m' i' h1 h2 h3
      cases e : veval w g n (next g k f) 0 (u' ++ (List.replicate m' 54 ++ r)) i' with
      | none => rw [e] at h3; cases h3
      | some y => rw [e] at h3; cases h3; exact ih _ _ _ _ _ _ h1 hr h2 e
    have gN : ∀ f s' l', (∀ v ∈ l', N v) →
        (veval w g n (next g k f) s' l' i).map (([] : List Char) ++ ·) = some out → Fails out := by
      intro f s' l' h1 h3
      cases e : veval w g n (next g k f) s' l' i with
      | none => rw [e] at h3; cases h3
      | some y => rw [e] at h3; cases h3; exact fun _ => no_six W hok _ _ _ _ _ _ h1 hiN e
    -- 맨 위의 값
    obtain ⟨a, u', m', hl, ha, hu', hdup⟩ : ∃ a u' m', u ++ (List.replicate m 54 ++ r) = a :: (u' ++ (List.replicate m' 54 ++ r)) ∧
        (Z a ∨ a = 54 ∧ u' = []) ∧ (∀ v ∈ u', Z v) ∧
        ∃ u2 m2, a :: a :: (u' ++ (List.replicate m' 54 ++ r)) = u2 ++ (List.replicate m2 54 ++ r) ∧ ∀ v ∈ u2, Z v := by
      cases u with
      | cons a t =>
        exact ⟨a, t, m, rfl, .inl (hu a (by simp)), fun v hv => hu v (by simp [hv]), a :: a :: t, m, rfl, by
          intro v hv; simp at hv; rcases hv with x | x
          · exact x ▸ hu a (by simp)
          · exact hu v (by simp [x])⟩
      | nil =>
        cases m with
        | zero => exact absurd ⟨rfl, rfl⟩ h0
        | succ m => exact ⟨54, [], m, by simp [List.replicate_succ], .inr ⟨rfl, rfl⟩, by simp, [], m + 2,
            by simp [List.replicate_succ], by simp⟩
    simp only [veval] at h
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, e⟩
    · rw [e] at h; exact go _ _ _ _ hu hi h
    · rw [e] at h; cases h; simp [Fails]
    · rw [e, hl] at h
      simp only [vexec] at h
      cases e' : veval w g n (next g k true) 0 (u' ++ (List.replicate m' 54 ++ r)) i with
      | none => rw [e'] at h; cases h
      | some y =>
        rw [e'] at h; cases h
        intro h2
        have : a ≠ 50 := by
          rcases ha with x | x
          · exact fun e => W.z50 (e ▸ x)
          · rw [x.1]; decide
        exact absurd (by simpa using h2) (chr_two this)
    · rw [e, hl] at h; exact go _ _ _ _ hu' hi h
    · rw [e, hl] at h; exact go _ _ _ _ hu' hi h
    · rw [e] at h
      cases i with
      | nil =>
        exact go true ((-1) :: u) m [] (by intro v hv; rcases List.mem_cons.1 hv with x | x; exact x ▸ W.zeof; exact hu v x) (by simp)
          (by simpa [vexec, ins] using h)
      | cons c t =>
        exact go true ((c.toNat : Int) :: u) m t
          (by intro v hv; rcases List.mem_cons.1 hv with x | x; exact x ▸ (hi c (by simp)).2; exact hu v x)
          (fun x hx => hi x (by simp [hx])) (by simpa [vexec, ins] using h)
    · rw [e, hl] at h
      obtain ⟨u2, m2, e2, h2⟩ := hdup
      simp only [vexec] at h; rw [e2] at h
      exact go _ _ _ _ h2 hi h
    · rw [e] at h; exact gN _ _ _ (by simp) h
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rw [vexec_bin hf, hl] at h
      by_cases h1 : u' = [] ∧ m' = 0
      · obtain ⟨e1, e2⟩ := h1; subst e1; subst e2
        rcases r with _ | ⟨b, t⟩
        · refine go false u m i hu hi ?_
          rw [hl]; exact h
        · simp only [vbin, List.replicate_zero, List.nil_append] at h
          cases hv : f b a with
          | none => rw [hv] at h; cases h
          | some v =>
            rw [hv] at h
            refine gN _ _ _ (ins_all (W.pz _ eA f hf b a v (hr b (by simp)) (ha.imp id (·.1)) hv) ?_) h
            intro x hx; exact W.pn x (hr x (by simp [hx]))
      · obtain ⟨b, u'', m'', hl', hb, hu''⟩ : ∃ b u'' m'', u' ++ (List.replicate m' 54 ++ r) = b :: (u'' ++ (List.replicate m'' 54 ++ r)) ∧
            (Z a ∧ (Z b ∨ b = 54) ∨ a = 54 ∧ b = 54) ∧ (∀ v ∈ u'', Z v) := by
          cases u' with
          | cons b t => exact ⟨b, t, m', rfl, .inl ⟨ha.resolve_right (fun x => by simp at x), .inl (hu' b (by simp))⟩, fun v hv => hu' v (by simp [hv])⟩
          | nil =>
            cases m' with
            | zero => exact absurd ⟨rfl, rfl⟩ h1
            | succ m' => exact ⟨54, [], m', by simp [List.replicate_succ], ha.imp (⟨·, .inr rfl⟩) (⟨·.1, rfl⟩), by simp⟩
        rw [hl'] at h
        simp only [vbin] at h
        cases hv : f b a with
        | none => rw [hv] at h; cases h
        | some v =>
          rw [hv] at h
          refine go true (v :: u'') m'' i ?_ hi (by simpa [ins] using h)
          intro x hx; rcases List.mem_cons.1 hx with y | y
          · exact y ▸ W.zz _ eA f hf b a v hb hv
          · exact hu'' x y


/-! ### 두 실행의 비교 -/

/-- 두 실행의 출력이 이럴 수는 없다: 하나는 `2` 로 시작하고 `6` 을 포함하며, 다른 하나는 `-` 로 시작한다. -/
def Clash (a b : List Char) : Prop := a.head? = some '2' → '6' ∈ a → b.head? ≠ some '-'

theorem Fails.clash {a : List Char} (h : Fails a) (b : List Char) : Clash a b := fun h1 h2 => absurd h2 (h h1)

/-- 두 실행이 같은 명령을 하고 같은 것을 출력하며 관계 `R` 로 이어지면, 그 뒤만 보면 된다. -/
theorem clash_step {n n' : Nat} {k : Ctl} {s s' : Nat} {l l' : List Int} {i i' out out' : List Char}
    {f : Bool} {o : List Char} {t t' : Nat} {x x' : List Int} {j j' : List Char}
    (h : veval w g (n+1) k s l i = some out) (h' : veval w g (n'+1) k s' l' i' = some out')
    (e : vexec w (fetch g k) s l i = .ok f o t x j) (e' : vexec w (fetch g k) s' l' i' = .ok f o t' x' j')
    (ho : o = [] ∨ ∃ c, o = [c])
    (ih : ∀ a b, veval w g n (next g k f) t x j = some a → veval w g n' (next g k f) t' x' j' = some b → Clash a b) :
    Clash out out' := by
  simp only [veval, e] at h
  simp only [veval, e'] at h'
  cases h1 : veval w g n (next g k f) t x j with
  | none => rw [h1] at h; cases h
  | some a =>
    cases h2 : veval w g n' (next g k f) t' x' j' with
    | none => rw [h2] at h'; cases h'
    | some b =>
      rw [h1] at h; rw [h2] at h'; cases h; cases h'
      rcases ho with e | ⟨c, e⟩ <;> subst e
      · exact ih a b h1 h2
      · intro h3 _ h4; simp at h3 h4; rw [h3] at h4; exact absurd h4 (by decide)

/-- 한 실행만 보고 끝내기: 한 걸음 뒤가 `N` 의 세계이고 출력이 없었다. -/
theorem clash_none (W : Worlds w A P N Z z) (hok : ∀ k, Okay A (fetch g k))
    {n : Nat} {k : Ctl} {s : Nat} {l : List Int} {i out : List Char} (out' : List Char)
    (hl : ∀ v ∈ l, N v) (hi : ∀ c ∈ i, N (c.toNat : Int)) (h : veval w g n k s l i = some out) : Clash out out' :=
  fun _ h2 => absurd h2 (no_six W.toS hok _ _ _ _ _ _ hl hi h)

/-- 큐, 마지막 수의 첫 글자 `z` 를 읽은 뒤: `z` 앞에는 두 실행에서 같은 값들만 있다. -/
theorem queue_c (W : Worlds w A P N Z z) (hok : ∀ k, Okay A (fetch g k)) (z' : Int) :
    ∀ n n' k F B i out out', (∀ v ∈ F, P v ∨ v = 54) → (∀ v ∈ B, N v) → (∀ c ∈ i, N (c.toNat : Int)) →
      veval w g n k 21 (F ++ z :: B) i = some out → veval w g n' k 21 (F ++ z' :: B) i = some out' → Clash out out' := by
  intro n
  induction n with
  | zero => intro n' k F B i out out' _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro n' k F B i out out' hF hB hi h h'
    cases n' with
    | zero => simp [veval] at h'
    | succ n' =>
    cases F with
    | nil =>
      exact clash_none W hok out' (by
        intro v hv; rcases List.mem_cons.1 hv with x | x
        · exact x ▸ W.nz
        · exact hB v x) hi h
    | cons a F =>
      have hF' : ∀ v ∈ F, P v ∨ v = 54 := fun v hv => hF v (by simp [hv])
      have ha := hF a (by simp)
      rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, e⟩
      · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ (a :: F) B i _ _ hF hB hi)
      · simp only [veval, e, vexec] at h; cases h; simp [Clash]
      · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inr ⟨_, rfl⟩) (fun _ _ => ih _ _ F B i _ _ hF' hB hi)
      · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ F B i _ _ hF' hB hi)
      · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ F B i _ _ hF' hB hi)
      · cases i with
        | nil =>
          refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ?_)
          have := ih n' (next g k true) (a :: F) (B ++ [-1]) []
          simp only [ins, if_true, List.append_assoc, List.cons_append] at this ⊢
          exact this _ _ hF (by
            intro v hv; rcases List.mem_append.1 hv with x | x
            · exact hB v x
            · simp at x; exact x ▸ W.neof) (by simp)
        | cons c t =>
          refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ?_)
          have := ih n' (next g k true) (a :: F) (B ++ [(c.toNat : Int)]) t
          simp only [ins, if_true, List.append_assoc, List.cons_append] at this ⊢
          exact this _ _ hF (by
            intro v hv; rcases List.mem_append.1 hv with x | x
            · exact hB v x
            · simp at x; exact x ▸ hi c (by simp)) (fun x hx => hi x (by simp [hx]))
      · refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ (a :: a :: F) B i _ _ ?_ hB hi)
        intro v hv; simp at hv; rcases hv with x | x
        · exact x ▸ ha
        · exact hF' v x
      · exact clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ (a :: F) B i _ _ hF hB hi)
      · obtain ⟨f, hf⟩ := arith_bin (w := w) e
        cases F with
        | nil =>
          simp only [veval, vexec_bin hf, List.cons_append, List.nil_append, vbin] at h
          cases hv : f z a with
          | none => rw [hv] at h; cases h
          | some v =>
            rw [hv] at h; simp only at h
            cases h1 : veval w g n (next g k true) 21 (ins 21 v B) i with
            | none => rw [h1] at h; cases h
            | some y =>
              rw [h1] at h; cases h
              exact clash_none W hok out' (ins_all (W.az _ eA f hf a v ha hv) hB) hi h1
        | cons b F =>
          cases hv : f b a with
          | none => simp only [veval, vexec_bin hf, List.cons_append, vbin, hv] at h; cases h
          | some v =>
            refine clash_step h h' (by rw [vexec_bin hf]; simp only [List.cons_append, vbin, hv]; rfl)
              (by rw [vexec_bin hf]; simp only [List.cons_append, vbin, hv]; rfl) (.inl rfl) (fun _ _ => ?_)
            have := ih n' (next g k true) F (B ++ [v]) i
            simp only [ins, if_true, List.append_assoc, List.cons_append] at this ⊢
            exact this _ _ (fun x hx => hF' x (by simp [hx])) (by
              intro x hx; rcases List.mem_append.1 hx with y | y
              · exact hB x y
              · simp at y; exact y ▸ W.pn v (W.pp _ eA f hf b a v (hF' b (by simp)) ha hv)) hi


/-- 큐, 54 를 읽은 뒤 `z` 를 읽기 전 -/
theorem queue_b (W : Worlds w A P N Z z) (hok : ∀ k, Okay A (fetch g k)) (c c' : Char) (hc : (c.toNat : Int) = z)
    (t : List Char) (ht : ∀ x ∈ t, N (x.toNat : Int)) :
    ∀ n n' k l q out out', (∀ v ∈ l, P v ∨ v = 54) → (∀ x ∈ q, P ((x : Char).toNat : Int)) →
      veval w g n k 21 l (q ++ c :: t) = some out → veval w g n' k 21 l (q ++ c' :: t) = some out' → Clash out out' := by
  intro n
  induction n with
  | zero => intro n' k l q out out' _ _ h; simp [veval] at h
  | succ n ih =>
    intro n' k l q out out' hl hq h h'
    cases n' with
    | zero => simp [veval] at h'
    | succ n' =>
    have same : ∀ {f o x}, vexec w (fetch g k) 21 l (q ++ c :: t) = .ok f o 21 x (q ++ c :: t) →
        vexec w (fetch g k) 21 l (q ++ c' :: t) = .ok f o 21 x (q ++ c' :: t) → (o = [] ∨ ∃ c, o = [c]) →
        (∀ v ∈ x, P v ∨ v = 54) → Clash out out' :=
      fun e e' ho hx => clash_step h h' e e' ho (fun _ _ => ih _ _ _ q _ _ hx hq)
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, e⟩
    · exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hl
    · simp only [veval, e, vexec] at h; cases h; simp [Clash]
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hl
      | cons a l => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inr ⟨_, rfl⟩) (fun v hv => hl v (by simp [hv]))
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hl
      | cons a l => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun v hv => hl v (by simp [hv]))
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hl
      | cons a l => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun v hv => hl v (by simp [hv]))
    · cases q with
      | nil =>
        refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ?_)
        have := queue_c W hok (c'.toNat : Int) n n' (next g k true) l [] t
        simp only [ins, if_true, hc] at this ⊢
        exact this _ _ hl (by simp) ht
      | cons d q =>
        refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ q _ _ ?_ (fun x hx => hq x (by simp [hx])))
        exact ins_all (.inl (hq d (by simp))) hl
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hl
      | cons a l =>
        refine same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) ?_
        intro v hv; simp at hv; rcases hv with x | x
        · exact x ▸ hl a (by simp)
        · exact hl v (by simp [x])
    · exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hl
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact same (by rw [vexec_bin hf]; rfl) (by rw [vexec_bin hf]; rfl) (.inl rfl) hl
      · exact same (by rw [vexec_bin hf]; rfl) (by rw [vexec_bin hf]; rfl) (.inl rfl) hl
      · cases hv : f b a with
        | none => simp only [veval, vexec_bin hf, vbin, hv] at h; cases h
        | some v =>
          refine same (by rw [vexec_bin hf]; simp only [vbin, hv]; rfl) (by rw [vexec_bin hf]; simp only [vbin, hv]) (.inl rfl) ?_
          exact ins_all (.inl (W.pp _ eA f hf b a v (hl b (by simp)) (hl a (by simp)) hv)) (fun x hx => hl x (by simp [hx]))

/-- 54 를 읽기 전 -/
theorem front_a (W : Worlds w A P N Z z) (hok : ∀ k, Okay A (fetch g k)) (c c' : Char) (hc : (c.toNat : Int) = z)
    (t p : List Char) (hp : ∀ x ∈ p, P (x.toNat : Int)) (hr : ∀ x ∈ p ++ c :: t, N (x.toNat : Int) ∧ Z (x.toNat : Int)) :
    ∀ n n' k s l q out out', (s = 0 ∨ s = 21) → (∀ v ∈ l, P v) → (∀ x ∈ q, P ((x : Char).toNat : Int)) →
      veval w g n k s l (q ++ '6' :: (p ++ c :: t)) = some out →
      veval w g n' k s l (q ++ '6' :: (p ++ c' :: t)) = some out' → Clash out out' := by
  intro n
  induction n with
  | zero => intro n' k s l q out out' _ _ _ h; simp [veval] at h
  | succ n ih =>
    intro n' k s l q out out' hs hl hq h h'
    cases n' with
    | zero => simp [veval] at h'
    | succ n' =>
    have same : ∀ {f o x s'}, vexec w (fetch g k) s l (q ++ '6' :: (p ++ c :: t)) = .ok f o s' x (q ++ '6' :: (p ++ c :: t)) →
        vexec w (fetch g k) s l (q ++ '6' :: (p ++ c' :: t)) = .ok f o s' x (q ++ '6' :: (p ++ c' :: t)) → (o = [] ∨ ∃ c, o = [c]) →
        (s' = 0 ∨ s' = 21) → (∀ v ∈ x, P v) → Clash out out' :=
      fun e e' ho hs' hx => clash_step h h' e e' ho (fun _ _ => ih _ _ _ _ q _ _ hs' hx hq)
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, e⟩
    · exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs hl
    · simp only [veval, e, vexec] at h; cases h; simp [Clash]
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs hl
      | cons a l => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inr ⟨_, rfl⟩) hs (fun v hv => hl v (by simp [hv]))
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs hl
      | cons a l => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs (fun v hv => hl v (by simp [hv]))
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs hl
      | cons a l => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs (fun v hv => hl v (by simp [hv]))
    · cases q with
      | nil =>
        refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ?_)
        have e6 : (('6' : Char).toNat : Int) = 54 := rfl
        rw [e6]
        rcases hs with hs | hs <;> subst hs
        · intro h1 _
          have := stack_fails W.toS hok n (next g k true) [] 1 l (p ++ c :: t) _ (by simp) hl hr h1
          exact this.clash _
        · refine queue_b W hok c c' hc t (fun x hx => (hr x (by simp [hx])).1) n n' _ _ p _ _ ?_ hp
          exact ins_all (.inr rfl) (fun v hv => .inl (hl v hv))
      | cons d q =>
        refine clash_step h h' (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (fun _ _ => ih _ _ _ _ q _ _ hs ?_ (fun x hx => hq x (by simp [hx])))
        exact ins_all (hq d (by simp)) hl
    · cases l with
      | nil => exact same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs hl
      | cons a l =>
        refine same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) hs ?_
        intro v hv; simp at hv; rcases hv with x | x
        · exact x ▸ hl a (by simp)
        · exact hl v (by simp [x])
    · refine same (by rw [e]; rfl) (by rw [e]; rfl) (.inl rfl) (.inr rfl) ?_
      intro v hv; split at hv
      · exact hl v hv
      · cases hv
    · obtain ⟨f, hf⟩ := arith_bin (w := w) e
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact same (by rw [vexec_bin hf]; rfl) (by rw [vexec_bin hf]; rfl) (.inl rfl) hs hl
      · exact same (by rw [vexec_bin hf]; rfl) (by rw [vexec_bin hf]; rfl) (.inl rfl) hs hl
      · cases hv : f b a with
        | none => simp only [veval, vexec_bin hf, vbin, hv] at h; cases h
        | some v =>
          refine same (by rw [vexec_bin hf]; simp only [vbin, hv]; rfl) (by rw [vexec_bin hf]; simp only [vbin, hv]) (.inl rfl) hs ?_
          exact ins_all (W.pp _ eA f hf b a v (.inl (hl b (by simp))) (.inl (hl a (by simp))) hv) (fun x hx => hl x (by simp [hx]))

/-- 입력 두 개 `2⏎26⏎(c d…)⏎` 와 `2⏎26⏎(-d…)⏎` 를 함께 풀 수 없다. -/
theorem no_solution (src : List Char) (hok : ∀ k, Okay A (fetch (rows src) k)) (W : Worlds w A P N Z z)
    (c : Char) (d : List Char) (x x' : Int) (hc : (c.toNat : Int) = z)
    (h2 : P 50) (h10 : P 10) (hz : Z 10) (hd : ∀ y ∈ c :: d ++ ['\n'], N (y.toNat : Int) ∧ Z (y.toNat : Int))
    (vx : Valid [26, x]) (vx' : Valid [26, x'])
    (i1 : inputText [26, x] = ['2', '\n', '2'] ++ '6' :: (['\n'] ++ c :: (d ++ ['\n'])))
    (i2 : inputText [26, x'] = ['2', '\n', '2'] ++ '6' :: (['\n'] ++ '-' :: (d ++ ['\n'])))
    (o1 : ∀ out, Accept [26, x] out → out.head? = some '2' ∧ '6' ∈ out)
    (o2 : ∀ out, Accept [26, x'] out → out.head? = some '-') : ¬ Solves w src := by
  intro h
  obtain ⟨n, out, he, ha⟩ := h _ vx
  obtain ⟨n', out', he', ha'⟩ := h _ vx'
  rw [eval_view hok n start (mem0 [26, x]) 0 [] (inputText [26, x]) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, i1] at he
  rw [eval_view hok n' start (mem0 [26, x']) 0 [] (inputText [26, x']) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩, i2] at he'
  refine front_a W hok c '-' hc (d ++ ['\n']) ['\n'] ?_ ?_ n n' start 0 [] ['2', '\n', '2'] out out' (.inl rfl) (by simp) ?_ he he'
    (o1 _ ha).1 (o1 _ ha).2 (o2 _ ha')
  · intro y hy; simp at hy; subst hy; exact h10
  · intro y hy
    rcases List.mem_append.1 hy with a | a
    · simp at a; subst a; exact ⟨W.pn _ h10, hz⟩
    · exact hd y a
  · intro y hy; simp at hy; rcases hy with a | a | a <;> subst a
    · exact h2
    · exact h10
    · exact h2


/-! ### `따` -/

theorem worlds_mul (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (h4 : ∀ v, (4 : Int) ∣ v → 4 ∣ w v) :
    Worlds w [.mul] (fun v => 4 ∣ v ∨ v = 10 ∨ v = 50)
      (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 10 ∨ v = -10 ∨ v = 50 ∨ v = -50)
      (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 10 ∨ v = -10 ∨ v = 54 ∨ v = -54) 52 := by
  have key : ∀ (Q : Int → Prop) (b a v : Int), (∀ v, 4 ∣ v → Q v) → (4 ∣ b ∨ 4 ∣ a ∨ 4 ∣ b * a ∨ (-1000 ≤ b * a ∧ b * a ≤ 1000 ∧ Q (b * a))) →
      some (w (b * a)) = some v → Q v := by
    intro Q b a v hQ h e
    cases e
    rcases h with h | h | h | ⟨h1, h2, h⟩
    · exact hQ _ (h4 _ (Int.dvd_mul_of_dvd_left h))
    · exact hQ _ (h4 _ (Int.dvd_mul_of_dvd_right h))
    · exact hQ _ (h4 _ h)
    · rw [hw _ h1 h2]; exact h
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h; rcases h with h | h | h <;> simp [h]
  · intro o ho f hf b a v hb ha e
    simp at ho; subst ho; cases hf
    refine key (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 10 ∨ v = -10 ∨ v = 50 ∨ v = -50) b a v (fun _ h => .inl h) ?_ e
    rcases hb with h | h | h | h | h | h | h
    · exact .inl h
    all_goals
      subst h; rcases ha with h | h | h | h | h | h | h
      · exact .inr (.inl h)
      all_goals subst h; decide
  · intro o ho f hf b a v hb ha e
    simp at ho; subst ho; cases hf
    refine key (fun v => 4 ∣ v ∨ v = 10 ∨ v = 50) b a v (fun _ h => .inl h) ?_ e
    rcases hb with (h | h | h) | h
    · exact .inl h
    all_goals
      subst h; rcases ha with (h | h | h) | h
      · exact .inr (.inl h)
      all_goals subst h; decide
  · intro o ho f hf b a v h e
    simp at ho; subst ho; cases hf
    refine key (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 10 ∨ v = -10 ∨ v = 54 ∨ v = -54) b a v (fun _ h => .inl h) ?_ e
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hb with (h | h | h | h | h | h | h) | h
      · exact .inl h
      all_goals
        subst h; rcases ha with h | h | h | h | h | h | h
        · exact .inr (.inl h)
        all_goals subst h; decide
    · subst ha; subst hb; decide
  · intro o ho f hf b a v hb ha e
    simp at ho; subst ho; cases hf
    refine key (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 10 ∨ v = -10 ∨ v = 50 ∨ v = -50) b a v (fun _ h => .inl h) ?_ e
    rcases hb with h | h | h
    · exact .inl h
    all_goals
      subst h; rcases ha with (h | h | h | h | h | h | h) | h
      · exact .inr (.inl h)
      all_goals subst h; decide
  · intro o ho f hf a v _ e
    simp at ho; subst ho; cases hf
    exact key (fun v => 4 ∣ v ∨ v = 1 ∨ v = -1 ∨ v = 10 ∨ v = -10 ∨ v = 50 ∨ v = -50) 52 a v (fun _ h => .inl h) (.inl (by decide)) e

/-! ### `라`, `자` -/

theorem fmod_bound (b a : Int) (h : a ≠ 0) : (0 < a → 0 ≤ b.fmod a ∧ b.fmod a < a) ∧ (a < 0 → a < b.fmod a ∧ b.fmod a ≤ 0) := by
  constructor
  · intro ha; exact ⟨Int.fmod_nonneg_of_pos b ha, Int.fmod_lt_of_pos b ha⟩
  · intro ha
    have e := Int.fmod_eq_emod (a := b) (b := a)
    have h1 := Int.emod_nonneg b h
    have h2 := Int.emod_lt b h
    by_cases hd : a ∣ b
    · have := Int.emod_eq_zero_of_dvd hd
      simp only [hd, or_true, if_true] at e; omega
    · have : b % a ≠ 0 := fun x => hd (Int.dvd_of_emod_eq_zero x)
      have h3 : ¬ (0 ≤ a ∨ a ∣ b) := by rintro (x | x); omega; exact hd x
      simp only [h3, if_false] at e; omega

theorem worlds_modcmp (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) :
    Worlds w [.mod, .cmp] (fun v => -54 < v ∧ v < 54) (fun v => -54 < v ∧ v < 54) (fun v => -50 < v ∧ v < 50) 49 := by
  have key : ∀ o ∈ [Op.mod, Op.cmp], ∀ f, binFun w o = some f → ∀ b a v, -54 ≤ a → a ≤ 54 → f b a = some v →
      (v = 0 ∨ v = 1 ∨ (a < v ∧ v ≤ 0) ∨ (0 ≤ v ∧ v < a)) ∧ (a = 54 ∧ b = 54 → v = 0 ∨ v = 1) := by
    intro o ho f hf b a v h1 h2 e
    simp at ho; rcases ho with ho | ho <;> subst ho <;> cases hf
    · simp only at e
      split at e
      · cases e
      · rename_i h0
        have hb := fmod_bound b a h0
        have : -1000 ≤ b.fmod a ∧ b.fmod a ≤ 1000 := by omega
        rw [hw _ this.1 this.2] at e; cases e
        refine ⟨by omega, ?_⟩
        rintro ⟨x, y⟩; subst x; subst y; left; decide
    · simp only at e; cases e
      split <;> simp
  refine ⟨by decide, by decide, by decide, by decide, fun _ h => h, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho f hf b a v hb ha e; have := key o ho f hf b a v (by omega) (by omega) e; omega
  · intro o ho f hf b a v hb ha e; have := key o ho f hf b a v (by omega) (by omega) e; omega
  · intro o ho f hf b a v h e; have := key o ho f hf b a v (by omega) (by omega) e; omega
  · intro o ho f hf b a v hb ha e; have := key o ho f hf b a v (by omega) (by omega) e; omega
  · intro o ho f hf a v ha e; have := key o ho f hf 49 a v (by omega) (by omega) e; omega

/-! ### 정리 -/

theorem head_of_accept {xs : List Int} {out : List Char} {a b : Char} {t : List Char}
    (e : text (sort xs) = a :: b :: t) (h : Accept xs out) : out.head? = some a := by
  rcases h with h | h
  · rw [h, e]; rfl
  · rw [e] at h; cases out with
    | nil => simp at h
    | cons c r => simp at h; simp [h.1]

theorem six_of_accept {xs : List Int} {out : List Char} (e : '6' ∈ text (sort xs)) (h : Accept xs out) : '6' ∈ out := by
  rcases h with h | h
  · rw [h]; exact e
  · rw [← h] at e; simpa using e

/-- 산술이 `따` 하나뿐이고 나머지가 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 뿐이면, 글자가 몇 개든 풀이가 아니다. -/
theorem no_mul (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (h4 : ∀ v, (4 : Int) ∣ v → 4 ∣ w v)
    (src : List Char) (hok : ∀ k, Okay [.mul] (fetch (rows src) k)) : ¬ Solves w src := by
  refine no_solution src hok (worlds_mul hw h4) '4' ['4'] 44 (-4) rfl (by decide) (by decide) (by decide) (by decide)
    (by unfold Valid; decide) (by unfold Valid; decide) (by decide) (by decide) ?_ ?_
  · intro out h; exact ⟨head_of_accept (a := '2') (b := '6') (t := "\n44\n".toList) (by decide) h, six_of_accept (by decide) h⟩
  · intro out h; exact head_of_accept (a := '-') (b := '4') (t := "\n26\n".toList) (by decide) h

/-- 산술이 `라` 와 `자` 뿐이고 나머지가 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 뿐이면, 글자가 몇 개든 풀이가 아니다. -/
theorem no_modcmp (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v)
    (src : List Char) (hok : ∀ k, Okay [.mod, .cmp] (fetch (rows src) k)) : ¬ Solves w src := by
  refine no_solution src hok (worlds_modcmp hw) '1' ['1', '1'] 111 (-11) rfl (by decide) (by decide) (by decide) (by decide)
    (by unfold Valid; decide) (by unfold Valid; decide) (by decide) (by decide) ?_ ?_
  · intro out h; exact ⟨head_of_accept (a := '2') (b := '6') (t := "\n111\n".toList) (by decide) h, six_of_accept (by decide) h⟩
  · intro out h; exact head_of_accept (a := '-') (b := '1') (t := "1\n26\n".toList) (by decide) h

end Aheui
#print axioms Aheui.no_mul
#print axioms Aheui.no_modcmp
