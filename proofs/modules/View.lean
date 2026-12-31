import Lower
/-! # 저장 공간 하나만 보는 실행
  ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 과 산술만 쓰는 코드는 지금 고른 저장 공간 하나만 보고 돌릴 수 있다. -/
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
  | .push n => .ok true [] s (ins s (n : Int) l) i
  | .swap => match l with
    | a :: b :: l => .ok true [] s (b :: a :: l) i
    | _ => .ok false [] s l i
  | .printNum => match l with
    | [] => .ok false [] s l i
    | a :: l => .ok true (showInt a) s l i
  | .readNum => match parseNum i with
    | none => .stuck
    | some (v, r) => .ok true [] s (ins s v l) r
  | .mov _ => match l with
    | [] => .ok false [] s l i
    | _ :: l' => .ok true [] s (if s = 0 then l else l') i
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

/-- 쓸 수 있는 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상, 그리고 `A` 에 있는 산술·비교, 그리고 싸(기본 스택으로 옮기기). 기본 스택을 다시 고르는 명령이 없으므로, 싸 는 큐에서 `마` 와 같고 기본 스택에서는 아무 일도 하지 않는다. -/
def Okay (A : List Op) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel 21 ∨
    (o ∈ A ∧ o ∈ arith) ∨ o = .mov 0

/-- 싸 를 뺀 것 -/
def Okay' (A : List Op) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel 21 ∨
    (o ∈ A ∧ o ∈ arith)
theorem Okay'.up {A o} (h : Okay' A o) : Okay A o := by
  unfold Okay' at h; unfold Okay
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals first | (simp only [h, true_or, or_true]; done) | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))

theorem Okay.no {A o} (h : Okay A o) (hn : o ≠ .mov 0) : Okay' A o := by
  unfold Okay at h; unfold Okay'
  rcases h with h | h | h | h | h | h | h | h | h | h
  all_goals first | (simp only [h, true_or, or_true]; done) | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))) | exact absurd h hn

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

/-- 산술은 저장 공간과 입력을 건드리지 않는다. -/
theorem vexec_arith {w o s l i f out s' l' i'} (he : o ∈ arith) (h : vexec w o s l i = .ok f out s' l' i') :
    s' = s ∧ i' = i ∧ ∀ j, vexec w o s l j = .ok f out s' l' j := by
  obtain ⟨g, hg⟩ := arith_bin (w := w) he
  simp only [vexec_bin hg] at h ⊢
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
  · cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
  · simp only [vbin] at h ⊢
    cases e : g b a with
    | none => rw [e] at h; cases h
    | some v => rw [e] at h; cases h; exact ⟨rfl, rfl, fun _ => rfl⟩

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
  have go : ∀ l', View (m.set m.sel l') s l' i := fun l' => by rw [h.sel]; exact view_set h l'
  rcases ho with e | e | e | e | e | e | e | e | ⟨_, e⟩ | e
  · subst e; exact ⟨rfl, rfl, h⟩
  · subst e; trivial
  · subst e; simp only [exec, vexec, hs]; cases l <;> first | exact ⟨rfl, rfl, h⟩ | exact ⟨rfl, rfl, go _⟩
  · subst e; simp only [exec, vexec, hs]; cases l <;> first | exact ⟨rfl, rfl, h⟩ | exact ⟨rfl, rfl, go _⟩
  · subst e; simp only [exec, vexec, hs]; cases l <;> first | exact ⟨rfl, rfl, h⟩ | exact ⟨rfl, rfl, go _⟩
  · subst e; simp only [exec, vexec, h.inp]
    cases i with
    | nil => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact view_push h _
    | cons c r =>
      refine ⟨rfl, rfl, ?_⟩
      have h' : View { m with inp := r } s l r := ⟨h.sel, h.sto, rfl, h.q⟩
      have hp := view_push h' (c.toNat : Int)
      rw [← h.sel] at hp ⊢; exact hp
  · subst e; simp only [exec, vexec, hs, h27, if_false]; cases l <;> first | exact ⟨rfl, rfl, h⟩ | exact ⟨rfl, rfl, go _⟩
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
  · subst e; simp only [exec, vexec, hs]
    cases l with
    | nil => exact ⟨rfl, rfl, h⟩
    | cons a l =>
      refine ⟨rfl, rfl, ?_⟩
      rcases h.q with ⟨e0, e1⟩ | e0
      · subst e0
        refine ⟨h.sel, ?_, h.inp, .inl ⟨rfl, ?_⟩⟩
        · simp [Mem.set, Mem.push, h.sel, ins]
        · simp [Mem.set, Mem.push, h.sel, e1]
      · subst e0
        refine ⟨h.sel, ?_, h.inp, .inr rfl⟩
        simp [Mem.set, Mem.push, h.sel]

/-- 망 까지 쓸 수 있을 때 -/
def Okn (A : List Op) (o : Op) : Prop := Okay A o ∨ o = .printNum
/-- 망, 파 와 상수까지 쓸 수 있을 때 -/
def Okw (A : List Op) (o : Op) : Prop := Okn A o ∨ o = .swap ∨ ∃ n, o = .push n
/-- 싸 는 빼고 망 은 넣는다. -/
def Okq (A : List Op) (o : Op) : Prop := Okay' A o ∨ o = .printNum

/-- 상수를 넣는 명령과 방, 망 까지 쓸 수 있을 때. 어떤 것을 쓰는지도 `A` 에 적는다. -/
def Okx (A : List Op) (o : Op) : Prop := Okay A o ∨ (∃ n, o = .push n ∧ o ∈ A) ∨ (o = .readNum ∧ o ∈ A) ∨ o = .printNum ∧ o ∈ A
theorem Okay.mono {A B o} (h : Okay A o) (hs : o ∈ A → o ∈ B) : Okay B o := by
  unfold Okay at h ⊢
  rcases h with h | h | h | h | h | h | h | h | ⟨h1, h2⟩ | h
  all_goals first | (simp only [h, true_or, or_true]; done) | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hs h1, h2⟩))))))))
theorem exec_viewx {w A o m s l i} (ho : Okx A o) (h : View m s l i) : Sim (exec w o m) (vexec w o s l i) := by
  rcases ho with ho | ⟨n, e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact exec_view ho h
  · subst e; refine ⟨rfl, rfl, ?_⟩
    have := view_push h (n : Int)
    rw [← h.sel] at this ⊢; exact this
  · subst e; simp only [exec, vexec, h.inp]
    cases parseNum i with
    | none => trivial
    | some p =>
      refine ⟨rfl, rfl, ?_⟩
      have h' : View { m with inp := p.2 } s l p.2 := ⟨h.sel, h.sto, rfl, h.q⟩
      have hp := view_push h' p.1
      rw [← h.sel] at hp ⊢; exact hp
  · subst e
    have hs : m.sto m.sel = l := by rw [h.sel]; exact h.sto
    simp only [exec, vexec, hs]
    cases l with
    | nil => exact ⟨rfl, rfl, h⟩
    | cons a l => exact ⟨rfl, rfl, by rw [h.sel]; exact view_set h l⟩

theorem eval_viewx {w g A} (hok : ∀ k, Okx A (fetch g k)) :
    ∀ n k m s l i, View m s l i → eval w g n k m = veval w g n k s l i := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k m s l i h
    have hs := exec_viewx (w := w) (hok k) h
    simp only [eval, veval]
    cases e1 : exec w (fetch g k) m <;> cases e2 : vexec w (fetch g k) s l i <;> rw [e1, e2] at hs
    all_goals first | exact hs.elim | rfl | skip
    obtain ⟨a, b, c⟩ := hs
    subst a; subst b
    simp only; rw [ih _ _ _ _ _ c]

theorem eval_view {w g A} (hok : ∀ k, Okay A (fetch g k)) :
    ∀ n k m s l i, View m s l i → eval w g n k m = veval w g n k s l i := eval_viewx fun k => .inl (hok k)

theorem exec_vieww {w A o m s l i} (ho : Okw A o) (h : View m s l i) : Sim (exec w o m) (vexec w o s l i) := by
  rcases ho with (ho | ho) | ho | ⟨n, ho⟩
  · exact exec_view ho h
  · exact exec_viewx (A := [.printNum]) (.inr (.inr (.inr ⟨ho, by simp [ho]⟩))) h
  · subst ho
    have hs : m.sto m.sel = l := by rw [h.sel]; exact h.sto
    simp only [exec, vexec, hs]
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨rfl, rfl, h⟩
    · exact ⟨rfl, rfl, h⟩
    · exact ⟨rfl, rfl, by rw [h.sel]; exact view_set h _⟩
  · exact exec_viewx (A := [.push n]) (.inr (.inl ⟨n, ho, by simp [ho]⟩)) h
theorem eval_vieww {w g A} (hok : ∀ k, Okw A (fetch g k)) :
    ∀ n k m s l i, View m s l i → eval w g n k m = veval w g n k s l i := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k m s l i h
    have hs := exec_vieww (w := w) (hok k) h
    simp only [eval, veval]
    cases e1 : exec w (fetch g k) m <;> cases e2 : vexec w (fetch g k) s l i <;> rw [e1, e2] at hs
    all_goals first | exact hs.elim | rfl | skip
    obtain ⟨a, b, c⟩ := hs
    subst a; subst b
    simp only; rw [ih _ _ _ _ _ c]

/-- 끝까지 가는 실행에서 한 걸음을 떼어 낸다 -/
theorem veval_ok {w g n k s l i T f o s' l' i'} (e : vexec w (fetch g k) s l i = .ok f o s' l' i') (h : veval w g (n+1) k s l i = some T) :
    ∃ T', veval w g n (next g k f) s' l' i' = some T' ∧ T = o ++ T' := by
  simp only [veval, e] at h
  obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h; exact ⟨x, e2, e3.symm⟩
theorem vstep {w g n k s l i T f o s' l' i'} (h : veval w g n k s l i = some T) (e : vexec w (fetch g k) s l i = .ok f o s' l' i') :
    ∃ m T', veval w g m (next g k f) s' l' i' = some T' ∧ T = o ++ T' := by
  cases n with
  | zero => cases h
  | succ n => exact ⟨n, veval_ok e h⟩
/-- 아무것도 찍지 않는 걸음. 남은 걸음이 준다. -/
theorem vstep' {w g n k s l i T f s' l' i'} (h : veval w g n k s l i = some T) (e : vexec w (fetch g k) s l i = .ok f [] s' l' i') :
    ∃ m, m + 1 ≤ n ∧ veval w g m (next g k f) s' l' i' = some T := by
  cases n with
  | zero => cases h
  | succ n => obtain ⟨T', h1, rfl⟩ := veval_ok e h; exact ⟨n, Nat.le_refl _, h1⟩

theorem veval_det {w g} : ∀ n n' k s l i a b, veval w g n k s l i = some a → veval w g n' k s l i = some b → a = b := by
  intro n
  induction n with
  | zero => intro n' k s l i a b h; cases h
  | succ n ih =>
    intro n' k s l i a b h h'
    cases n' with
    | zero => cases h'
    | succ n' =>
      cases e : vexec w (fetch g k) s l i with
      | halt => simp only [veval, e] at h h'; cases h; cases h'; rfl
      | stuck => simp only [veval, e] at h; cases h
      | ok f o s' l' i' =>
        obtain ⟨x, h1, rfl⟩ := veval_ok e h
        obtain ⟨y, h2, rfl⟩ := veval_ok e h'
        rw [ih _ _ _ _ _ _ _ h1 h2]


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

end Aheui
