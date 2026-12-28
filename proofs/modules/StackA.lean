import Seven
/-! # 정리 S (1): 스택 하나만 쓰는 기계 -/
namespace Aheui

/-- 스택과 입력을 뺀 나머지 상태: 제어, 고른 곳, 통로에 마지막으로 넣은 값 -/
structure Md where
  k : Ctl
  s : Nat
  p : Int

structure Cfg where
  q : Md
  l : List Int
  i : List Char

/-- 명령이 스택에 하는 일 -/
inductive Act where
  | halt
  | rd (r : List Char → Option (Int × List Char))   -- 읽어서 넣기
  | free (p : Int) (u : List Int)                    -- 보지 않고 u 를 얹기
  | reset (s : Nat)                                  -- 빈 스택으로 옮기기
  | one (h : Int → Bool × List Char × Int × List Int)  -- 하나 꺼내고 얹기
  | two (h : Int → Int → Option (List Int))            -- 둘 꺼내고 얹기

def rchr : List Char → Option (Int × List Char)
  | [] => some (-1, [])
  | c :: r => some ((c.toNat : Int), r)

def upP (s : Nat) (v p : Int) : Int := if s = 27 then v else p

def act (w : Int → Int) (o : Op) (s : Nat) (p : Int) : Act :=
  match o with
  | .nop => .free p []
  | .halt => .halt
  | .push n => .free (upP s n p) [(n : Int)]
  | .readNum => .rd parseNum
  | .readChr => .rd rchr
  | .sel j => if s = j then .free p [] else .reset j
  | .printNum => .one fun a => (true, showInt a, p, [])
  | .printChr => .one fun a => (true, [chr a], p, [])
  | .pop => .one fun _ => (true, [], p, [])
  | .br => .one fun a => (decide (a ≠ 0), [], p, [])
  | .dup => .one fun a => (true, [], p, [if s = 27 then p else a, a])
  | .mov j => .one fun a => (true, [], upP j a p, if j = s then [a] else [])
  | .swap => .two fun a b => some [b, a]
  | o => match binFun w o with
    | none => .halt
    | some f => .two fun a b => (f b a).map ([·])

inductive SR where
  | halt
  | stuck
  | ok (o : List Char) (c : Cfg)

def Md.go (g : List (List Char)) (q : Md) (f : Bool) (s : Nat) (p : Int) : Md := ⟨next g q.k f, s, p⟩

def sstep (w : Int → Int) (g : List (List Char)) (c : Cfg) : SR :=
  match act w (fetch g c.q.k) c.q.s c.q.p with
  | .halt => .halt
  | .rd r => match r c.i with
    | none => .stuck
    | some (v, i) => .ok [] ⟨c.q.go g true c.q.s (upP c.q.s v c.q.p), v :: c.l, i⟩
  | .free p u => .ok [] ⟨c.q.go g true c.q.s p, u ++ c.l, c.i⟩
  | .reset s => .ok [] ⟨c.q.go g true s c.q.p, [], c.i⟩
  | .one h => match c.l with
    | [] => .ok [] ⟨c.q.go g false c.q.s c.q.p, [], c.i⟩
    | a :: l => .ok (h a).2.1 ⟨c.q.go g (h a).1 c.q.s (h a).2.2.1, (h a).2.2.2 ++ l, c.i⟩
  | .two h => match c.l with
    | a :: b :: l => match h a b with
      | none => .stuck
      | some u => .ok [] ⟨c.q.go g true c.q.s c.q.p, u ++ l, c.i⟩
    | l => .ok [] ⟨c.q.go g false c.q.s c.q.p, l, c.i⟩

def seval (w : Int → Int) (g : List (List Char)) : Nat → Cfg → Option (List Char)
  | 0, _ => none
  | n+1, c => match sstep w g c with
    | .halt => some []
    | .stuck => none
    | .ok o c' => (seval w g n c').map (o ++ ·)

/-- 기본 스택 말고는 고르는 곳이 t 하나뿐이고(큐가 아님), t 로 옮기는 명령도 없다. -/
def OneStack (t : Nat) (o : Op) : Prop := (∀ j, o = .sel j → j = t) ∧ (∀ j, o = .mov j → t = 0)

structure SView (t : Nat) (m : Mem) (q : Md) (l : List Int) (i : List Char) : Prop where
  sel : m.sel = q.s
  last : m.last = q.p
  sto : m.sto q.s = l
  inp : m.inp = i
  z : (q.s = 0 ∧ m.sto t = []) ∨ q.s = t

theorem exec_sview {w t g o m q l i} (ht : t ≠ 21) (hk : fetch g q.k = o) (ho : OneStack t o) (h : SView t m q l i) :
    match exec w o m, sstep w g ⟨q, l, i⟩ with
    | .halt, .halt => True
    | .stuck, .stuck => True
    | .ok f out m', .ok out' c => out = out' ∧ c.q.k = next g q.k f ∧ SView t m' c.q c.l c.i
    | _, _ => False := by
  obtain ⟨ms, st, la, inp⟩ := m
  obtain ⟨k, s, p⟩ := q
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5 hk
  subst h1; subst h2; subst h4
  have hs : ms ≠ 21 := by rcases h5 with h | h <;> omega
  have key : ∀ (l' : List Int) (q' : Md) (la' : Int) (i' : List Char), q'.s = ms → q'.p = la' →
      SView t { (Mem.set ⟨ms, st, la, inp⟩ ms l') with last := la', inp := i' } q' l' i' := by
    intro l' q' la' i' e1 e2
    refine ⟨e1.symm, e2.symm, by simp [Mem.set, e1], rfl, ?_⟩
    rw [e1]
    by_cases hst : ms = t
    · exact .inr hst
    · rcases h5 with ⟨a, b⟩ | a
      · left; refine ⟨a, ?_⟩; simp [Mem.set, Ne.symm hst, b]
      · exact absurd a hst
  have hpop : ∀ (f : Bool) (l' : List Int), SView t (Mem.set ⟨ms, st, la, inp⟩ ms l') (Md.go g ⟨k, ms, la⟩ f ms la) l' inp :=
    fun f l' => key l' _ la inp rfl rfl
  have hsame : ∀ f, SView t ⟨ms, st, la, inp⟩ (Md.go g ⟨k, ms, la⟩ f ms la) l inp := by
    intro f; exact ⟨rfl, rfl, h3, rfl, h5⟩
  have hpush : ∀ (v : Int) (i' : List Char),
      SView t (Mem.push ⟨ms, st, la, i'⟩ ms v) (Md.go g ⟨k, ms, la⟩ true ms (upP ms v la)) (v :: l) i' := by
    intro v i'
    have := key (v :: l) (Md.go g ⟨k, ms, la⟩ true ms (upP ms v la)) (upP ms v la) i' rfl rfl
    simpa [Mem.push, Mem.set, ins, hs, h3, upP] using this
  have hbin : ∀ (f : Int → Int → Option Int), binFun w o = some f →
      match exec w o ⟨ms, st, la, inp⟩, sstep w g ⟨⟨k, ms, la⟩, l, inp⟩ with
      | .halt, .halt => True
      | .stuck, .stuck => True
      | .ok f out m', .ok out' c => out = out' ∧ c.q.k = next g k f ∧ SView t m' c.q c.l c.i
      | _, _ => False := by
    intro f hf
    have ha : act w o ms la = .two fun a b => (f b a).map ([·]) := by
      cases o <;> simp [binFun] at hf <;> subst hf <;> rfl
    rw [exec_bin hf]
    simp only [bin, sstep, hk, ha, h3]
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨rfl, rfl, hsame _⟩
    · exact ⟨rfl, rfl, hsame _⟩
    · simp only
      cases f b a with
      | none => trivial
      | some v => simp only [Option.map_some, ins, hs, if_false]; exact ⟨trivial, rfl, hpop _ _⟩
  cases o with
  | nop => simp only [exec, sstep, hk, act]; exact ⟨trivial, rfl, hsame _⟩
  | halt => simp only [exec, sstep, hk, act]
  | add => exact hbin _ rfl
  | mul => exact hbin _ rfl
  | sub => exact hbin _ rfl
  | div => exact hbin _ rfl
  | mod => exact hbin _ rfl
  | cmp => exact hbin _ rfl
  | br => simp only [exec, sstep, hk, act, h3]; cases l with
    | nil => exact ⟨rfl, rfl, hsame _⟩
    | cons a l => exact ⟨rfl, rfl, hpop _ _⟩
  | pop => simp only [exec, sstep, hk, act, h3]; cases l with
    | nil => exact ⟨rfl, rfl, hsame _⟩
    | cons a l => exact ⟨rfl, rfl, hpop _ _⟩
  | printNum => simp only [exec, sstep, hk, act, h3]; cases l with
    | nil => exact ⟨rfl, rfl, hsame _⟩
    | cons a l => exact ⟨rfl, rfl, hpop _ _⟩
  | printChr => simp only [exec, sstep, hk, act, h3]; cases l with
    | nil => exact ⟨rfl, rfl, hsame _⟩
    | cons a l => exact ⟨rfl, rfl, hpop _ _⟩
  | push n => simp only [exec, sstep, hk, act]; exact ⟨trivial, rfl, hpush _ _⟩
  | readNum =>
    simp only [exec, sstep, hk, act]
    cases parseNum inp with
    | none => trivial
    | some x => exact ⟨rfl, rfl, hpush _ _⟩
  | readChr =>
    simp only [exec, sstep, hk, act]
    cases inp with
    | nil => exact ⟨rfl, rfl, hpush _ _⟩
    | cons c r => exact ⟨rfl, rfl, hpush _ _⟩
  | dup => simp only [exec, sstep, hk, act, h3]; cases l with
    | nil => exact ⟨rfl, rfl, hsame _⟩
    | cons a l => exact ⟨rfl, rfl, hpop _ _⟩
  | swap => simp only [exec, sstep, hk, act, h3]; rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
            · exact ⟨rfl, rfl, hsame _⟩
            · exact ⟨rfl, rfl, hsame _⟩
            · exact ⟨rfl, rfl, hpop _ _⟩
  | sel j =>
    have hj := ho.1 j rfl
    simp only [exec, sstep, hk, act]
    by_cases hsj : ms = j
    · simp only [hsj, if_true]; subst hsj; exact ⟨trivial, rfl, hsame _⟩
    · simp only [hsj, if_false]
      refine ⟨trivial, rfl, rfl, rfl, ?_, rfl, .inr hj⟩
      rcases h5 with ⟨_, b⟩ | a
      · rw [← hj] at b; exact b
      · exact absurd (a.trans hj.symm) hsj
  | mov j =>
    have ht0 := ho.2 j rfl
    have hms : ms = 0 := by rcases h5 with h | h <;> omega
    simp only [exec, sstep, hk, act, h3]; cases l with
    | nil => exact ⟨rfl, rfl, hsame _⟩
    | cons a l =>
      refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, .inr (by simp only [Md.go]; omega)⟩
      · simp [Mem.push, Mem.set, Md.go, upP]
      · subst hms
        by_cases hj : j = 0
        · subst hj; simp [Mem.push, Mem.set, Md.go, ins]
        · simp [Mem.push, Mem.set, Md.go, hj, Ne.symm hj]

theorem eval_sview {w t g} (ht : t ≠ 21) (ho : ∀ k, OneStack t (fetch g k)) :
    ∀ n m q l i, SView t m q l i → eval w g n q.k m = seval w g n ⟨q, l, i⟩ := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m q l i h
    have hs := exec_sview (w := w) ht rfl (ho q.k) h
    simp only [eval, seval]
    revert hs
    cases exec w (fetch g q.k) m <;> cases sstep w g ⟨q, l, i⟩ <;> intro hs
    all_goals first | exact hs.elim | rfl | skip
    obtain ⟨a, b, c⟩ := hs
    subst a; simp only; rw [← b, ih _ _ _ _ c]

/-! ### 걸음 수를 정한 실행 -/

def run (w : Int → Int) (g : List (List Char)) : Nat → Cfg → Option (List Char × Cfg)
  | 0, c => some ([], c)
  | n+1, c => match sstep w g c with
    | .ok o c' => (run w g n c').map fun x => (o ++ x.1, x.2)
    | _ => none

variable {w : Int → Int} {g : List (List Char)}

theorem run_succ {n c o c' o' d} (h : sstep w g c = .ok o c') (h' : run w g n c' = some (o', d)) :
    run w g (n+1) c = some (o ++ o', d) := by simp [run, h, h']

theorem run_add : ∀ {n m c o c' o' d}, run w g n c = some (o, c') → run w g m c' = some (o', d) →
    run w g (n+m) c = some (o ++ o', d) := by
  intro n
  induction n with
  | zero => intro m c o c' o' d h h'; simp [run] at h; obtain ⟨a, b⟩ := h; subst a; subst b; simpa using h'
  | succ n ih =>
    intro m c o c' o' d h h'
    simp only [run] at h
    cases e : sstep w g c with
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h
    | ok o1 c1 =>
      rw [e] at h; simp only at h
      cases e2 : run w g n c1 with
      | none => rw [e2] at h; cases h
      | some x =>
        obtain ⟨o2, c2⟩ := x
        rw [e2] at h; simp at h; obtain ⟨a, b⟩ := h; subst a; subst b
        rw [Nat.add_right_comm, run_succ e (ih e2 h')]; simp

theorem seval_run : ∀ {n m c o c'} , run w g n c = some (o, c') → seval w g (n+m) c = (seval w g m c').map (o ++ ·) := by
  intro n
  induction n with
  | zero => intro m c o c' h; simp [run] at h; obtain ⟨a, b⟩ := h; subst a; subst b; simp
  | succ n ih =>
    intro m c o c' h
    simp only [run] at h
    cases e : sstep w g c with
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h
    | ok o1 c1 =>
      rw [e] at h; simp only at h
      cases e2 : run w g n c1 with
      | none => rw [e2] at h; cases h
      | some x =>
        obtain ⟨o2, c2⟩ := x
        rw [e2] at h; simp at h; obtain ⟨a, b⟩ := h; subst a; subst b
        rw [Nat.add_right_comm]; simp only [seval, e, ih e2, Option.map_map]
        congr 1; funext x; simp

theorem seval_det : ∀ {n n' c a b}, seval w g n c = some a → seval w g n' c = some b → a = b := by
  intro n
  induction n with
  | zero => intro n' c a b h; simp [seval] at h
  | succ n ih =>
    intro n' c a b h h'
    cases n' with
    | zero => simp [seval] at h'
    | succ n' =>
      simp only [seval] at h h'
      cases e : sstep w g c with
      | halt => rw [e] at h h'; cases h; cases h'; rfl
      | stuck => rw [e] at h; cases h
      | ok o c' =>
        rw [e] at h h'; simp only at h h'
        cases h1 : seval w g n c' with
        | none => rw [h1] at h; cases h
        | some x =>
          cases h2 : seval w g n' c' with
          | none => rw [h2] at h'; cases h'
          | some y => rw [h1] at h; rw [h2] at h'; cases h; cases h'; rw [ih h1 h2]

/-- 끝나는 실행은 도중의 상태에서도 끝나고, 출력은 이어 붙인 것이다. 남은 걸음은 줄어든다. -/
theorem seval_split : ∀ {n N c o c' T}, run w g n c = some (o, c') → seval w g N c = some T →
    ∃ T' m, T = o ++ T' ∧ seval w g m c' = some T' ∧ N = n + m := by
  intro n
  induction n with
  | zero => intro N c o c' T h h'; simp [run] at h; obtain ⟨a, b⟩ := h; subst a; subst b; exact ⟨T, N, rfl, h', by omega⟩
  | succ n ih =>
    intro N c o c' T h h'
    cases N with
    | zero => simp [seval] at h'
    | succ N =>
      simp only [run] at h; simp only [seval] at h'
      cases e : sstep w g c with
      | halt => rw [e] at h; cases h
      | stuck => rw [e] at h; cases h
      | ok o1 c1 =>
        rw [e] at h h'; simp only at h h'
        cases e2 : run w g n c1 with
        | none => rw [e2] at h; cases h
        | some x =>
          cases e3 : seval w g N c1 with
          | none => rw [e3] at h'; cases h'
          | some y =>
            obtain ⟨o2, c2⟩ := x
            rw [e2] at h; rw [e3] at h'; simp at h h'
            obtain ⟨a, b⟩ := h; subst a; subst b; subst h'
            obtain ⟨T', m, a, b, c⟩ := ih e2 e3
            exact ⟨T', m, by simp [a], b, by omega⟩

end Aheui
