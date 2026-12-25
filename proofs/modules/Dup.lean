import Basic
/-!
  ㅃ(복제) 없이는 정렬할 수 없다.
  y ∈ {1,3,4} 만 다른 세 입력 "2 2 y" 를 나란히 실행한다. 복제가 없으면 y 에 의존하는 값은
  언제나 한 자리에만 있고, 그 값은 (가) 한 번 출력되거나 (나) ㅊ 으로 한 번 검사되고 사라진다.
-/
namespace Aheui

abbrev K := Fin 3

/-! ### last(통로의 마지막 값)만 다른 두 상태는 같은 출력을 낸다 -/

structure Same (m m' : Mem) : Prop where
  sel : m.sel = m'.sel
  inp : m.inp = m'.inp
  sto : ∀ i, m.sto i = m'.sto i

def EffSame : Eff → Eff → Prop
  | .halt, .halt => True
  | .stuck, .stuck => True
  | .ok f o m, .ok f' o' m' => f = f' ∧ o = o' ∧ Same m m'
  | _, _ => False

theorem Same.set {m m'} (h : Same m m') (i l) : Same (m.set i l) (m'.set i l) :=
  ⟨h.sel, h.inp, fun j => by simp only [Mem.set]; split; rfl; exact h.sto j⟩

theorem Same.push {m m'} (h : Same m m') (i v) : Same (m.push i v) (m'.push i v) := by
  have h1 := h.set i (ins i v (m.sto i))
  refine ⟨h1.sel, h1.inp, ?_⟩
  intro j; have := h1.sto j
  simp only [Mem.push, Mem.set, h.sto i] at this ⊢; exact this

theorem exec_same {w o m m'} (hd : o ≠ .dup) (h : Same m m') :
    EffSame (exec w o m) (exec w o m') := by
  have hs := h.sto m.sel
  cases hb : binFun w o with
  | some g =>
    rw [exec_bin hb, exec_bin hb]
    unfold bin
    rw [← h.sel, ← hs]
    split
    · split
      · trivial
      · exact ⟨rfl, rfl, h.set _ _⟩
    · exact ⟨rfl, rfl, h⟩
  | none =>
    cases o <;> simp [binFun] at hb <;> simp only [exec]
    case dup => exact absurd rfl hd
    case nop => exact ⟨rfl, rfl, h⟩
    case halt => trivial
    case push n => rw [← h.sel]; exact ⟨rfl, rfl, h.push _ _⟩
    case sel i => exact ⟨rfl, rfl, rfl, h.inp, h.sto⟩
    case readNum =>
      rw [← h.inp]
      cases parseNum m.inp with
      | none => trivial
      | some p =>
        rw [← h.sel]
        exact ⟨rfl, rfl, Same.push (m := {m with inp := p.2}) (m' := ⟨m.sel, m'.sto, m'.last, p.2⟩)
          ⟨rfl, rfl, h.sto⟩ _ _⟩
    case readChr =>
      rw [← h.inp, ← h.sel]
      cases m.inp with
      | nil => exact ⟨rfl, rfl, h.push _ _⟩
      | cons c r =>
        exact ⟨rfl, rfl, Same.push (m := {m with inp := r}) (m' := ⟨m.sel, m'.sto, m'.last, r⟩)
          ⟨rfl, rfl, h.sto⟩ _ _⟩
    all_goals
      rw [← h.sel, ← hs]
      cases m.sto m.sel with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons a l => ?_
    case swap.cons =>
      cases l with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons b l => exact ⟨rfl, rfl, h.set _ _⟩
    case mov.cons => exact ⟨rfl, rfl, (h.set _ _).push _ _⟩
    all_goals exact ⟨rfl, rfl, h.set _ _⟩

theorem eval_same {w g} (hd : ∀ k, fetch g k ≠ .dup) : ∀ n n' k m m' out out', Same m m' →
    eval w g n k m = some out → eval w g n' k m' = some out' → out = out' := by
  intro n
  induction n with
  | zero => intro n' k m m' out out' _ h; simp [eval] at h
  | succ n ih =>
    intro n' k m m' out out' hp h h'
    cases n' with
    | zero => simp [eval] at h'
    | succ n' =>
      have hc := exec_same (w := w) (hd k) hp
      simp only [eval] at h h'
      cases e1 : exec w (fetch g k) m with
      | halt =>
        cases e2 : exec w (fetch g k) m' <;> rw [e1, e2] at hc <;> try exact hc.elim
        rw [e1] at h; rw [e2] at h'; cases h; cases h'; rfl
      | stuck => rw [e1] at h; cases h
      | ok f o m1 =>
        cases e2 : exec w (fetch g k) m' with
        | halt => rw [e1, e2] at hc; exact hc.elim
        | stuck => rw [e2] at h'; cases h'
        | ok f' o' m1' =>
          rw [e1, e2] at hc
          obtain ⟨hf, ho, hr⟩ := hc
          subst hf; subst ho
          rw [e1] at h; rw [e2] at h'
          simp only at h h'
          cases h3 : eval w g n (next g k f) m1 with
          | none => rw [h3] at h; cases h
          | some x =>
            cases h4 : eval w g n' (next g k f) m1' with
            | none => rw [h4] at h'; cases h'
            | some x' =>
              rw [h3] at h; rw [h4] at h'; cases h; cases h'
              rw [ih _ _ _ _ _ _ hr h3 h4]

/-! ### 세 실행의 묶음 -/

/-- i 번 저장 공간만 빼고 모두 같다 -/
structure Off (i : Nat) (ms : K → Mem) : Prop where
  sel : ∀ a b, (ms a).sel = (ms b).sel
  inp : ∀ a b, (ms a).inp = (ms b).inp
  sto : ∀ j, j ≠ i → ∀ a b, (ms a).sto j = (ms b).sto j

/-- 딱 한 자리만 다른 리스트의 묶음 -/
def HList (F : K → List Int) : Prop :=
  ∃ (pre post : List Int) (v : K → Int), ∀ k, F k = pre ++ v k :: post

def Hole (ms : K → Mem) : Prop := ∃ i, Off i ms ∧ HList (fun k => (ms k).sto i)

def AllSame (ms : K → Mem) : Prop := ∀ a b, Same (ms a) (ms b)

/-- y 만 다른 세 입력 -/
def I : K → List Char
  | 0 => ['2','\n','2','\n','1','\n']
  | 1 => ['2','\n','2','\n','3','\n']
  | 2 => ['2','\n','2','\n','4','\n']

/-- y 를 아직 읽지 않은 상태 -/
def Unread (ms : K → Mem) : Prop :=
  (∀ a b, (ms a).sel = (ms b).sel) ∧ (∀ j a b, (ms a).sto j = (ms b).sto j) ∧
  ∃ p, p < 5 ∧ ∀ k, (ms k).inp = (I k).drop p

theorem AllSame.off {ms} (h : AllSame ms) (i : Nat) : Off i ms :=
  ⟨fun a b => (h a b).sel, fun a b => (h a b).inp, fun j _ a b => (h a b).sto j⟩

theorem Off.set {i ms} (h : Off i ms) (l : List Int) : AllSame (fun k => (ms k).set i l) := by
  intro a b
  refine ⟨h.sel a b, h.inp a b, ?_⟩
  intro j; simp only [Mem.set]; split
  · rfl
  · rename_i hj; exact h.sto j hj a b

theorem Off.setH {i ms} (h : Off i ms) {F} (hF : HList F) : Hole (fun k => (ms k).set i (F k)) := by
  refine ⟨i, ⟨h.sel, h.inp, ?_⟩, ?_⟩
  · intro j hj a b; simp only [Mem.set, if_neg hj]; exact h.sto j hj a b
  · obtain ⟨p, q, v, hv⟩ := hF
    exact ⟨p, q, v, fun k => by simp only [Mem.set, if_pos]; exact hv k⟩

theorem HList.ins {F} (h : HList F) (i : Nat) (a : Int) : HList (fun k => Aheui.ins i a (F k)) := by
  obtain ⟨p, q, v, hv⟩ := h
  by_cases hi : i = 21
  · exact ⟨p, q ++ [a], v, fun k => by simp [Aheui.ins, hi, hv k]⟩
  · exact ⟨a :: p, q, v, fun k => by simp [Aheui.ins, hi, hv k]⟩

theorem hlist_ins (i : Nat) (v : K → Int) (l : List Int) : HList (fun k => Aheui.ins i (v k) l) := by
  by_cases hi : i = 21
  · exact ⟨l, [], v, fun k => by simp [Aheui.ins, hi]⟩
  · exact ⟨[], l, v, fun k => by simp [Aheui.ins, hi]⟩

/-- 공통 저장 공간 s 를 공통 값으로 바꿔도 구멍은 그대로 -/
theorem Hole.set_ne {i ms} (h : Off i ms) (hF : HList (fun k => (ms k).sto i)) {s} (hs : s ≠ i)
    (l : List Int) : Off i (fun k => (ms k).set s l) ∧ HList (fun k => ((ms k).set s l).sto i) := by
  refine ⟨⟨h.sel, h.inp, ?_⟩, ?_⟩
  · intro j hj a b; simp only [Mem.set]; split
    · rfl
    · exact h.sto j hj a b
  · have : i ≠ s := fun e => hs e.symm
    simpa only [Mem.set, if_neg this] using hF

theorem Hole.congr {ms ms' : K → Mem} (h : Hole ms) (h1 : ∀ k, (ms' k).sel = (ms k).sel)
    (h2 : ∀ k, (ms' k).inp = (ms k).inp) (h3 : ∀ k j, (ms' k).sto j = (ms k).sto j) : Hole ms' := by
  obtain ⟨i, ho, p, q, v, hv⟩ := h
  exact ⟨i, ⟨fun a b => by rw [h1, h1]; exact ho.sel a b, fun a b => by rw [h2, h2]; exact ho.inp a b,
    fun j hj a b => by rw [h3, h3]; exact ho.sto j hj a b⟩, p, q, v, fun k => by simp only [h3]; exact hv k⟩

/-- 구멍 상태에 공통 값을 넣기 -/
theorem Hole.push {ms} (h : Hole ms) (t : Nat) (a : Int) : Hole (fun k => (ms k).push t a) := by
  obtain ⟨i, ho, hF⟩ := h
  by_cases ht : t = i
  · subst ht
    exact (ho.setH (hF.ins t a)).congr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · have h1 := Hole.set_ne ho hF ht (ins t a ((ms 0).sto t))
    exact Hole.congr ⟨i, h1.1, h1.2⟩ (fun _ => rfl) (fun _ => rfl)
      (fun k j => by simp only [Mem.push, Mem.set]; rw [ho.sto t ht k 0])

/-- 구멍 없는 상태에 실행마다 다른 값을 넣으면 구멍 상태 -/
theorem AllSame.pushH {ms} (h : AllSame ms) (t : Nat) (v : K → Int) :
    Hole (fun k => (ms k).push t (v k)) := by
  have h1 := (h.off t).setH (hlist_ins t v ((ms 0).sto t))
  exact h1.congr (fun _ => rfl) (fun _ => rfl)
    (fun k j => by simp only [Mem.push, Mem.set]; rw [(h k 0).sto t])

/-! ### 한 걸음 -/

/-- 출력 조각: 모두 줄바꿈이 없거나, 모두 한 글자 -/
def Piece (D : K → List Char) : Prop := (∀ k, nl (D k) = 0) ∨ (∀ k, (D k).length = 1)

def Rel (ms : K → Mem) : Prop := Hole ms ∨ Unread ms

/-- 세 실행의 한 걸음에서 가능한 일 -/
inductive Step3 (e : K → Eff) : Prop
  | stuck (k) (h : e k = .stuck)
  | halt (h : ∀ k, e k = .halt)
  | common (f o) (ms : K → Mem) (h : ∀ k, e k = .ok f o (ms k)) (hr : Rel ms)
  | test (f : K → Bool) (ms : K → Mem) (h : ∀ k, e k = .ok (f k) [] (ms k)) (hr : AllSame ms)
  | print (D : K → List Char) (ms : K → Mem) (h : ∀ k, e k = .ok true (D k) (ms k))
      (hD : Piece D) (hr : AllSame ms)

/-- 다루는 저장 공간이 세 실행에서 같을 때 쓰는 변환 -/
structure Good (s : Nat) (T : Mem → Mem) : Prop where
  hole : ∀ ms : K → Mem, ∀ i, i ≠ s → Off i ms → HList (fun k => (ms k).sto i) → Hole (fun k => T (ms k))
  unread : ∀ ms : K → Mem, Unread ms → Unread (fun k => T (ms k))

theorem good_id (s) : Good s id :=
  ⟨fun _ i _ h1 h2 => ⟨i, h1, h2⟩, fun _ h => h⟩

theorem good_sel (s j) : Good s (fun m => { m with sel := j }) :=
  ⟨fun _ i _ h1 h2 => ⟨i, ⟨fun _ _ => rfl, h1.inp, h1.sto⟩, h2⟩, fun _ h => ⟨fun _ _ => rfl, h.2.1, h.2.2⟩⟩

theorem unread_set {ms} (h : Unread ms) (s l) : Unread (fun k => (ms k).set s l) := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro j a b; simp only [Mem.set]; split
  · rfl
  · exact h.2.1 j a b

theorem unread_push {ms} (h : Unread ms) (t a) : Unread (fun k => (ms k).push t a) := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro j x y; simp only [Mem.push, Mem.set]; split
  · rw [h.2.1 t x y]
  · exact h.2.1 j x y

theorem good_set (s l) : Good s (fun m => m.set s l) :=
  ⟨fun _ i hi h1 h2 => ⟨i, Hole.set_ne h1 h2 (fun e => hi e.symm) l⟩, fun _ h => unread_set h s l⟩

theorem good_push (s t a) : Good s (fun m => m.push t a) :=
  ⟨fun _ i _ h1 h2 => Hole.push ⟨i, h1, h2⟩ t a, fun _ h => unread_push h t a⟩

theorem good_setpush (s l t a) : Good s (fun m => (m.set s l).push t a) :=
  ⟨fun _ i hi h1 h2 => Hole.push ⟨i, Hole.set_ne h1 h2 (fun e => hi e.symm) l⟩ t a,
   fun _ h => unread_push (unread_set h s l) t a⟩

/-- 다루는 저장 공간의 내용이 세 실행에서 같은 경우 -/
theorem common_step {w o} (hd : o ≠ .dup) (h1 : o ≠ .readNum) (h2 : o ≠ .readChr) (s L) :
    (∀ m : Mem, m.sel = s → m.sto s = L → exec w o m = .stuck) ∨
    (∀ m : Mem, m.sel = s → m.sto s = L → exec w o m = .halt) ∨
    ∃ f out T, Good s T ∧ ∀ m : Mem, m.sel = s → m.sto s = L → exec w o m = .ok f out (T m) := by
  cases hb : binFun w o with
  | some g =>
    match L with
    | [] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by
        rw [exec_bin hb]; unfold bin; rw [e1, e2]; rfl⟩)
    | [x] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by
        rw [exec_bin hb]; unfold bin; rw [e1, e2]; rfl⟩)
    | a :: b :: l =>
      cases hv : g b a with
      | none => exact .inl fun m e1 e2 => by rw [exec_bin hb]; unfold bin; rw [e1, e2]; simp only [hv]
      | some v => exact .inr (.inr ⟨true, [], _, good_set s (ins s v l), fun m e1 e2 => by
          rw [exec_bin hb]; unfold bin; rw [e1, e2]; simp only [hv]⟩)
  | none =>
    cases o <;> simp [binFun] at hb
    case dup => exact absurd rfl hd
    case readNum => exact absurd rfl h1
    case readChr => exact absurd rfl h2
    case nop => exact .inr (.inr ⟨true, [], _, good_id s, fun m _ _ => rfl⟩)
    case halt => exact .inr (.inl fun _ _ _ => rfl)
    case push n => exact .inr (.inr ⟨true, [], _, good_push s s n, fun m e1 _ => by simp only [exec, e1]⟩)
    case sel i => exact .inr (.inr ⟨true, [], _, good_sel s i, fun m _ _ => rfl⟩)
    all_goals
      match L with
      | [] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by simp only [exec, e1, e2]; rfl⟩)
      | a :: l => ?_
    case br => exact .inr (.inr ⟨decide (a ≠ 0), [], _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case pop => exact .inr (.inr ⟨true, [], _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case printNum => exact .inr (.inr ⟨true, showInt a, _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case printChr => exact .inr (.inr ⟨true, [chr a], _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case mov i => exact .inr (.inr ⟨true, [], _, good_setpush s l i a, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case swap =>
      match l with
      | [] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by simp only [exec, e1, e2]; rfl⟩)
      | b :: l => exact .inr (.inr ⟨true, [], _, good_set s (b :: a :: l), fun m e1 e2 => by simp only [exec, e1, e2]⟩)

/-- 구멍이 있는 저장 공간을 다루는 경우 -/
theorem hole_step {w o} (hd : o ≠ .dup) (h1 : o ≠ .readNum) (h2 : o ≠ .readChr) {ms : K → Mem} {s}
    (ho : Off s ms) (hsel : ∀ k, (ms k).sel = s) (hF : HList (fun k => (ms k).sto s)) :
    Step3 (fun k => exec w o (ms k)) := by
  obtain ⟨pre, post, v, hv⟩ := hF
  replace hv : ∀ k, (ms k).sto s = pre ++ v k :: post := hv
  have hh : Hole ms := ⟨s, ho, pre, post, v, hv⟩
  cases hb : binFun w o with
  | some g =>
    have key : ∀ k, exec w o (ms k) = match pre ++ v k :: post with
        | a :: b :: l => (match g b a with
          | none => .stuck
          | some x => .ok true [] ((ms k).set s (ins s x l)))
        | _ => .ok false [] (ms k) := by
      intro k; rw [exec_bin hb]; unfold bin; rw [hsel k, hv k]
      try (rcases pre ++ v k :: post with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl)
    match pre with
    | a :: b :: p =>
      cases hg : g b a with
      | none => exact .stuck 0 (by simp only [key, List.cons_append, hg])
      | some x =>
        refine .common true [] (fun k => (ms k).set s (ins s x (p ++ v k :: post)))
          (fun k => by simp only [key, List.cons_append, hg]) (.inl (ho.setH ?_))
        exact HList.ins ⟨p, post, v, fun _ => rfl⟩ s x
    | [a] =>
      by_cases hs : ∃ k, g (v k) a = none
      · obtain ⟨k, hk⟩ := hs
        exact .stuck k (by simp only [key, List.cons_append, List.nil_append, hk])
      · have : ∀ k, ∃ x, g (v k) a = some x := fun k => by
          cases hg : g (v k) a with
          | none => exact absurd ⟨k, hg⟩ hs
          | some x => exact ⟨x, rfl⟩
        obtain ⟨x, hx⟩ := Classical.axiomOfChoice this
        exact .common true [] (fun k => (ms k).set s (ins s (x k) post))
          (fun k => by simp only [key, List.cons_append, List.nil_append, hx]) (.inl (ho.setH (hlist_ins s x post)))
    | [] =>
      match post with
      | [] => exact .common false [] ms (fun k => by simp only [key, List.nil_append]) (.inl hh)
      | b :: l =>
        by_cases hs : ∃ k, g b (v k) = none
        · obtain ⟨k, hk⟩ := hs
          exact .stuck k (by simp only [key, List.nil_append, hk])
        · have : ∀ k, ∃ x, g b (v k) = some x := fun k => by
            cases hg : g b (v k) with
            | none => exact absurd ⟨k, hg⟩ hs
            | some x => exact ⟨x, rfl⟩
          obtain ⟨x, hx⟩ := Classical.axiomOfChoice this
          exact .common true [] (fun k => (ms k).set s (ins s (x k) l))
            (fun k => by simp only [key, List.nil_append, hx]) (.inl (ho.setH (hlist_ins s x l)))
  | none =>
    cases o <;> simp [binFun] at hb
    case dup => exact absurd rfl hd
    case readNum => exact absurd rfl h1
    case readChr => exact absurd rfl h2
    case nop => exact .common true [] ms (fun _ => rfl) (.inl hh)
    case halt => exact .halt fun _ => rfl
    case push n =>
      exact .common true [] _ (fun k => by simp only [exec, hsel k]) (.inl (hh.push s n))
    case sel i =>
      exact .common true [] _ (fun k => rfl)
        (.inl ⟨s, ⟨fun _ _ => rfl, ho.inp, ho.sto⟩, pre, post, v, hv⟩)
    case swap =>
      match pre with
      | a :: b :: p =>
        exact .common true [] (fun k => (ms k).set s (b :: a :: (p ++ v k :: post)))
          (fun k => by simp only [exec, hsel k, hv k, List.cons_append])
          (.inl (ho.setH ⟨b :: a :: p, post, v, fun _ => rfl⟩))
      | [a] =>
        exact .common true [] (fun k => (ms k).set s (v k :: a :: post))
          (fun k => by simp only [exec, hsel k, hv k, List.cons_append, List.nil_append])
          (.inl (ho.setH ⟨[], a :: post, v, fun _ => rfl⟩))
      | [] =>
        match post with
        | [] => exact .common false [] ms (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inl hh)
        | b :: l =>
          exact .common true [] (fun k => (ms k).set s (b :: v k :: l))
            (fun k => by simp only [exec, hsel k, hv k, List.nil_append])
            (.inl (ho.setH ⟨[b], l, v, fun _ => rfl⟩))
    all_goals
      match pre with
      | [] => ?_
      | a :: p => ?_
    case br.refine_1 =>
      exact .test (fun k => decide (v k ≠ 0)) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (ho.set post)
    case br.refine_2 =>
      exact .common (decide (a ≠ 0)) [] (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case pop.refine_1 =>
      exact .test (fun _ => true) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (ho.set post)
    case pop.refine_2 =>
      exact .common true [] (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case printNum.refine_1 =>
      exact .print (fun k => showInt (v k)) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inl fun k => nl_showInt _) (ho.set post)
    case printNum.refine_2 =>
      exact .common true (showInt a) (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case printChr.refine_1 =>
      exact .print (fun k => [chr (v k)]) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inr fun k => rfl) (ho.set post)
    case printChr.refine_2 =>
      exact .common true [chr a] (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case mov.refine_1 i =>
      exact .common true [] (fun k => ((ms k).set s post).push i (v k))
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inl ((ho.set post).pushH i v))
    case mov.refine_2 i =>
      exact .common true [] (fun k => ((ms k).set s (p ++ v k :: post)).push i a)
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append])
        (.inl (Hole.push (ho.setH ⟨p, post, v, fun _ => rfl⟩) i a))

theorem step3_common {w o} (hd : o ≠ .dup) (h1 : o ≠ .readNum) (h2 : o ≠ .readChr) {ms : K → Mem} {s L}
    (hsel : ∀ k, (ms k).sel = s) (hL : ∀ k, (ms k).sto s = L)
    (hT : ∀ T, Good s T → Rel (fun k => T (ms k))) : Step3 (fun k => exec w o (ms k)) := by
  rcases common_step (w := w) hd h1 h2 s L with h | h | ⟨f, out, T, hg, h⟩
  · exact .stuck 0 (h _ (hsel 0) (hL 0))
  · exact .halt fun k => h _ (hsel k) (hL k)
  · exact .common f out _ (fun k => h _ (hsel k) (hL k)) (hT T hg)

/-- 구멍 상태에서 읽기: 세 실행의 남은 입력이 같다 -/
theorem read_hole {ms : K → Mem} (hh : Hole ms) (r : List Char) (v : Int) :
    Hole (fun k => ({ ms k with inp := r } : Mem).push (ms k).sel v) := by
  obtain ⟨i, ho, hF⟩ := hh
  have : Hole (fun k => ({ ms k with inp := r } : Mem)) := ⟨i, ⟨ho.sel, fun _ _ => rfl, ho.sto⟩, hF⟩
  exact (this.push (ms 0).sel v).congr (fun _ => rfl) (fun _ => rfl)
    (fun k j => by simp only [Mem.push, Mem.set, ho.sel k 0])

theorem num0 : ∀ k : K, parseNum ((I k).drop 0) = some (2, (I k).drop 2) := by decide
theorem num1 : parseNum ((I 0).drop 1) = none := by decide
theorem num2 : ∀ k : K, parseNum ((I k).drop 2) = some (2, (I k).drop 4) := by decide
theorem num3 : parseNum ((I 0).drop 3) = none := by decide
def yv : K → Int | 0 => 1 | 1 => 3 | 2 => 4
def yc : K → Char | 0 => '1' | 1 => '3' | 2 => '4'
theorem num4 : ∀ k : K, parseNum ((I k).drop 4) = some (yv k, []) := by decide
theorem chr0 : ∀ k : K, (I k).drop 0 = '2' :: (I k).drop 1 := by decide
theorem chr1 : ∀ k : K, (I k).drop 1 = '\n' :: (I k).drop 2 := by decide
theorem chr2 : ∀ k : K, (I k).drop 2 = '2' :: (I k).drop 3 := by decide
theorem chr3 : ∀ k : K, (I k).drop 3 = '\n' :: (I k).drop 4 := by decide
theorem chr4 : ∀ k : K, (I k).drop 4 = yc k :: ['\n'] := by decide

theorem step3 {w o} (hd : o ≠ .dup) {ms : K → Mem} (h : Rel ms) : Step3 (fun k => exec w o (ms k)) := by
  rcases h with hh | hu
  · obtain ⟨i, ho, hF⟩ := hh
    have hh : Hole ms := ⟨i, ho, hF⟩
    by_cases h1 : o = .readNum
    · subst h1
      cases hp : parseNum (ms 0).inp with
      | none => exact .stuck 0 (by simp only [exec, hp])
      | some p =>
        exact .common true [] _ (fun k => by simp only [exec, ho.inp k 0, hp]) (.inl (read_hole hh p.2 p.1))
    · by_cases h2 : o = .readChr
      · subst h2
        cases hp : (ms 0).inp with
        | nil =>
          refine .common true [] (fun k => (ms k).push (ms k).sel (-1))
            (fun k => by simp only [exec, ho.inp k 0, hp]) (.inl ?_)
          exact (hh.push (ms 0).sel (-1)).congr (fun _ => rfl) (fun _ => rfl)
            (fun k j => by simp only [Mem.push, Mem.set, ho.sel k 0])
        | cons c r =>
          exact .common true [] _ (fun k => by simp only [exec, ho.inp k 0, hp]) (.inl (read_hole hh r c.toNat))
      · by_cases hs : i = (ms 0).sel
        · exact hole_step hd h1 h2 (hs ▸ ho) (fun k => ho.sel k 0) (hs ▸ hF)
        · exact step3_common hd h1 h2 (fun k => ho.sel k 0)
            (fun k => ho.sto _ (fun e => hs e.symm) k 0) (fun T hg => .inl (hg.hole ms i hs ho hF))
  · have hu' := hu
    obtain ⟨hs, hst, p, hp, hi⟩ := hu
    have same : ∀ r : List Char, AllSame (fun k => ({ ms k with inp := r } : Mem)) :=
      fun r a b => ⟨hs a b, rfl, fun j => hst j a b⟩
    have hpush : ∀ (F : K → List Char) (v : K → Int) (r : List Char), (∀ k, F k = r) →
        Hole (fun k => ({ ms k with inp := F k } : Mem).push (ms k).sel (v k)) := by
      intro F v r hr
      exact ((same r).pushH (ms 0).sel v).congr (fun _ => rfl) (fun k => hr k)
        (fun k j => by simp only [Mem.push, Mem.set, hs k 0])
    have hnext : ∀ (q : Nat) (v : Int), q < 5 →
        Unread (fun k => ({ ms k with inp := (I k).drop q } : Mem).push (ms k).sel v) := by
      intro q v hq
      refine ⟨hs, ?_, q, hq, fun k => rfl⟩
      intro j a b; simp only [Mem.push, Mem.set, hs a b]; split
      · rw [hst _ a b]
      · exact hst j a b
    by_cases h1 : o = .readNum
    · subst h1
      match p, hp with
      | 0, _ => exact .common true [] _ (fun k => by simp only [exec, hi, num0 k]) (.inr (hnext 2 2 (by decide)))
      | 1, _ => exact .stuck 0 (by simp only [exec, hi, num1])
      | 2, _ => exact .common true [] _ (fun k => by simp only [exec, hi, num2 k]) (.inr (hnext 4 2 (by decide)))
      | 3, _ => exact .stuck 0 (by simp only [exec, hi, num3])
      | 4, _ =>
        exact .common true [] _ (fun k => by simp only [exec, hi, num4 k])
          (.inl (hpush (fun _ => []) yv [] fun _ => rfl))
    · by_cases h2 : o = .readChr
      · subst h2
        match p, hp with
        | 0, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr0 k]) (.inr (hnext 1 (('2'.toNat : Nat) : Int) (by decide)))
        | 1, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr1 k]) (.inr (hnext 2 (('\n'.toNat : Nat) : Int) (by decide)))
        | 2, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr2 k]) (.inr (hnext 3 (('2'.toNat : Nat) : Int) (by decide)))
        | 3, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr3 k]) (.inr (hnext 4 (('\n'.toNat : Nat) : Int) (by decide)))
        | 4, _ =>
          exact .common true [] _ (fun k => by simp only [exec, hi, chr4 k])
            (.inl (hpush (fun _ => ['\n']) (fun k => ((yc k).toNat : Int)) ['\n'] fun _ => rfl))
      · exact step3_common hd h1 h2 (fun k => hs k 0) (fun k => hst _ k 0) (fun T hg => .inr (hg.unread ms hu'))

/-! ### 결론: 두 실행의 출력이 같거나, 한 조각만 다르다 -/

def Concl (outs : K → List Char) : Prop :=
  (∃ a b, a ≠ b ∧ outs a = outs b) ∨
  ∃ A B D, (∀ k, outs k = A ++ D k ++ B) ∧ Piece D

theorem Concl.prefix {outs : K → List Char} (o : List Char) (h : Concl outs) :
    Concl (fun k => o ++ outs k) := by
  rcases h with ⟨a, b, h1, h2⟩ | ⟨A, B, D, h1, h2⟩
  · exact .inl ⟨a, b, h1, by simp only [h2]⟩
  · exact .inr ⟨o ++ A, B, D, fun k => by simp only [h1 k, List.append_assoc], h2⟩

theorem dup_free {w g} (hd : ∀ k, fetch g k ≠ .dup) : ∀ N (ns : K → Nat) k ms outs, ns 0 ≤ N → Rel ms →
    (∀ i, eval w g (ns i) k (ms i) = some (outs i)) → Concl outs := by
  intro N
  induction N with
  | zero =>
    intro ns k ms outs h0 _ h
    have := h 0; rw [Nat.le_zero.1 h0] at this; simp [eval] at this
  | succ N ih =>
    intro ns k ms outs h0 hr h
    have hpos : ∀ i, ∃ n', ns i = n' + 1 := by
      intro i
      cases e : ns i with
      | zero => have := h i; rw [e] at this; simp [eval] at this
      | succ n' => exact ⟨n', rfl⟩
    obtain ⟨ns', hns⟩ := Classical.axiomOfChoice hpos
    have h' : ∀ i, (match exec w (fetch g k) (ms i) with
      | .halt => some []
      | .stuck => none
      | .ok fwd out m' => (eval w g (ns' i) (next g k fwd) m').map (out ++ ·)) = some (outs i) := by
      intro i; have := h i; rw [hns i] at this; exact this
    cases step3 (w := w) (hd k) hr with
    | stuck i hi => have := h' i; simp only at hi; rw [hi] at this; cases this
    | halt hi =>
      left; refine ⟨0, 1, by decide, ?_⟩
      have a0 := h' 0; have a1 := h' 1
      simp only at hi; rw [hi] at a0 a1; rw [← Option.some.inj a0, ← Option.some.inj a1]
    | common f o ms' he hr' =>
      have : ∀ i, ∃ x, eval w g (ns' i) (next g k f) (ms' i) = some x ∧ outs i = o ++ x := by
        intro i; have a := h' i; simp only at he; rw [he i] at a; simp only at a
        cases e : eval w g (ns' i) (next g k f) (ms' i) with
        | none => rw [e] at a; cases a
        | some x => rw [e] at a; exact ⟨x, rfl, (Option.some.inj a).symm⟩
      obtain ⟨xs, hx⟩ := Classical.axiomOfChoice this
      have hc := ih ns' _ ms' xs (by have := hns 0; omega) hr' (fun i => (hx i).1)
      have : outs = fun i => o ++ xs i := funext fun i => (hx i).2
      rw [this]; exact hc.prefix o
    | test f ms' he hr' =>
      have : ∀ i, eval w g (ns' i) (next g k (f i)) (ms' i) = some (outs i) := by
        intro i; have a := h' i; simp only at he; rw [he i] at a; simp only at a
        cases e : eval w g (ns' i) (next g k (f i)) (ms' i) with
        | none => rw [e] at a; cases a
        | some x => rw [e] at a; simpa using a
      have two : ∀ a b, f a = f b → outs a = outs b := by
        intro a b hab
        have e1 := this a; rw [hab] at e1
        exact eval_same hd _ _ _ _ _ _ _ (hr' a b) e1 (this b)
      left
      by_cases h01 : f 0 = f 1
      · exact ⟨0, 1, by decide, two _ _ h01⟩
      · by_cases h02 : f 0 = f 2
        · exact ⟨0, 2, by decide, two _ _ h02⟩
        · refine ⟨1, 2, by decide, two _ _ ?_⟩
          cases h3 : f 0 <;> cases h4 : f 1 <;> cases h5 : f 2 <;> simp_all
    | print D ms' he hD hr' =>
      have : ∀ i, ∃ x, eval w g (ns' i) (next g k true) (ms' i) = some x ∧ outs i = D i ++ x := by
        intro i; have a := h' i; simp only at he; rw [he i] at a; simp only at a
        cases e : eval w g (ns' i) (next g k true) (ms' i) with
        | none => rw [e] at a; cases a
        | some x => rw [e] at a; exact ⟨x, rfl, (Option.some.inj a).symm⟩
      obtain ⟨xs, hx⟩ := Classical.axiomOfChoice this
      right
      refine ⟨[], xs 0, D, fun i => ?_, hD⟩
      rw [(hx i).2, eval_same hd _ _ _ _ _ _ _ (hr' i 0) (hx i).1 (hx 0).1]; rfl

end Aheui
