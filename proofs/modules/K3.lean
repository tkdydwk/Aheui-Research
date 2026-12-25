import K2
/-!
  # 명령 종류 수의 최솟값
  * 어떤 풀이든 (ㅇ 을 빼고) 서로 다른 명령이 6가지 이상 필요하고, 6가지만 쓰는 풀이가 있다.
  * `밯` 없이 풀려면 7가지 이상 필요하고, 7가지만 쓰는 풀이가 있다.
-/
namespace Aheui

/-! ## 기본 스택만 쓰는 메모리 -/

def M (l : List Int) (i : List Char) : Mem := ⟨0, fun j => if j = 0 then l else [], 0, i⟩

theorem M_set (l l' i) : (M l i).set 0 l' = M l' i := by
  unfold M Mem.set
  simp only [Mem.mk.injEq, true_and, and_true]
  funext j; split <;> rfl

theorem M_push (l i v) : (M l i).push 0 v = M (v :: l) i := by
  unfold Mem.push
  have : ins 0 v ((M l i).sto 0) = v :: l := rfl
  rw [this, M_set]; rfl

theorem mem0_M (xs : List Int) : mem0 xs = M [] (inputText xs) := by
  unfold mem0 M
  simp only [Mem.mk.injEq, and_true, true_and]
  funext j; split <;> rfl

/-- 산술 정규화가 절댓값 2000 이하의 수를 바꾸지 않는다. -/
def Mid (w : Int → Int) : Prop := ∀ v : Int, -2000 ≤ v → v ≤ 2000 → w v = v
theorem mid_id : Mid id := fun _ _ _ => rfl

variable {w : Int → Int}

theorem run_dup (t : Tree) (a l i) : (Tree.op .dup t).run w (M (a :: l) i) = t.run w (M (a :: a :: l) i) := by
  have : exec w .dup (M (a :: l) i) = .ok true [] (M (a :: a :: l) i) := by
    show Eff.ok true [] ((M (a :: l) i).set 0 (a :: a :: l)) = _
    rw [M_set]
  simp only [Tree.run, this, map_nil]

theorem run_sub (t : Tree) (a b l i) : (Tree.op .sub t).run w (M (a :: b :: l) i) = t.run w (M (w (b - a) :: l) i) := by
  have : exec w .sub (M (a :: b :: l) i) = .ok true [] (M (w (b - a) :: l) i) := by
    show Eff.ok true [] ((M (a :: b :: l) i).set 0 (w (b - a) :: l)) = _
    rw [M_set]
  simp only [Tree.run, this, map_nil]

theorem run_cmp (t : Tree) (a b l i) :
    (Tree.op .cmp t).run w (M (a :: b :: l) i) = t.run w (M ((if a ≤ b then 1 else 0) :: l) i) := by
  have : exec w .cmp (M (a :: b :: l) i) = .ok true [] (M ((if a ≤ b then 1 else 0) :: l) i) := by
    show Eff.ok true [] ((M (a :: b :: l) i).set 0 ((if a ≤ b then 1 else 0) :: l)) = _
    rw [M_set]
  simp only [Tree.run, this, map_nil]

theorem run_br (t1 t0 : Tree) (a l i) :
    (Tree.br t1 t0).run w (M (a :: l) i) = if a = 0 then t0.run w (M l i) else t1.run w (M l i) := by
  have : exec w .br (M (a :: l) i) = .ok (decide (a ≠ 0)) [] (M l i) := by
    show Eff.ok (decide (a ≠ 0)) [] ((M (a :: l) i).set 0 l) = _
    rw [M_set]
  simp only [Tree.run, this]
  by_cases h : a = 0
  · simp only [h, ne_eq, not_true_eq_false, decide_false, map_nil, if_true]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, map_nil, if_false]

theorem run_readNum (t : Tree) (l i v r) (h : parseNum i = some (v, r)) :
    (Tree.op .readNum t).run w (M l i) = t.run w (M (v :: l) r) := by
  have : exec w .readNum (M l i) = .ok true [] (M (v :: l) r) := by
    have h' : parseNum (M l i).inp = some (v, r) := h
    simp only [exec, h']
    show Eff.ok true [] ((M l r).push 0 v) = _
    rw [M_push]
  simp only [Tree.run, this, map_nil]

theorem run_rc_nil (t : Tree) (l) : (Tree.op .readChr t).run w (M l []) = t.run w (M (-1 :: l) []) := by
  have : exec w .readChr (M l []) = .ok true [] (M (-1 :: l) []) := by
    show Eff.ok true [] ((M l []).push 0 (-1)) = _
    rw [M_push]
  simp only [Tree.run, this, map_nil]

theorem run_rc_cons (t : Tree) (l c r) :
    (Tree.op .readChr t).run w (M l (c :: r)) = t.run w (M ((c.toNat : Int) :: l) r) := by
  have : exec w .readChr (M l (c :: r)) = .ok true [] (M ((c.toNat : Int) :: l) r) := by
    show Eff.ok true [] ((M l r).push 0 (c.toNat : Int)) = _
    rw [M_push]
  simp only [Tree.run, this, map_nil]

theorem run_pchr (t : Tree) (a l i) :
    (Tree.op .printChr t).run w (M (a :: l) i) = (t.run w (M l i)).map (chr a :: ·) := by
  have : exec w .printChr (M (a :: l) i) = .ok true [chr a] (M l i) := by
    show Eff.ok true [chr a] ((M (a :: l) i).set 0 l) = _
    rw [M_set]
  simp only [Tree.run, this]; rfl

/-! ## 상수를 만드는 방법을 추상화한 공통 부분 -/

/-- `push v t` 는 맨 위에 v 를 얹고 t 를 계속한다 (상태 조건 P 아래에서). -/
structure ConstMaker (w : Int → Int) (P : List Int → List Char → Prop) where
  put : Int → Tree → Tree
  ok : ∀ v t l i, -1500 ≤ v → v ≤ 1500 → P l i → (put v t).run w (M l i) = t.run w (M (v :: l) i)
  simple : ∀ v t, t.Simple → (put v t).Simple

variable {P : List Int → List Char → Prop}

/-- 맨 위의 수가 v 이면 `kf` (그 수를 남긴 채), 아니면 `kn`. -/
def test (C : ConstMaker w P) (v : Int) (kf kn : Tree) : Tree :=
  .op .dup (C.put v (.op .sub (.br kn kf)))

theorem test_ok (hw : Mid w) (C : ConstMaker w P) (hP : ∀ a l i, P (a :: l) i) {v u : Int} (h1 : -1500 ≤ v) (h2 : v ≤ 1500)
    (kf kn : Tree) (l i) (hr : -2000 ≤ u - v) (hr2 : u - v ≤ 2000) :
    (test C v kf kn).run w (M (u :: l) i) = if u = v then kf.run w (M (u :: l) i) else kn.run w (M (u :: l) i) := by
  unfold test
  rw [run_dup, C.ok _ _ _ _ h1 h2 (hP _ _ _), run_sub, run_br, hw _ hr hr2]
  by_cases h : u = v
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- 후보 목록에서 맨 위의 수를 찾는다. -/
def search (C : ConstMaker w P) : List Int → (Int → Tree) → Tree
  | [], _ => .halt
  | v :: vs, k => test C v (k v) (search C vs k)

theorem search_ok (hw : Mid w) (C : ConstMaker w P) (hP : ∀ a l i, P (a :: l) i) {vs : List Int}
    (hv : ∀ v ∈ vs, -1000 ≤ v ∧ v ≤ 1000) {k : Int → Tree} {u l i} (hu : u ∈ vs) :
    (search C vs k).run w (M (u :: l) i) = (k u).run w (M (u :: l) i) := by
  have hur := hv u hu
  induction vs with
  | nil => cases hu
  | cons v vs ih =>
    have hvr := hv v List.mem_cons_self
    simp only [search]
    rw [test_ok hw C hP (by omega) (by omega) _ _ _ _ (by omega) (by omega)]
    by_cases h : u = v
    · rw [if_pos h, h]
    · rw [if_neg h]
      exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ((List.mem_cons.1 hu).resolve_left h)

/-- 맨 위의 수를 버린다. -/
def drop1 (t : Tree) : Tree := .br t t
theorem drop1_simple {t : Tree} (h : t.Simple) : (drop1 t).Simple := ⟨h, h⟩
theorem drop1_ok (t : Tree) (a l i) : (drop1 t).run w (M (a :: l) i) = t.run w (M l i) := by
  unfold drop1; rw [run_br]; split <;> rfl

/-- 문자열을 출력한다. -/
def printL (C : ConstMaker w P) : List Char → Tree → Tree
  | [], t => t
  | c :: cs, t => C.put (c.toNat : Int) (.op .printChr (printL C cs t))

theorem chr_toNat (c : Char) : chr (c.toNat : Int) = c := by
  unfold chr
  have h : ((c.toNat : Int)).toNat = c.toNat := by omega
  rw [h]
  have hv : c.toNat.isValidChar := c.valid
  rw [if_pos ⟨by omega, hv⟩]
  exact Char.ofNat_toNat c

theorem printL_ok (C : ConstMaker w P) {l i} (hP : P l i) : ∀ (cs : List Char) (t : Tree) out, (∀ c ∈ cs, c.toNat ≤ 1500) →
    t.run w (M l i) = some out → (printL C cs t).run w (M l i) = some (cs ++ out) := by
  intro cs
  induction cs with
  | nil => intro t out _ h; exact h
  | cons c cs ih =>
    intro t out hc h
    have hc0 := hc c List.mem_cons_self
    simp only [printL]
    rw [C.ok _ _ _ _ (by omega) (by omega) hP, run_pchr, ih t out (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h, chr_toNat]
    rfl

theorem search_simple (C : ConstMaker w P) {k : Int → Tree} (hk : ∀ v, (k v).Simple) : ∀ vs, (search C vs k).Simple := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨by decide, C.simple _ _ ⟨by decide, ih, hk v⟩⟩

theorem printL_simple (C : ConstMaker w P) {t : Tree} (ht : t.Simple) : ∀ cs, (printL C cs t).Simple := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact C.simple _ _ ⟨by decide, ih⟩

/-! ## 출력 문자는 모두 작다 -/

theorem digit_small (k : Nat) : (digit k).toNat ≤ 57 := by
  unfold digit; split <;> decide

theorem showNatAux_small : ∀ f n, ∀ c ∈ showNatAux f n, c.toNat ≤ 57 := by
  intro f
  induction f with
  | zero => intro n c hc; simp only [showNatAux, List.mem_singleton] at hc; subst hc; exact digit_small _
  | succ f ih =>
    intro n c hc
    unfold showNatAux at hc
    split at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact digit_small _
    · rcases List.mem_append.1 hc with h | h
      · exact ih _ c h
      · simp only [List.mem_singleton] at h; subst h; exact digit_small _

theorem showInt_small (v : Int) : ∀ c ∈ showInt v, c.toNat ≤ 57 := by
  intro c hc
  cases v with
  | ofNat n => exact showNatAux_small _ _ c hc
  | negSucc n =>
    rcases List.mem_cons.1 hc with h | h
    · subst h; decide
    · exact showNatAux_small _ _ c h

theorem text_small (ys : List Int) : ∀ c ∈ text ys, c.toNat ≤ 57 := by
  intro c hc
  unfold text at hc
  obtain ⟨y, _, h⟩ := List.mem_flatMap.1 hc
  rcases List.mem_append.1 h with h | h
  · exact showInt_small _ c h
  · simp only [List.mem_singleton] at h; subst h; decide

/-- a, a+1, …, a+n-1 -/
def upto (a : Int) : Nat → List Int
  | 0 => []
  | n+1 => a :: upto (a+1) n

theorem mem_upto {x : Int} : ∀ {n a}, x ∈ upto a n ↔ a ≤ x ∧ x < a + n := by
  intro n
  induction n with
  | zero => intro a; simp only [upto, List.not_mem_nil, false_iff]; omega
  | succ n ih => intro a; simp only [upto, List.mem_cons, ih]; omega

/-! ## 7가지: 방 빠 타 자 차 맣 하 -/

def one7 (t : Tree) : Tree := .op .dup (.op .dup (.op .cmp t))
def zero7 (t : Tree) : Tree := one7 (.op .dup (.op .sub t))
def dec7 (t : Tree) : Tree := one7 (.op .sub t)
def inc7 (t : Tree) : Tree := zero7 (dec7 (.op .sub t))

def pos7 : Nat → Tree → Tree | 0, t => zero7 t | n+1, t => pos7 n (inc7 t)
def neg7 : Nat → Tree → Tree | 0, t => zero7 t | n+1, t => neg7 n (dec7 t)

theorem one7_ok (t u l i) : (one7 t).run w (M (u :: l) i) = t.run w (M (1 :: u :: l) i) := by
  unfold one7; rw [run_dup, run_dup, run_cmp, if_pos (Int.le_refl _)]
theorem zero7_ok (hw : Mid w) (t u l i) : (zero7 t).run w (M (u :: l) i) = t.run w (M (0 :: u :: l) i) := by
  unfold zero7; rw [one7_ok, run_dup, run_sub, hw _ (by omega) (by omega), Int.sub_self]
theorem dec7_ok (hw : Mid w) (t u l i) (h1 : -1999 ≤ u) (h2 : u ≤ 2000) :
    (dec7 t).run w (M (u :: l) i) = t.run w (M ((u - 1) :: l) i) := by
  unfold dec7; rw [one7_ok, run_sub, hw _ (by omega) (by omega)]
theorem inc7_ok (hw : Mid w) (t u l i) (h1 : -2000 ≤ u) (h2 : u ≤ 1999) :
    (inc7 t).run w (M (u :: l) i) = t.run w (M ((u + 1) :: l) i) := by
  unfold inc7; rw [zero7_ok hw, dec7_ok hw _ _ _ _ (by omega) (by omega), run_sub, hw _ (by omega) (by omega),
    show u - (0 - 1) = u + 1 from by omega]

theorem pos7_ok (hw : Mid w) : ∀ (n : Nat) (t : Tree) (u l i), n ≤ 1500 →
    (pos7 n t).run w (M (u :: l) i) = t.run w (M ((n : Int) :: u :: l) i) := by
  intro n
  induction n with
  | zero => intro t u l i _; exact zero7_ok hw t u l i
  | succ n ih => intro t u l i h; simp only [pos7]; rw [ih _ _ _ _ (by omega), inc7_ok hw _ _ _ _ (by omega) (by omega)]; rfl

theorem neg7_ok (hw : Mid w) : ∀ (n : Nat) (t : Tree) (u l i), n ≤ 1500 →
    (neg7 n t).run w (M (u :: l) i) = t.run w (M (-(n : Int) :: u :: l) i) := by
  intro n
  induction n with
  | zero => intro t u l i _; exact zero7_ok hw t u l i
  | succ n ih =>
    intro t u l i h; simp only [neg7]; rw [ih _ _ _ _ (by omega), dec7_ok hw _ _ _ _ (by omega) (by omega)]
    have : -(n : Int) - 1 = -((n + 1 : Nat) : Int) := by omega
    rw [this]

def nonempty (l : List Int) (_ : List Char) : Prop := l ≠ []

def C7 (hw : Mid w) : ConstMaker w nonempty where
  put v t := match v with | .ofNat n => pos7 n t | .negSucc n => neg7 (n+1) t
  ok v t l i h1 h2 hP := by
    cases l with
    | nil => exact absurd rfl hP
    | cons u l =>
      cases v with
      | ofNat n => exact pos7_ok hw n t u l i (by have : (Int.ofNat n) = (n : Int) := rfl; omega)
      | negSucc n =>
        have e : (Int.negSucc n) = -((n + 1 : Nat) : Int) := rfl
        show (neg7 (n+1) t).run w _ = _
        rw [neg7_ok hw (n+1) t u l i (by omega), e]
  simple v t ht := by
    have h1 : ∀ s : Tree, s.Simple → (one7 s).Simple := fun s hs => ⟨by decide, by decide, by decide, hs⟩
    have h0 : ∀ s : Tree, s.Simple → (zero7 s).Simple := fun s hs => h1 _ ⟨by decide, by decide, hs⟩
    have hd : ∀ s : Tree, s.Simple → (dec7 s).Simple := fun s hs => h1 _ ⟨by decide, hs⟩
    have hi : ∀ s : Tree, s.Simple → (inc7 s).Simple := fun s hs => h0 _ (hd _ ⟨by decide, hs⟩)
    have hp : ∀ n (s : Tree), s.Simple → (pos7 n s).Simple := by
      intro n; induction n with
      | zero => exact h0
      | succ n ih => intro s hs; exact ih _ (hi _ hs)
    have hn : ∀ n (s : Tree), s.Simple → (neg7 n s).Simple := by
      intro n; induction n with
      | zero => exact h0
      | succ n ih => intro s hs; exact ih _ (hd _ hs)
    cases v with
    | ofNat n => exact hp _ _ ht
    | negSucc n => exact hn _ _ ht

/-- 수 n 개를 `방` 으로 읽으며 하나씩 알아낸다. -/
def readN (C : ConstMaker w P) : Nat → List Int → (List Int → Tree) → Tree
  | 0, acc, k => k acc
  | n+1, acc, k => .op .readNum (search C (upto (-1000) 2001) (fun v => drop1 (readN C n (acc ++ [v]) k)))

theorem readN_ok (hw : Mid w) (C : ConstMaker w nonempty) (k : List Int → Tree) (u : Int) (l : List Int) :
    ∀ (ys acc : List Int), (∀ y ∈ ys, -1000 ≤ y ∧ y ≤ 1000) →
    (readN C ys.length acc k).run w (M (u :: l) (text ys)) = (k (acc ++ ys)).run w (M (u :: l) []) := by
  intro ys
  induction ys with
  | nil => intro acc _; simp only [List.length_nil, readN, List.append_nil]; rfl
  | cons y ys ih =>
    intro acc h
    have hy := h y List.mem_cons_self
    simp only [List.length_cons, readN]
    rw [run_readNum _ _ _ y (text ys) (by rw [text_cons]; exact parseNum_show y _),
      search_ok hw C (fun _ _ _ => by simp [nonempty]) (fun v hv => by have := mem_upto.1 hv; omega)
        (mem_upto.2 (by omega)), drop1_ok, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem readN_simple (C : ConstMaker w P) {k : List Int → Tree} (hk : ∀ l, (k l).Simple) :
    ∀ n acc, (readN C n acc k).Simple := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih =>
    intro acc
    exact ⟨by decide, search_simple C (fun v => drop1_simple (ih _)) _⟩

def tree7 (hw : Mid w) : Tree :=
  .op .readNum (search (C7 hw) (upto 1 1000) (fun N =>
    readN (C7 hw) N.toNat [] (fun xs => printL (C7 hw) (text (sort xs)) ((C7 hw).put 0 .halt))))

theorem tree7_run (hw : Mid w) {xs : List Int} (hv : Valid xs) :
    (tree7 hw).run w (mem0 xs) = some (text (sort xs)) := by
  obtain ⟨h1, h2, h3, _⟩ := hv
  rw [mem0_M]
  unfold tree7
  have hne : ∀ (a : Int) (l : List Int) (i : List Char), nonempty (a :: l) i := fun _ _ _ => by simp [nonempty]
  have hp : parseNum (inputText xs) = some ((xs.length : Int), text xs) := parseNum_show (xs.length : Int) (text xs)
  rw [run_readNum _ _ _ _ _ hp,
    search_ok hw _ hne (fun v hv => by have := mem_upto.1 hv; omega) (mem_upto.2 (by omega))]
  rw [show ((xs.length : Int)).toNat = xs.length from rfl, readN_ok hw _ _ _ _ xs [] h3]
  have h0 : ((C7 hw).put 0 .halt).run w (M ((xs.length : Int) :: []) []) = some [] := by
    rw [(C7 hw).ok _ _ _ _ (by omega) (by omega) (hne _ _ _)]; rfl
  have := printL_ok (C7 hw) (hne _ _ _) (text (sort ([] ++ xs))) _ [] (fun c hc => by have := text_small _ c hc; omega) h0
  rw [this]; simp

theorem tree7_simple (hw : Mid w) : (tree7 hw).Simple :=
  ⟨by decide, search_simple _ (fun _ => readN_simple _ (fun _ => printL_simple _ ((C7 hw).simple 0 .halt trivial) _) _ _) _⟩

end Aheui
