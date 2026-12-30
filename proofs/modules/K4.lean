import K3
namespace Aheui
variable {w : Int → Int}

/-! ## 6가지: 밯 빠 타 차 맣 하
  입력을 끝까지(6100번) 읽어 쌓은 뒤, 끝에서 나오는 -1 로 상수를 만들며 하나씩 알아낸다. -/

def atEof (_ : List Int) (i : List Char) : Prop := i = []

def zero6 (t : Tree) : Tree := .op .readChr (.op .readChr (.op .sub t))
def inc6 (t : Tree) : Tree := .op .readChr (.op .sub t)
def pos6 : Nat → Tree → Tree | 0, t => zero6 t | n+1, t => pos6 n (inc6 t)

theorem zero6_ok (hw : Mid w) (t l) : (zero6 t).run w (M l []) = t.run w (M (0 :: l) []) := by
  unfold zero6; rw [run_rc_nil, run_rc_nil, run_sub, hw _ (by omega) (by omega), Int.sub_self]
theorem inc6_ok (hw : Mid w) (t u l) (h1 : -2000 ≤ u) (h2 : u ≤ 1999) :
    (inc6 t).run w (M (u :: l) []) = t.run w (M ((u + 1) :: l) []) := by
  unfold inc6; rw [run_rc_nil, run_sub, hw _ (by omega) (by omega)]
  rw [show u - -1 = u + 1 from by omega]

theorem pos6_ok (hw : Mid w) : ∀ (n : Nat) (t : Tree) (l), n ≤ 1500 →
    (pos6 n t).run w (M l []) = t.run w (M ((n : Int) :: l) []) := by
  intro n
  induction n with
  | zero => intro t l _; exact zero6_ok hw t l
  | succ n ih => intro t l h; simp only [pos6]; rw [ih _ _ (by omega), inc6_ok hw _ _ _ (by omega) (by omega)]; rfl

/-- 음수는 -1 만 필요하다. -/
def put6 (v : Int) (t : Tree) : Tree :=
  match v with | .ofNat n => pos6 n t | .negSucc _ => .op .readChr t

theorem put6_ok (hw : Mid w) {v : Int} (h1 : -1 ≤ v) (h2 : v ≤ 1500) (t : Tree) (l) :
    (put6 v t).run w (M l []) = t.run w (M (v :: l) []) := by
  cases v with
  | ofNat n => exact pos6_ok hw n t l (by have : (Int.ofNat n) = (n : Int) := rfl; omega)
  | negSucc n =>
    have : n = 0 := by have : (Int.negSucc n) = -((n + 1 : Nat) : Int) := rfl; omega
    subst this; exact run_rc_nil t l

theorem put6_simple (v : Int) {t : Tree} (ht : t.Simple) : (put6 v t).Simple := by
  have hz : ∀ s : Tree, s.Simple → (zero6 s).Simple := fun s hs => ⟨by decide, by decide, by decide, hs⟩
  have hi : ∀ s : Tree, s.Simple → (inc6 s).Simple := fun s hs => ⟨by decide, by decide, hs⟩
  cases v with
  | ofNat n =>
    show (pos6 n t).Simple
    revert t
    induction n with
    | zero => intro t ht; exact hz _ ht
    | succ n ih => intro t ht; exact ih (hi _ ht)
  | negSucc n => exact ⟨by decide, ht⟩

def test6 (v : Int) (kf kn : Tree) : Tree := .op .dup (put6 v (.op .sub (.br kn kf)))
def search6 : List Int → (Int → Tree) → Tree
  | [], _ => .halt
  | v :: vs, k => test6 v (k v) (search6 vs k)

/-- 스택에 들어올 수 있는 값: 입력 문자의 번호와 -1 -/
def InC (v : Int) : Prop := -1 ≤ v ∧ v ≤ 57

theorem test6_ok (hw : Mid w) {v u : Int} (hv : InC v) (hu : InC u) (kf kn : Tree) (l) :
    (test6 v kf kn).run w (M (u :: l) []) = if u = v then kf.run w (M (u :: l) []) else kn.run w (M (u :: l) []) := by
  unfold InC at hv hu
  unfold test6
  rw [run_dup, put6_ok hw hv.1 (by omega), run_sub, run_br, hw _ (by omega) (by omega)]
  by_cases h : u = v
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem search6_ok (hw : Mid w) {vs : List Int} (hv : ∀ v ∈ vs, InC v) {k : Int → Tree} {u l} (hu : u ∈ vs) :
    (search6 vs k).run w (M (u :: l) []) = (k u).run w (M (u :: l) []) := by
  have hur := hv u hu
  induction vs with
  | nil => cases hu
  | cons v vs ih =>
    simp only [search6]
    rw [test6_ok hw (hv v List.mem_cons_self) hur]
    by_cases h : u = v
    · rw [if_pos h, h]
    · rw [if_neg h]
      exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ((List.mem_cons.1 hu).resolve_left h)

theorem search6_simple {k : Int → Tree} (hk : ∀ v, (k v).Simple) : ∀ vs, (search6 vs k).Simple := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨by decide, put6_simple _ ⟨by decide, ih, hk v⟩⟩

def print6 : List Char → Tree → Tree
  | [], t => t
  | c :: cs, t => put6 (c.toNat : Int) (.op .printChr (print6 cs t))

theorem print6_ok (hw : Mid w) {l} : ∀ (cs : List Char) (t : Tree) out, (∀ c ∈ cs, c.toNat ≤ 57) →
    t.run w (M l []) = some out → (print6 cs t).run w (M l []) = some (cs ++ out) := by
  intro cs
  induction cs with
  | nil => intro t out _ h; exact h
  | cons c cs ih =>
    intro t out hc h
    have hc0 := hc c List.mem_cons_self
    simp only [print6]
    rw [put6_ok hw (by omega) (by omega), run_pchr, ih t out (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h, chr_toNat]
    rfl

theorem print6_simple {t : Tree} (ht : t.Simple) : ∀ cs, (print6 cs t).Simple := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact put6_simple _ ⟨by decide, ih⟩

/-! ### 입력을 통째로 읽기 -/

def readK : Nat → Tree → Tree | 0, t => t | n+1, t => .op .readChr (readK n t)

/-- n 번 읽었을 때 읽힌 값들 (먼저 읽은 것이 앞) -/
def codes : Nat → List Char → List Int
  | 0, _ => []
  | n+1, [] => -1 :: codes n []
  | n+1, c :: r => (c.toNat : Int) :: codes n r

theorem codes_length : ∀ n i, (codes n i).length = n := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; cases i <;> simp [codes, ih]

theorem readK_ok (t : Tree) : ∀ n l i, i.length ≤ n →
    (readK n t).run w (M l i) = t.run w (M ((codes n i).reverse ++ l) []) := by
  intro n
  induction n with
  | zero => intro l i h; cases i with
    | nil => rfl
    | cons c r => exact absurd h (by simp)
  | succ n ih =>
    intro l i h
    cases i with
    | nil => simp only [readK]; rw [run_rc_nil, ih _ _ (by simp)]; simp [codes]
    | cons c r => simp only [readK]; rw [run_rc_cons, ih _ _ (by simpa using h)]; simp [codes]

theorem codes_in : ∀ n i, (∀ c ∈ i, c.toNat ≤ 57) → ∀ v ∈ codes n i, InC v := by
  intro n
  induction n with
  | zero => intro i _ v hv; cases hv
  | succ n ih =>
    intro i h v hv
    cases i with
    | nil =>
      rcases List.mem_cons.1 hv with e | e
      · subst e; exact ⟨by omega, by omega⟩
      · exact ih [] (fun c hc => by cases hc) v e
    | cons c r =>
      rcases List.mem_cons.1 hv with e | e
      · subst e; have := h c List.mem_cons_self; exact ⟨by omega, by omega⟩
      · exact ih r (fun x hx => h x (List.mem_cons_of_mem _ hx)) v e

/-- 읽힌 값들에서 입력을 되살린다. -/
def uncode : List Int → List Char
  | [] => []
  | v :: vs => if v = -1 then [] else Char.ofNat v.toNat :: uncode vs

theorem uncode_codes : ∀ n i, i.length < n → uncode (codes n i) = i := by
  intro n
  induction n with
  | zero => intro i h; exact absurd h (by omega)
  | succ n ih =>
    intro i h
    cases i with
    | nil => simp [codes, uncode]
    | cons c r =>
      simp only [codes, uncode]
      rw [if_neg (by omega), ih r (by simpa using h)]
      congr 1
      rw [show ((c.toNat : Int)).toNat = c.toNat from by omega]
      exact Char.ofNat_toNat c

/-- 스택에서 n 개를 하나씩 알아내어 (먼저 읽은 것이 앞이 되도록) 모은다. -/
def popN : Nat → List Int → (List Int → Tree) → Tree
  | 0, acc, k => k acc
  | n+1, acc, k => search6 (upto (-1) 59) (fun v => drop1 (popN n (v :: acc) k))

theorem popN_ok (hw : Mid w) (k : List Int → Tree) : ∀ (L acc : List Int), (∀ v ∈ L, InC v) →
    (popN L.length acc k).run w (M L []) = (k (L.reverse ++ acc)).run w (M [] []) := by
  intro L
  induction L with
  | nil => intro acc _; rfl
  | cons v L ih =>
    intro acc h
    simp only [List.length_cons, popN]
    rw [search6_ok hw (fun x hx => by have := mem_upto.1 hx; unfold InC; omega)
      (mem_upto.2 (by have := h v List.mem_cons_self; unfold InC at this; omega)), drop1_ok,
      ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem popN_simple {k : List Int → Tree} (hk : ∀ l, (k l).Simple) : ∀ n acc, (popN n acc k).Simple := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih => intro acc; exact search6_simple (fun v => drop1_simple (ih _)) _

/-! ### 입력 문자열을 해석해 답을 정한다 -/

def nums : Nat → List Char → List Int
  | 0, _ => []
  | n+1, i => match parseNum i with | some (v, r) => v :: nums n r | none => []

theorem nums_text : ∀ (ys : List Int), nums ys.length (text ys) = ys := by
  intro ys
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.length_cons, nums, text_cons, parseNum_show, ih]

def answer (i : List Char) : List Char :=
  match parseNum i with
  | some (N, r) => text (sort (nums N.toNat r))
  | none => []

theorem answer_ok (xs : List Int) : answer (inputText xs) = text (sort xs) := by
  have hp : parseNum (inputText xs) = some ((xs.length : Int), text xs) := parseNum_show (xs.length : Int) (text xs)
  unfold answer; rw [hp]
  show text (sort (nums ((xs.length : Int)).toNat (text xs))) = _
  rw [show ((xs.length : Int)).toNat = xs.length from rfl, nums_text]

/-! ### 입력의 길이 -/

theorem showNatAux_len : ∀ f n k, n ≤ f → n < 10 ^ (k+1) → (showNatAux f n).length ≤ k + 1 := by
  intro f
  induction f with
  | zero => intro n k _ _; simp [showNatAux]
  | succ f ih =>
    intro n k h1 h2
    unfold showNatAux
    split
    · simp
    · cases k with
      | zero => exact absurd h2 (by omega)
      | succ k =>
        have hp : 10 ^ (k + 1 + 1) = 10 * 10 ^ (k+1) := by rw [Nat.pow_succ]; omega
        have := ih (n / 10) k (by omega) (by rw [hp] at h2; omega)
        simp only [List.length_append, List.length_singleton]; omega

theorem showInt_len {v : Int} (h1 : -1000 ≤ v) (h2 : v ≤ 1000) : (showInt v).length ≤ 5 := by
  cases v with
  | ofNat n =>
    have := showNatAux_len n n 3 (Nat.le_refl _) (by have : (Int.ofNat n) = (n : Int) := rfl; omega)
    exact Nat.le_trans this (by omega)
  | negSucc n =>
    have e : (Int.negSucc n) = -((n + 1 : Nat) : Int) := rfl
    have := showNatAux_len (n+1) (n+1) 3 (Nat.le_refl _) (by omega)
    simp only [showInt, List.length_cons, showNat]; omega

theorem text_len : ∀ (ys : List Int), (∀ y ∈ ys, -1000 ≤ y ∧ y ≤ 1000) → (text ys).length ≤ 6 * ys.length := by
  intro ys
  induction ys with
  | nil => intro _; exact Nat.le_refl _
  | cons y ys ih =>
    intro h
    have h1 := h y List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := showInt_len h1.1 h1.2
    rw [text_cons]; simp only [List.length_append, List.length_cons]; omega

theorem input_len {xs : List Int} (hv : Valid xs) : (inputText xs).length < 6100 := by
  obtain ⟨h1, h2, h3, _⟩ := hv
  have a := text_len xs h3
  have b := showInt_len (v := (xs.length : Int)) (by omega) (by omega)
  have : (inputText xs).length = (showInt (xs.length : Int)).length + ((text xs).length + 1) := by
    show (showNat xs.length ++ '\n' :: text xs).length = _
    simp only [List.length_append, List.length_cons]; rfl
  omega

theorem input_small (xs : List Int) : ∀ c ∈ inputText xs, c.toNat ≤ 57 := by
  intro c hc
  unfold inputText at hc
  rcases List.mem_append.1 hc with h | h
  · exact showInt_small (xs.length : Int) c h
  · rcases List.mem_cons.1 h with h | h
    · subst h; decide
    · exact text_small xs c h

def tree6 : Tree :=
  readK 6100 (popN 6100 [] (fun acc => print6 ((answer (uncode acc)).filter (fun c => decide (c.toNat ≤ 57))) (put6 0 .halt)))

theorem filter_small {cs : List Char} (h : ∀ c ∈ cs, c.toNat ≤ 57) : cs.filter (fun c => decide (c.toNat ≤ 57)) = cs :=
  List.filter_eq_self.2 (fun c hc => by simpa using h c hc)

theorem tree6_run (hw : Mid w) {xs : List Int} (hv : Valid xs) : tree6.run w (mem0 xs) = some (text (sort xs)) := by
  rw [mem0_M]
  unfold tree6
  have hl := input_len hv
  rw [readK_ok _ 6100 _ _ (by omega), List.append_nil]
  have h := popN_ok hw (fun acc => print6 ((answer (uncode acc)).filter (fun c => decide (c.toNat ≤ 57))) (put6 0 .halt))
    (codes 6100 (inputText xs)).reverse []
    (fun v hv => codes_in _ _ (input_small xs) v (List.mem_reverse.1 hv))
  rw [List.length_reverse, codes_length] at h
  rw [h, List.reverse_reverse, List.append_nil]
  show (print6 ((answer (uncode (codes 6100 (inputText xs)))).filter (fun c => decide (c.toNat ≤ 57))) (put6 0 .halt)).run w _ = _
  rw [uncode_codes _ _ hl, answer_ok, filter_small (text_small _)]
  have h0 : (put6 0 .halt).run w (M [] []) = some [] := by rw [put6_ok hw (by omega) (by omega)]; rfl
  rw [print6_ok hw _ _ [] (text_small _) h0, List.append_nil]

theorem tree6_simple : tree6.Simple := by
  have : ∀ n (t : Tree), t.Simple → (readK n t).Simple := by
    intro n; induction n with
    | zero => intro t h; exact h
    | succ n ih => intro t h; exact ⟨by decide, ih t h⟩
  exact this _ _ (popN_simple (fun _ => print6_simple (put6_simple 0 (t := .halt) trivial) _) _ _)

/-! ## 나무가 쓰는 명령 -/

theorem uses_put7 (hw : Mid w) {L : List Op} (h1 : .dup ∈ L) (h2 : .cmp ∈ L) (h3 : .sub ∈ L) (v : Int) {t : Tree} (ht : t.Uses L) :
    ((C7 hw).put v t).Uses L := by
  have ho : ∀ s : Tree, s.Uses L → (one7 s).Uses L := fun s hs => ⟨h1, h1, h2, hs⟩
  have hz : ∀ s : Tree, s.Uses L → (zero7 s).Uses L := fun s hs => ho _ ⟨h1, h3, hs⟩
  have hd : ∀ s : Tree, s.Uses L → (dec7 s).Uses L := fun s hs => ho _ ⟨h3, hs⟩
  have hi : ∀ s : Tree, s.Uses L → (inc7 s).Uses L := fun s hs => hz _ (hd _ ⟨h3, hs⟩)
  have hp : ∀ n (s : Tree), s.Uses L → (pos7 n s).Uses L := by
    intro n; induction n with
    | zero => exact hz
    | succ n ih => intro s hs; exact ih _ (hi _ hs)
  have hn : ∀ n (s : Tree), s.Uses L → (neg7 n s).Uses L := by
    intro n; induction n with
    | zero => exact hz
    | succ n ih => intro s hs; exact ih _ (hd _ hs)
  cases v with
  | ofNat n => exact hp _ _ ht
  | negSucc n => exact hn _ _ ht

def L7 : List Op := [.readNum, .dup, .cmp, .sub, .br, .printChr, .halt]
def L6 : List Op := [.readChr, .dup, .sub, .br, .printChr, .halt]

theorem drop1_uses {L : List Op} {t : Tree} (h : t.Uses L) : (drop1 t).Uses L := ⟨h, h⟩

theorem uses_search7 (hw : Mid w) {k : Int → Tree} (hk : ∀ v, (k v).Uses L7) : ∀ vs, (search (C7 hw) vs k).Uses L7 := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨by decide, uses_put7 hw (by decide) (by decide) (by decide) _ ⟨by decide, ih, hk v⟩⟩

theorem uses_readN7 (hw : Mid w) {k : List Int → Tree} (hk : ∀ l, (k l).Uses L7) : ∀ n acc, (readN (C7 hw) n acc k).Uses L7 := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih =>
    intro acc
    unfold readN
    generalize upto (-1000) 2001 = vs
    have h := uses_search7 hw (k := fun v => drop1 (readN (C7 hw) n (acc ++ [v]) k)) (fun v => drop1_uses (ih _)) vs
    have h1 : Op.readNum ∈ L7 := by decide
    exact And.intro h1 h

theorem uses_print7 (hw : Mid w) {t : Tree} (ht : t.Uses L7) : ∀ cs, (printL (C7 hw) cs t).Uses L7 := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact uses_put7 hw (by decide) (by decide) (by decide) _ ⟨by decide, ih⟩

theorem tree7_uses (hw : Mid w) : (tree7 hw).Uses L7 :=
  ⟨by decide, uses_search7 hw (fun _ => uses_readN7 hw (fun _ => uses_print7 hw
    (uses_put7 hw (by decide) (by decide) (by decide) 0 (t := .halt) trivial) _) _ _) _⟩

theorem uses_put6 (v : Int) {t : Tree} (ht : t.Uses L6) : (put6 v t).Uses L6 := by
  have hz : ∀ s : Tree, s.Uses L6 → (zero6 s).Uses L6 := fun s hs => ⟨by decide, by decide, by decide, hs⟩
  have hi : ∀ s : Tree, s.Uses L6 → (inc6 s).Uses L6 := fun s hs => ⟨by decide, by decide, hs⟩
  cases v with
  | ofNat n =>
    show (pos6 n t).Uses L6
    revert t
    induction n with
    | zero => intro t ht; exact hz _ ht
    | succ n ih => intro t ht; exact ih (hi _ ht)
  | negSucc n => exact ⟨by decide, ht⟩

theorem uses_search6 {k : Int → Tree} (hk : ∀ v, (k v).Uses L6) : ∀ vs, (search6 vs k).Uses L6 := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨by decide, uses_put6 _ ⟨by decide, ih, hk v⟩⟩

theorem uses_popN {k : List Int → Tree} (hk : ∀ l, (k l).Uses L6) : ∀ n acc, (popN n acc k).Uses L6 := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih => intro acc; exact uses_search6 (fun v => drop1_uses (ih _)) _

theorem uses_print6 {t : Tree} (ht : t.Uses L6) : ∀ cs, (print6 cs t).Uses L6 := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact uses_put6 _ ⟨by decide, ih⟩

theorem tree6_uses : tree6.Uses L6 := by
  have : ∀ n (t : Tree), t.Uses L6 → (readK n t).Uses L6 := by
    intro n; induction n with
    | zero => intro t h; exact h
    | succ n ih => intro t h; exact ⟨by decide, ih t h⟩
  exact this _ _ (uses_popN (fun _ => uses_print6 (uses_put6 0 (t := .halt) trivial) _) _ _)

/-! ## 하한: 명령 종류로 다시 쓰기 -/

theorem nodup_length : ∀ (L K : List Op), L.Nodup → (∀ o ∈ L, o ∈ K) → L.length ≤ K.length := by
  intro L
  induction L with
  | nil => intro K _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro K hn hs
    have ha : a ∈ K := hs a List.mem_cons_self
    have hn' := List.nodup_cons.1 hn
    have := ih (K.erase a) hn'.2 (by
      intro o ho
      have hne : o ≠ a := fun e => hn'.1 (e ▸ ho)
      exact (List.mem_erase_of_ne hne).2 (hs o (List.mem_cons_of_mem _ ho)))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < K.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem only_length {src : List Char} {L K : List Op} (hK : UsesOnly src K) (hn : L.Nodup)
    (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) : L.length ≤ K.length :=
  nodup_length L K hn (fun o ho => (hK o (hu o ho).2).resolve_left (hu o ho).1)

theorem kinds_lower6 {src : List Char} (h : Solves w src) {K : List Op} (hK : UsesOnly src K) : 6 ≤ K.length := by
  obtain ⟨o, ho, hu⟩ := need_arith h
  have n := arith_ne ho
  have mk : ∀ r : Op, (r = .readNum ∨ r = .readChr) → Uses src r → 6 ≤ K.length := by
    intro r hr hru
    refine only_length (L := [r, o, .halt, .printChr, .br, .dup]) hK ?_ ?_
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

theorem kinds_lower7 {src : List Char} (h : Solves id src) (hr : ¬ Uses src .readChr) {K : List Op}
    (hK : UsesOnly src K) : 7 ≤ K.length := by
  obtain ⟨a, b, hab, ha, hb, ua, ub⟩ := need_two_makers nice_id h hr
  have na := maker_ne ha; have nb := maker_ne hb
  have hread : Uses src .readNum := (need_read h).resolve_right hr
  refine only_length (L := [a, b, .readNum, .halt, .printChr, .br, .dup]) hK ?_ ?_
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

theorem tree_solves {T : Tree} (hs : T.Simple) (h : ∀ xs, Valid xs → T.run w (mem0 xs) = some (text (sort xs))) :
    Solves w (prog T ' ') := by
  intro xs hv
  obtain ⟨n, hn⟩ := prog_run hs (x := ' ') (by decide) (h xs hv)
  exact ⟨n, _, hn, .inl rfl⟩

/-- **정리 (명령 종류의 최솟값).** BOJ 2750 을 푸는 데 필요한 서로 다른 명령(ㅇ 제외)은 정확히 6가지다. -/
theorem kinds_exact6 (hw : Mid w) :
    (∃ src, Solves w src ∧ UsesOnly src [.readChr, .dup, .sub, .br, .printChr, .halt]) ∧
    (∀ src K, Solves w src → UsesOnly src K → 6 ≤ K.length) :=
  ⟨⟨prog tree6 ' ', tree_solves tree6_simple (fun _ hv => tree6_run hw hv),
    prog_only (L := L6) (by decide) (by decide) tree6_simple tree6_uses (.inl blank_op)⟩,
   fun _ _ h hK => kinds_lower6 h hK⟩

/-- **정리.** `밯` 을 쓰지 않으면 정확히 7가지다. -/
theorem kinds_exact7 :
    (∃ src, Solves id src ∧ ¬ Uses src .readChr ∧ UsesOnly src [.readNum, .dup, .cmp, .sub, .br, .printChr, .halt]) ∧
    (∀ src K, Solves id src → ¬ Uses src .readChr → UsesOnly src K → 7 ≤ K.length) := by
  have ho : UsesOnly (prog (tree7 mid_id) ' ') L7 :=
    prog_only (L := L7) (by decide) (by decide) (tree7_simple mid_id) (tree7_uses mid_id) (.inl blank_op)
  refine ⟨⟨_, tree_solves (tree7_simple mid_id) (fun _ hv => tree7_run mid_id hv), ?_, ho⟩,
    fun _ _ h hr hK => kinds_lower7 h hr hK⟩
  intro h
  rcases ho _ h with e | e
  · cases e
  · revert e; decide

end Aheui

#print axioms Aheui.kinds_exact6
#print axioms Aheui.kinds_exact7
