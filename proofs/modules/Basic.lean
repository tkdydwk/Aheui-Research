import Aheui
/-! 공통 보조정리와 "두 실행을 나란히 돌리는" 논법 -/
namespace Aheui

/-- 줄바꿈의 개수 -/
def nl (l : List Char) : Nat := l.count '\n'

theorem nl_nil : nl [] = 0 := rfl
theorem nl_append (a b : List Char) : nl (a ++ b) = nl a + nl b := List.count_append
theorem nl_le (l : List Char) : nl l ≤ l.length := List.count_le_length

theorem digit_ne (k : Nat) : digit k ≠ '\n' := by
  unfold digit; split <;> decide

theorem nl_digit (k : Nat) : nl [digit k] = 0 := by
  have := digit_ne k
  simp [nl, this]

theorem nl_showNatAux (f n : Nat) : nl (showNatAux f n) = 0 := by
  induction f generalizing n with
  | zero => simp only [showNatAux]; exact nl_digit _
  | succ f ih =>
    simp only [showNatAux]; split
    · exact nl_digit _
    · rw [nl_append, ih, nl_digit]

theorem nl_showInt (v : Int) : nl (showInt v) = 0 := by
  cases v with
  | ofNat n => exact nl_showNatAux _ _
  | negSucc n =>
    have h := nl_showNatAux (n+1) (n+1)
    simp only [showInt, showNat, nl, List.count_cons] at *
    simp [h]

/-! ### 코드에 있는 명령만 실행된다 -/

theorem isHangul_of_op {c : Char} (h : opOf c ≠ .nop) : isHangul c = true := by
  by_cases hc : isHangul c = true
  · exact hc
  · exfalso; apply h; unfold opOf; simp [hc]

theorem mem_rows {src : List Char} : ∀ {l c}, l ∈ rows src → c ∈ l → c ∈ src := by
  induction src with
  | nil => intro l c h1 h2; simp [rows] at h1; subst h1; cases h2
  | cons a cs ih =>
    intro l c h1 h2
    unfold rows at h1
    split at h1
    · rcases List.mem_cons.1 h1 with h | h
      · subst h; cases h2
      · exact List.mem_cons_of_mem _ (ih h h2)
    · split at h1
      · simp at h1; subst h1; simp at h2; simp [h2]
      · rename_i l' ls heq
        rcases List.mem_cons.1 h1 with h | h
        · subst h
          rcases List.mem_cons.1 h2 with h | h
          · simp [h]
          · exact List.mem_cons_of_mem _ (ih (by rw [heq]; exact List.mem_cons_self) h)
        · exact List.mem_cons_of_mem _ (ih (by rw [heq]; exact List.mem_cons_of_mem _ h) h2)

theorem fetch_uses (src : List Char) (k : Ctl) :
    fetch (rows src) k = .nop ∨ Uses src (fetch (rows src) k) := by
  unfold fetch cellAt
  cases h : (rows src)[k.r]? with
  | none => left; rfl
  | some l =>
    simp only
    cases h2 : l[k.c]? with
    | none => left; rfl
    | some ch =>
      right
      exact ⟨ch, mem_rows (List.mem_of_getElem? h) (List.mem_of_getElem? h2), rfl⟩

/-- 쓰인 서로 다른 명령의 개수 ≤ 한글 글자 수 -/
theorem count_ops (src : List Char) (L : List Op) (hn : L.Nodup)
    (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) : L.length ≤ hangulCount src := by
  have aux : ∀ (L M : List Op), L.Nodup → (∀ o ∈ L, o ∈ M) → L.length ≤ M.length := by
    intro L
    induction L with
    | nil => intro M _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro M hn hs
      have ha : a ∈ M := hs a List.mem_cons_self
      have hn' := List.nodup_cons.1 hn
      have := ih (M.erase a) hn'.2 (by
        intro o ho
        have hne : o ≠ a := fun e => hn'.1 (e ▸ ho)
        exact (List.mem_erase_of_ne hne).2 (hs o (List.mem_cons_of_mem _ ho)))
      rw [List.length_erase_of_mem ha] at this
      have : 0 < M.length := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega
  have h := aux L ((src.filter isHangul).map opOf) hn (by
    intro o ho
    obtain ⟨h1, c, hc, he⟩ := hu o ho
    exact List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, isHangul_of_op (he ▸ h1)⟩, he⟩)
  simpa [hangulCount] using h

/-! ### 한 실행의 불변식: 줄바꿈이 출력되지 않는 경우 -/

/-- 모든 저장값이 P 를 만족하고 남은 입력이 J 에 있다. -/
structure Inv (P : Int → Prop) (J : List Char → Prop) (m : Mem) : Prop where
  sto : ∀ i, ∀ v ∈ m.sto i, P v
  last : P m.last
  inp : J m.inp

theorem mem_ins {i : Nat} {v x : Int} {l : List Int} (h : x ∈ ins i v l) : x = v ∨ x ∈ l := by
  unfold ins at h; split at h
  · rcases List.mem_append.1 h with h | h
    · exact Or.inr h
    · left; simpa using h
  · exact List.mem_cons.1 h

theorem Inv.set {P J m} (h : Inv P J m) (i : Nat) (l : List Int) (hl : ∀ v ∈ l, P v) :
    Inv P J (m.set i l) := by
  refine ⟨?_, h.last, h.inp⟩
  intro j v hv
  simp only [Mem.set] at hv
  split at hv
  · exact hl v hv
  · exact h.sto j v hv

theorem Inv.push {P J m} (h : Inv P J m) (i : Nat) (v : Int) (hv : P v) :
    Inv P J (m.push i v) := by
  have h1 := h.set i (ins i v (m.sto i)) (by
    intro x hx
    rcases mem_ins hx with e | e
    · exact e ▸ hv
    · exact h.sto i x e)
  refine ⟨h1.sto, ?_, h.inp⟩
  simp only [Mem.push]; split
  · exact hv
  · exact h.last

def binFun (w : Int → Int) : Op → Option (Int → Int → Option Int)
  | .add => some fun b a => some (w (b + a))
  | .mul => some fun b a => some (w (b * a))
  | .sub => some fun b a => some (w (b - a))
  | .div => some fun b a => if a = 0 then none else some (w (b.fdiv a))
  | .mod => some fun b a => if a = 0 then none else some (w (b.fmod a))
  | .cmp => some fun b a => some (if a ≤ b then 1 else 0)
  | _ => none

theorem exec_bin {w o f} (h : binFun w o = some f) (m : Mem) : exec w o m = bin f m := by
  cases o <;> simp [binFun] at h <;> subst h <;> rfl

/-- 명령 o 가 불변식을 지키기 위한 조건 -/
structure OK1 (w : Int → Int) (P : Int → Prop) (J : List Char → Prop) (o : Op) : Prop where
  bin : ∀ f, binFun w o = some f → ∀ b a v, P b → P a → f b a = some v → P v
  push : ∀ n, o = .push n → P (n : Int)
  num : o = .readNum → ∀ i v r, J i → parseNum i = some (v, r) → P v ∧ J r
  rch : o = .readChr → P (-1) ∧ ∀ c r, J (c :: r) → P (c.toNat : Int) ∧ J r
  prc : o = .printChr → ∀ v, P v → chr v ≠ '\n'

theorem exec_inv {w P J o m f out m'} (hok : OK1 w P J o) (h : Inv P J m)
    (he : exec w o m = .ok f out m') : nl out = 0 ∧ Inv P J m' := by
  cases hb : binFun w o with
  | some g =>
    rw [exec_bin hb] at he
    unfold bin at he
    split at he
    · rename_i a b l hl
      split at he
      · cases he
      · rename_i v hv
        cases he
        refine ⟨rfl, h.set _ _ ?_⟩
        have hm := h.sto m.sel; rw [hl] at hm
        intro x hx
        rcases mem_ins hx with e | e
        · subst e; exact hok.bin g hb b a _ (hm b (by simp)) (hm a (by simp)) hv
        · exact hm x (by simp [e])
    · cases he; exact ⟨rfl, h⟩
  | none =>
    cases o <;> simp [binFun] at hb <;> simp only [exec] at he
    case nop => cases he; exact ⟨rfl, h⟩
    case halt => cases he
    case br =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        exact ⟨rfl, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
    case pop =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        exact ⟨rfl, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
    case printNum =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        exact ⟨nl_showInt _, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
    case printChr =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        refine ⟨?_, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
        have := hok.prc rfl a (h.sto m.sel a (by rw [hl]; exact List.mem_cons_self))
        simp [nl, this]
    case push n => cases he; exact ⟨rfl, h.push _ _ (hok.push n rfl)⟩
    case readNum =>
      split at he
      · cases he
      · rename_i v r hp
        cases he
        have ⟨h1, h2⟩ := hok.num rfl _ _ _ h.inp hp
        exact ⟨rfl, Inv.push (m := { m with inp := r }) ⟨h.sto, h.last, h2⟩ _ _ h1⟩
    case readChr =>
      have ⟨h1, h2⟩ := hok.rch rfl
      split at he <;> cases he
      · exact ⟨rfl, h.push _ _ h1⟩
      · rename_i c r hi
        have ⟨h3, h4⟩ := h2 c r (hi ▸ h.inp)
        exact ⟨rfl, Inv.push (m := { m with inp := r }) ⟨h.sto, h.last, h4⟩ _ _ h3⟩
    case dup =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        have hm := h.sto m.sel; rw [hl] at hm
        refine ⟨rfl, h.set _ _ fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with e | e
        · subst e; split
          · exact h.last
          · exact hm a (by simp)
        · exact hm x e
    case swap =>
      split at he <;> cases he
      · rename_i a b l hl
        have hm := h.sto m.sel; rw [hl] at hm
        refine ⟨rfl, h.set _ _ fun x hx => hm x ?_⟩
        simp at hx ⊢; rcases hx with e | e | e <;> simp [e]
      · exact ⟨rfl, h⟩
    case sel i => cases he; exact ⟨rfl, h.sto, h.last, h.inp⟩
    case mov i =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        have hm := h.sto m.sel; rw [hl] at hm
        exact ⟨rfl, (h.set _ _ fun x hx => hm x (List.mem_cons_of_mem _ hx)).push _ _ (hm a (by simp))⟩

theorem eval_inv {w g P J} (hok : ∀ k, OK1 w P J (fetch g k)) :
    ∀ n k m out, Inv P J m → eval w g n k m = some out → nl out = 0 := by
  intro n
  induction n with
  | zero => intro k m out _ h; simp [eval] at h
  | succ n ih =>
    intro k m out hi h
    simp only [eval] at h
    split at h
    · cases h; rfl
    · cases h
    · rename_i f o m' he
      have ⟨h1, h2⟩ := exec_inv (hok k) hi he
      cases h3 : eval w g n (next g k f) m' with
      | none => rw [h3] at h; cases h
      | some o' =>
        rw [h3] at h; cases h
        rw [nl_append, h1, ih _ _ _ h2 h3]

/-! ### 두 실행의 보조 맞추기 -/

inductive All2 (V : Int → Int → Prop) : List Int → List Int → Prop
  | nil : All2 V [] []
  | cons {a b l l'} : V a b → All2 V l l' → All2 V (a :: l) (b :: l')

theorem All2.snoc {V a b} (h : V a b) : ∀ {l l'}, All2 V l l' → All2 V (l ++ [a]) (l' ++ [b])
  | _, _, .nil => .cons h .nil
  | _, _, .cons h1 h2 => .cons h1 (h2.snoc h)

theorem All2.ins {V a b l l'} (i : Nat) (h : V a b) (hl : All2 V l l') :
    All2 V (Aheui.ins i a l) (Aheui.ins i b l') := by
  unfold Aheui.ins; split
  · exact hl.snoc h
  · exact .cons h hl

structure Pair (V : Int → Int → Prop) (J : List Char → List Char → Prop) (m m' : Mem) : Prop where
  sel : m.sel = m'.sel
  sto : ∀ i, All2 V (m.sto i) (m'.sto i)
  last : V m.last m'.last
  inp : J m.inp m'.inp

theorem Pair.set {V J m m'} (h : Pair V J m m') (i : Nat) {l l'} (hl : All2 V l l') :
    Pair V J (m.set i l) (m'.set i l') := by
  refine ⟨h.sel, ?_, h.last, h.inp⟩
  intro j; simp only [Mem.set]; split
  · exact hl
  · exact h.sto j

theorem Pair.push {V J m m'} (h : Pair V J m m') (i : Nat) {v v'} (hv : V v v') :
    Pair V J (m.push i v) (m'.push i v') := by
  have h1 := h.set i ((h.sto i).ins i hv)
  refine ⟨h1.sel, h1.sto, ?_, h.inp⟩
  simp only [Mem.push]; split
  · exact hv
  · exact h.last

/-- 두 실행의 한 걸음이 어울린다: 같은 갈래로 가고, 둘째의 줄바꿈 수 ≤ 첫째의 출력 길이 -/
def Compat (R : Mem → Mem → Prop) : Eff → Eff → Prop
  | .stuck, _ => True
  | _, .stuck => True
  | .halt, .halt => True
  | .ok f o m, .ok f' o' m' => f = f' ∧ nl o' ≤ o.length ∧ R m m'
  | _, _ => False

structure OK2 (w : Int → Int) (V : Int → Int → Prop) (J : List Char → List Char → Prop) (o : Op) : Prop where
  bin : ∀ f, binFun w o = some f → ∀ b a b' a' v v', V b b' → V a a' →
    f b a = some v → f b' a' = some v' → V v v'
  br : o = .br → ∀ a a', V a a' → (a = 0 ↔ a' = 0)
  push : ∀ n, o = .push n → V (n : Int) (n : Int)
  num : o = .readNum → ∀ i i' v v' r r', J i i' → parseNum i = some (v, r) →
    parseNum i' = some (v', r') → V v v' ∧ J r r'
  rch : o = .readChr → V (-1) (-1) ∧
    (∀ c r, J (c :: r) [] → V (c.toNat : Int) (-1) ∧ J r []) ∧
    (∀ c r, J [] (c :: r) → V (-1) (c.toNat : Int) ∧ J [] r) ∧
    (∀ c r c' r', J (c :: r) (c' :: r') → V (c.toNat : Int) (c'.toNat : Int) ∧ J r r')

theorem exec_pair {w V J o m m'} (hok : OK2 w V J o) (h : Pair V J m m') :
    Compat (Pair V J) (exec w o m) (exec w o m') := by
  have hs := h.sto m.sel
  cases hb : binFun w o with
  | some g =>
    rw [exec_bin hb, exec_bin hb]
    unfold bin
    rw [← h.sel]
    generalize he1 : m.sto m.sel = L at hs
    generalize he2 : m'.sto m.sel = L' at hs
    cases hs with
    | nil => exact ⟨rfl, Nat.zero_le _, h⟩
    | @cons a a' _ _ h1 t1 =>
      cases t1 with
      | nil => exact ⟨rfl, Nat.zero_le _, h⟩
      | @cons b b' l l' h2 t2 =>
        simp only
        cases e1 : g b a with
        | none => cases g b' a' <;> trivial
        | some v =>
          cases e2 : g b' a' with
          | none => trivial
          | some v' =>
            exact ⟨rfl, Nat.zero_le _, h.set _ (t2.ins _ (hok.bin g hb _ _ _ _ _ _ h2 h1 e1 e2))⟩
  | none =>
    cases o <;> simp [binFun] at hb <;> simp only [exec]
    case nop => exact ⟨rfl, Nat.zero_le _, h⟩
    case halt => trivial
    case push n => rw [← h.sel]; exact ⟨rfl, Nat.zero_le _, h.push _ (hok.push n rfl)⟩
    case sel i => exact ⟨rfl, Nat.zero_le _, rfl, h.sto, h.last, h.inp⟩
    case readNum =>
      cases e1 : parseNum m.inp with
      | none => trivial
      | some p =>
        cases e2 : parseNum m'.inp with
        | none => trivial
        | some p' =>
          obtain ⟨v, r⟩ := p; obtain ⟨v', r'⟩ := p'
          have ⟨h1, h2⟩ := hok.num rfl _ _ _ _ _ _ h.inp e1 e2
          simp only [← h.sel]
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := {m with inp := r}) (m' := ⟨m.sel, m'.sto, m'.last, r'⟩)
            ⟨rfl, h.sto, h.last, h2⟩ _ h1⟩
    case readChr =>
      have ⟨h1, h2, h3, h4⟩ := hok.rch rfl
      have hi := h.inp
      rw [← h.sel]
      cases e1 : m.inp with
      | nil =>
        cases e2 : m'.inp with
        | nil => exact ⟨rfl, Nat.zero_le _, h.push _ h1⟩
        | cons c' r' =>
          rw [e1, e2] at hi
          have ⟨a, b⟩ := h3 _ _ hi
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := m) (m' := ⟨m.sel, m'.sto, m'.last, r'⟩)
            ⟨rfl, h.sto, h.last, by rw [e1]; exact b⟩ _ a⟩
      | cons c r =>
        cases e2 : m'.inp with
        | nil =>
          rw [e1, e2] at hi
          have ⟨a, b⟩ := h2 _ _ hi
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := {m with inp := r}) (m' := m')
            ⟨h.sel, h.sto, h.last, by rw [e2]; exact b⟩ _ a⟩
        | cons c' r' =>
          rw [e1, e2] at hi
          have ⟨a, b⟩ := h4 _ _ _ _ hi
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := {m with inp := r}) (m' := ⟨m.sel, m'.sto, m'.last, r'⟩)
            ⟨rfl, h.sto, h.last, b⟩ _ a⟩
    all_goals
      rw [← h.sel]
      generalize he1 : m.sto m.sel = L at hs
      generalize he2 : m'.sto m.sel = L' at hs
      cases hs with
      | nil => exact ⟨rfl, Nat.zero_le _, h⟩
      | cons h1 t1 => ?_
    case br.cons =>
      refine ⟨?_, Nat.zero_le _, h.set _ t1⟩
      have := hok.br rfl _ _ h1
      simp [this]
    case pop.cons => exact ⟨rfl, Nat.zero_le _, h.set _ t1⟩
    case printNum.cons => exact ⟨rfl, by rw [nl_showInt]; exact Nat.zero_le _, h.set _ t1⟩
    case printChr.cons => exact ⟨rfl, nl_le _, h.set _ t1⟩
    case dup.cons =>
      refine ⟨rfl, Nat.zero_le _, h.set _ (.cons ?_ (.cons h1 t1))⟩
      split
      · exact h.last
      · exact h1
    case swap.cons =>
      cases t1 with
      | nil => exact ⟨rfl, Nat.zero_le _, h⟩
      | cons h2 t2 => exact ⟨rfl, Nat.zero_le _, h.set _ (.cons h2 (.cons h1 t2))⟩
    case mov.cons i _ _ _ _ => exact ⟨rfl, Nat.zero_le _, (h.set _ t1).push _ h1⟩

theorem eval_pair {w g V J} (hok : ∀ k, OK2 w V J (fetch g k)) :
    ∀ n n' k m m' out out', Pair V J m m' → eval w g n k m = some out →
      eval w g n' k m' = some out' → nl out' ≤ out.length := by
  intro n
  induction n with
  | zero => intro n' k m m' out out' _ h; simp [eval] at h
  | succ n ih =>
    intro n' k m m' out out' hp h h'
    cases n' with
    | zero => simp [eval] at h'
    | succ n' =>
      have hc := exec_pair (hok k) hp
      simp only [eval] at h h'
      cases e1 : exec w (fetch g k) m with
      | halt =>
        cases e2 : exec w (fetch g k) m' with
        | halt => rw [e1] at h; rw [e2] at h'; cases h; cases h'; exact Nat.zero_le _
        | stuck => rw [e2] at h'; cases h'
        | ok => rw [e1, e2] at hc; exact hc.elim
      | stuck => rw [e1] at h; cases h
      | ok f o m1 =>
        cases e2 : exec w (fetch g k) m' with
        | halt => rw [e1, e2] at hc; exact hc.elim
        | stuck => rw [e2] at h'; cases h'
        | ok f' o' m1' =>
          rw [e1, e2] at hc
          obtain ⟨hf, ho, hr⟩ := hc
          subst hf
          rw [e1] at h; rw [e2] at h'
          simp only at h h'
          cases h3 : eval w g n (next g k f) m1 with
          | none => rw [h3] at h; cases h
          | some x =>
            cases h4 : eval w g n' (next g k f) m1' with
            | none => rw [h4] at h'; cases h'
            | some x' =>
              rw [h3] at h; rw [h4] at h'; cases h; cases h'
              have := ih _ _ _ _ _ _ hr h3 h4
              rw [nl_append, List.length_append]; omega

end Aheui
