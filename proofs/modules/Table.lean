import Flight
/-! # 비행의 표
  탐색은 가능한 비행의 집합을 비트로 들고 다닌다. 표는 비행마다 번호 i 를 주고, 어느 칸에서 어느 쪽으로 떠나면 어디로 가는지를 비트집합으로 적는다.
  여기서는 표가 **빠짐없다**는 말(`Covers`)의 뜻과, 그것을 확인하는 함수 `covers`, 그 함수가 옳다는 정리(`covers_ok`)를 적는다.
  표를 만드는 프로그램은 믿지 않아도 된다. -/
namespace Aheui

/-- 표의 한 줄: 다음 칸 t, 그리로 가는 비행 전체 s, 앞쪽으로 가며 닿는 비행 a, 뒤쪽으로 가며 닿는 비행 b -/
inductive Row where
  | n
  | c (t s a b : Nat) (tl : Row)

/-- 비행 번호의 집합 전체, 줄(칸·방향·명령의 방향마다 하나, 끝의 둘은 정해진 칸을 떠날 때), 칸마다 통과·반사·지남 -/
structure Tab where
  full : Nat
  rows : List Row
  pass : List Nat
  bnc : List Nat
  vis : List Nat

/-- 빈 표 -/
def noTab : Tab := ⟨0, [], [], [], []⟩

def Row.Has (t : Nat) (δ : Bool) (i : Nat) : Row → Prop
  | .n => False
  | .c t' s a b tl => (t' = t ∧ s.testBit i = true ∧ (bif δ then a else b).testBit i = true) ∨ tl.Has t δ i

def Row.pick (t : Nat) (δ : Bool) : Row → Nat
  | .n => 0
  | .c t' s a b tl => bif Nat.beq t' t then s &&& (bif δ then a else b) else tl.pick t δ

theorem pick_has {t δ i} : ∀ {r : Row}, (r.pick t δ).testBit i = true → r.Has t δ i := by
  intro r; induction r with
  | n => intro h; simp [Row.pick] at h
  | c t' s a b tl ih =>
    intro h
    unfold Row.pick at h
    cases e : Nat.beq t' t with
    | true => rw [e, cond_true, Nat.testBit_and, Bool.and_eq_true] at h; exact .inl ⟨Nat.eq_of_beq_eq_true e, h⟩
    | false => rw [e, cond_false] at h; exact .inr (ih h)

/-- 목록의 i 번째 (없으면 d) -/
noncomputable def nth {α : Type} (d : α) (l : List α) : Nat → α :=
  List.rec (fun _ => d) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l

noncomputable def Tab.row (T : Tab) (x : Nat) (δ f : Bool) : Row := nth .n T.rows (Nat.add (Nat.mul 4 x) (Bool.rec (Bool.rec 2 3 f) (Bool.rec 0 1 f) δ))
noncomputable def Tab.row0 (T : Tab) (f : Bool) : Row := nth .n T.rows (Bool.rec 20 21 f)

/-! ### 상 을 건너뛰는 움직임 -/

/-- x 에서 d 쪽으로 떠나 처음 만나는 글자와 그때의 방향. `con` 이면 상(4)은 지나가는 칸일 뿐이고 `w` 이면 방향을 되돌린다. -/
def Shape.hop (S : Shape) (con w : Bool) : Nat → Bool → Nat → Option (Nat × Bool)
  | 0, _, _ => none
  | n+1, d, x => match S.nxt d x with
    | none => none
    | some t => bif con && Nat.beq t 4 then S.hop con w n (d ^^ w) 4 else some (t, d)

/-- 상 을 세 번 넘게 지나면 영원히 상 위에 있다 -/
def Shape.mv (S : Shape) (con w d : Bool) (x : Nat) : Option (Nat × Bool) := S.hop con w 3 d x

theorem hop_free (S : Shape) (w : Bool) : ∀ n d x, S.hop false w n d x = S.hop false false n d x := by
  intro n; cases n with
  | zero => intro _ _; rfl
  | succ n => intro d x; unfold Shape.hop; cases S.nxt d x <;> rfl

/-- 몇 번을 지나든 결국 떠나면 `mv` 가 그 자리를 준다 -/
theorem hop_mv {S : Shape} {con w : Bool} : ∀ {n d x r}, S.hop con w n d x = some r → S.mv con w d x = some r := by
  -- 상 위의 상태는 둘뿐이라 세 걸음이면 되풀이된다
  have key : ∀ n d r, S.hop con w n d 4 = some r → S.hop con w 2 d 4 = some r := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro d r h
      match n, ih, h with
      | 0, _, h => simp [Shape.hop] at h
      | 1, _, h =>
        unfold Shape.hop at h ⊢
        cases e : S.nxt d 4 with
        | none => rw [e] at h; simp at h
        | some t =>
          rw [e] at h
          simp only at h ⊢
          cases g : con && Nat.beq t 4 with
          | true => rw [g] at h; simp [Shape.hop] at h
          | false => rw [g] at h; exact h
      | 2, _, h => exact h
      | n+3, ih, h =>
        have h0 := h
        unfold Shape.hop at h ⊢
        cases e : S.nxt d 4 with
        | none => rw [e] at h; simp at h
        | some t =>
          rw [e] at h
          simp only at h ⊢
          cases g : con && Nat.beq t 4 with
          | false => rw [g] at h; exact h
          | true =>
            rw [g, cond_true] at h
            rw [cond_true]
            unfold Shape.hop at h ⊢
            cases e2 : S.nxt (d ^^ w) 4 with
            | none => rw [e2] at h; simp at h
            | some t2 =>
              rw [e2] at h
              simp only at h ⊢
              cases g2 : con && Nat.beq t2 4 with
              | false => rw [g2] at h; exact h
              | true =>
                rw [g2, cond_true] at h
                have hd : ((d ^^ w) ^^ w) = d := by cases d <;> cases w <;> rfl
                rw [hd] at h
                -- 같은 상태에서 두 걸음 짧게
                have h2 := ih (n+1) (by omega) d r h
                unfold Shape.hop at h2
                rw [e] at h2
                simp only [g, cond_true] at h2
                unfold Shape.hop at h2
                rw [e2] at h2
                simp only [g2, cond_true] at h2
                simp [Shape.hop] at h2
  intro n d x r h
  unfold Shape.mv
  cases n with
  | zero => simp [Shape.hop] at h
  | succ n =>
    unfold Shape.hop at h ⊢
    cases e : S.nxt d x with
    | none => rw [e] at h; simp at h
    | some t =>
      rw [e] at h
      simp only at h ⊢
      cases g : con && Nat.beq t 4 with
      | false => rw [g] at h; exact h
      | true => rw [g, cond_true] at h; rw [cond_true]; exact key n _ _ h

/-! ### 빠짐없다는 말 -/

/-- 비행 i 가 모양 S 와 모음 b (true 면 되돌림) 를 따르는 실제 움직임과 늘 같다. m 은 방향이 정해진 칸의 집합, R 은 지나는 상태. -/
structure Follows (T : Tab) (m c : Nat) (S : Shape) (b : Nat → Bool) (i : Nat) (R : Nat → Bool → Prop) : Prop where
  ge : 64 ≤ i
  full : T.full.testBit i = true
  base : m.testBit c = false → R c true
  init : m.testBit c = true → ∀ f y δ, S.mv (!m.testBit 4) (b 4) f c = some (y, δ) →
    (T.row0 f).Has y (δ || m.testBit y) i ∧ (m.testBit y = false → R y δ)
  step : ∀ x δ, R x δ → ∀ f y ε, S.mv (!m.testBit 4) (b 4) (δ ^^ (b x ^^ !f)) x = some (y, ε) →
    (T.row x δ f).Has y (ε || m.testBit y) i ∧ (m.testBit y = false → R y ε)
  pass : ∀ x < 5, (nth 0 T.pass x).testBit i = true → b x = false
  bnc : ∀ x < 5, (nth 0 T.bnc x).testBit i = true → b x = true
  vis : ∀ x < 5, (nth 0 T.vis x).testBit i = true → x ∈ S.E ++ S.O

/-- **표가 빠짐없다**: 어떤 모양과 모음이든 그대로 따라가는 비행이 표에 있다 -/
def Covers (T : Tab) (m c : Nat) : Prop := ∀ S : Shape, S.Ok → c ∈ S.E → ∀ b : Nat → Bool, ∃ i R, Follows T m c S b i R

/-! ### 확인하는 함수 -/

/-- 자연수를 먼저 계산한 뒤 넘긴다 (커널이 같은 계산을 되풀이하지 않게) -/
def frc {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
theorem frc_eq {α : Type} (n : Nat) (f : Nat → α) : frc n f = f n := by cases n <;> rfl

/-! 커널은 큰 수의 해시를 아래 64비트만으로 만든다. 비트집합은 아래쪽이 거의 0 이라 해시가 겹쳐서 몹시 느려진다.
  그래서 번호를 64 부터 쓰고, 아래 64비트에는 뜻 없는 값을 섞는다. -/

/-- 아래 64비트에 전체의 나머지를 섞는다. 64번부터의 비트는 그대로다. -/
def salt (X : Nat) : Nat := Nat.xor X (Nat.mod X 18446744073709551557)
/-- 64번부터의 비트가 하나도 없다 -/
def emp (X : Nat) : Bool := Nat.ble X 18446744073709551615

theorem salt_bit {X i} (h : 64 ≤ i) : (salt X).testBit i = X.testBit i := by
  have : (X % 18446744073709551557).testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.le_trans (by decide : 18446744073709551557 ≤ 2^64) (Nat.pow_le_pow_right (by decide) h)))
  show (X ^^^ (X % 18446744073709551557)).testBit i = _
  rw [Nat.testBit_xor, this, Bool.xor_false]

theorem emp_false {X i} (h : 64 ≤ i) (hx : X.testBit i = true) : emp X = false := by
  cases e : emp X with
  | false => rfl
  | true =>
    have := Nat.le_of_ble_eq_true e
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : X < 2^64) (Nat.pow_le_pow_right (by decide) h))] at hx
    cases hx

theorem emp_bit {X} (h : emp X = false) : ∃ i, 64 ≤ i ∧ X.testBit i = true := by
  apply Classical.byContradiction
  intro hn
  have : X < 2^64 := Nat.lt_pow_two_of_testBit X fun i hi => by
    cases e : X.testBit i with
    | false => rfl
    | true => exact absurd ⟨i, hi, e⟩ hn
  have : emp X = true := Nat.ble_eq_true_of_le (by omega)
  rw [this] at h; cases h

/-- 먼저 계산하고 소금을 친 뒤 넘긴다 -/
noncomputable def frs {α : Type} (n : Nat) (f : Nat → α) : α := frc n fun n => frc (salt n) f
theorem frs_eq {α : Type} (n : Nat) (f : Nat → α) : frs n f = f (salt n) := by unfold frs; rw [frc_eq, frc_eq]

/-- 참이면 t, 아니면 f. 고른 쪽만 계산한다. -/
macro "bif' " b:term:max t:term:max f:term:max : term => `(Bool.rec (motive := fun _ => Bool) $f $t $b)

/-- 모양들의 이동 한 줄: 갈 곳(없으면 0, 아니면 칸 + 1)과 그리로 가는 모양의 집합 -/
inductive Mv where
  | n
  | c (t z : Nat) (tl : Mv)

/-- 모양의 표: 번호 전체, 칸과 방향마다 이동 한 줄, 칸마다 그 칸이 줄 위에 있는 모양 -/
structure ShTab where
  full : Nat
  mv : List Mv
  on : List Nat

def Mv.Has (t j : Nat) : Mv → Prop
  | .n => False
  | .c t' z tl => (t' = t ∧ z.testBit j = true) ∨ tl.Has t j
def Mv.sel (t : Nat) : Mv → Nat
  | .n => 0
  | .c t' z tl => bif Nat.beq t' t then z else tl.sel t

noncomputable def ShTab.at (Z : ShTab) (x : Nat) (d : Bool) : Mv := nth .n Z.mv (Nat.add (Nat.mul 2 x) (Bool.rec 1 0 d))

def ocode : Option Nat → Nat | none => 0 | some y => y + 1

/-- 집합에서 빼기 -/
def drop' (X p : Nat) : Nat := Nat.xor X (Nat.land X p)

/-- 목록을 먼저 계산한 뒤 넘긴다 -/
noncomputable def frl {α : Type} (l : List Nat) : (List Nat → α) → α :=
  List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k []) (fun a _ ih k => frc a fun a => ih fun t => k (a :: t)) l
theorem frl_eq {α : Type} : ∀ (l : List Nat) (k : List Nat → α), frl l k = k l := by
  intro l; induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; show frc a (fun a => frl l fun t => k (a :: t)) = _; rw [frc_eq, ih]

/-! `ocode (S.nxt f x)` 를 커널이 빨리 계산하는 꼴 -/
/-- x 가 없으면 0, 마지막이면 1, 다음이 z 이면 z + 2 -/
noncomputable def aftK (x : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun y t ih => Bool.rec (motive := fun _ => Nat) ih (List.rec (motive := fun _ => Nat) 1 (fun z _ _ => Nat.succ (Nat.succ z)) t) (Nat.beq y x)) l
noncomputable def headK (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun z _ _ => Nat.succ z) l
noncomputable def pickK (a els wrap : Nat) : Nat := Nat.rec (motive := fun _ => Nat) els (fun a _ => Nat.rec (motive := fun _ => Nat) wrap (fun z _ => Nat.succ z) a) a
noncomputable def nxtK (E O : List Nat) (wrap x : Nat) : Nat := pickK (aftK x E) (pickK (aftK x O) wrap wrap) wrap

theorem headK_eq (l : List Nat) : headK l = ocode l.head? := by cases l <;> rfl
theorem aftK_eq (x : Nat) : ∀ l : List Nat, (x ∈ l → ∀ els wrap, pickK (aftK x l) els (ocode wrap) = ocode ((aft x l).or wrap)) ∧ (x ∉ l → aftK x l = 0 ∧ aft x l = none) := by
  intro l; induction l with
  | nil => exact ⟨(fun h => nomatch h), fun _ => ⟨rfl, rfl⟩⟩
  | cons y t ih =>
    have e : aftK x (y :: t) = Bool.rec (motive := fun _ => Nat) (aftK x t) (List.rec (motive := fun _ => Nat) 1 (fun z _ _ => Nat.succ (Nat.succ z)) t) (Nat.beq y x) := rfl
    by_cases h : y = x
    · subst h
      have hb : Nat.beq y y = true := Nat.beq_refl y
      refine ⟨fun _ els wrap => ?_, fun h => absurd (List.mem_cons_self ..) h⟩
      rw [e, hb]; unfold aft; rw [if_pos rfl]
      cases t <;> rfl
    · have hb : Nat.beq y x = false := by
        cases g : Nat.beq y x with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true g) h
      rw [e, hb]; unfold aft; rw [if_neg h]
      refine ⟨fun hm => ih.1 ?_, fun hm => ih.2 fun h' => hm (List.mem_cons_of_mem _ h')⟩
      rcases List.mem_cons.1 hm with h' | h'
      · exact absurd h'.symm h
      · exact h'

theorem nxtK_eq (E O : List Nat) (p : Bool) (x : Nat) : nxtK E O (headK (if p then E else O)) x =
    ocode (if x ∈ E then (aft x E).or (if p then E.head? else O.head?) else (aft x O).or (if p then E.head? else O.head?)) := by
  have hw : headK (if p then E else O) = ocode (if p then E.head? else O.head?) := by cases p <;> exact headK_eq _
  unfold nxtK
  rw [hw]
  by_cases h : x ∈ E
  · rw [if_pos h]; exact (aftK_eq x E).1 h _ _
  · rw [if_neg h, ((aftK_eq x E).2 h).1]
    by_cases h' : x ∈ O
    · exact (aftK_eq x O).1 h' _ _
    · have := (aftK_eq x O).2 h'
      rw [this.1, this.2]; rfl

/-- 모양 S 와 똑같이 움직이는 번호가 모양의 표에 있는가 -/
noncomputable def shapeOk (Z : ShTab) (S : Shape) : Bool :=
  frl S.E fun E => frl S.O fun O => frl E.reverse fun E' => frl O.reverse fun O' =>
  frc (headK (if S.pf then E else O)) fun wf => frc (headK (if S.pb then E' else O')) fun wb =>
  !emp ([0, 1, 2, 3, 4].foldl (fun X x =>
    frs X fun X => frs (Nat.land X ((Z.at x true).sel (nxtK E O wf x))) fun X => frs (Nat.land X ((Z.at x false).sel (nxtK E' O' wb x))) fun X =>
      Nat.rec (motive := fun _ => Nat) (Nat.rec (motive := fun _ => Nat) (drop' X (nth 0 Z.on x)) (fun _ _ => X) (aftK x O)) (fun _ _ => X) (aftK x E)) Z.full)
noncomputable def shapesOk (Z : ShTab) (c : Nat) : Bool := allShapes c (shapeOk Z)

/-- 가능한 갈 곳마다 확인한다. Y 는 아직 가능한 모양들. -/
noncomputable def Mv.each (f : Nat → Nat → Bool) (Y : Nat) (l : Mv) : Bool :=
  Mv.rec (motive := fun _ => Bool) true (fun t z _ ih => frc (Nat.land Y z) fun Y' => bif' (emp Y') ih (frc (salt Y') fun Y' => bif' (f t Y') ih false)) l

/-- x 에서 d 쪽으로 나가는 길 하나. 상(4)을 건너뛰는 경우 같은 줄 r 로 이어 간다. -/
noncomputable def out (Z : ShTab) (m : Nat) (con w : Bool) (r : Row) (X : Nat) (todo : List Nat) (k : Nat → Nat → List Nat → Bool) (n : Nat) : Bool → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Bool → Nat → Nat → Bool) (fun _ _ Y => k Y X todo) (fun _ ih d x Y =>
    (Z.at x d).each (fun t Y => Nat.rec (motive := fun _ => Bool) (k Y X todo) (fun t _ =>
      bif' (bif' con (Nat.beq t 4) false) (ih (d ^^ w) 4 Y)
        (bif' (m.testBit t) (frs (Nat.land X (r.pick t true)) fun X => k Y X todo)
          (frs (Nat.land X (r.pick t d)) fun X => frc (Nat.add (Nat.mul 2 t) (Bool.rec 0 1 d)) fun st => k Y X (st :: todo)))) t) Y) n

/-- 끝: 지나지 않은 칸을 지난다고 적힌 비행을 빼고도 남는가. 정해진 칸은 줄 위에 있기만 하면 된다. -/
noncomputable def leaf (T : Tab) (Z : ShTab) (m P Q Y X : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun X => !emp X) (fun x _ ih X =>
    bif' (bif' (P.testBit x) true (bif' (Q.testBit x) true (bif' (m.testBit x) (Nat.beq (Nat.land Y (nth 0 Z.on x)) Y) false))) (ih X)
      (frs (drop' X (nth 0 T.vis x)) ih)) [0, 1, 2, 3, 4] X

/-- 상태를 하나씩 살핀다. 처음 지나는 칸에서만 모음을 나눈다. `seen` 은 본 상태, P 와 Q 는 통과와 되돌림으로 정한 칸. -/
noncomputable def sweep (T : Tab) (Z : ShTab) (m : Nat) (con w : Bool) (n : Nat) : List Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ _ _ => false) (fun _ ih todo seen P Q Y X =>
    List.rec (motive := fun _ => Bool) (leaf T Z m P Q Y X) (fun st todo _ =>
      bif' (seen.testBit st) (ih todo seen P Q Y X)
        (frc (Nat.div st 2) fun x => frc (Nat.lor seen (Nat.shiftLeft 1 st)) fun seen =>
          let δ := Nat.beq (Nat.mod st 2) 1
          let go := fun (u : Bool) (P Q X : Nat) =>
            out Z m con w (T.row x δ true) X todo (fun Y X todo =>
              out Z m con w (T.row x δ false) X todo (fun Y X todo => ih todo seen P Q Y X) 3 (!(δ ^^ u)) x Y) 3 (δ ^^ u) x Y
          bif' (P.testBit x) (go false P Q X) (bif' (Q.testBit x) (go true P Q X)
            (bif' (frs (Nat.land X (nth 0 T.pass x)) fun X => frc (Nat.lor P (Nat.shiftLeft 1 x)) fun P => go false P Q X)
              (frs (Nat.land X (nth 0 T.bnc x)) fun X => frc (Nat.lor Q (Nat.shiftLeft 1 x)) fun Q => go true P Q X) false)))) todo) n

/-- Y0 에 든 모양만 확인한다 -/
noncomputable def coverW (T : Tab) (Z : ShTab) (m c Y0 : Nat) (w : Bool) : Bool :=
  let con := !m.testBit 4
  bif m.testBit c then
    out Z m con w (T.row0 true) T.full [] (fun Y X todo =>
      out Z m con w (T.row0 false) X todo (fun Y X todo => sweep T Z m con w 40 todo 0 0 0 Y X) 3 false c Y) 3 true c Y0
  else sweep T Z m con w 40 [2 * c + 1] 0 0 0 Y0 T.full

/-- 통과·반사·지남 사이의 뻔한 관계 -/
noncomputable def tidy (T : Tab) (m : Nat) : Bool :=
  [0, 1, 2, 3, 4].all fun x => let p := nth 0 T.pass x; let q := nth 0 T.bnc x; let v := nth 0 T.vis x
    emp (p &&& q) && Nat.beq (p &&& v) p && Nat.beq (q &&& v) q && (!m.testBit x || (emp p && emp q))

/-- 표를 확인한다. 상 의 방향이 정해져 있으면 상 의 모음은 볼 필요가 없다. -/
noncomputable def covers (T : Tab) (Z : ShTab) (m c : Nat) : Bool :=
  tidy T m && coverW T Z m c Z.full false && (m.testBit 4 || coverW T Z m c Z.full true)

/-- 큰 표는 모양을 n 개씩 묶어 따로 확인한다: a 번째 묶음 -/
def slab (Z : ShTab) (n a : Nat) : Nat := Nat.land Z.full (Nat.lor 18446744073709551615 (Nat.shiftLeft (Nat.sub (Nat.pow 2 n) 1) (Nat.add 64 (Nat.mul n a))))
noncomputable def coversAt (T : Tab) (Z : ShTab) (m c n a : Nat) (w : Bool) : Bool := frc (slab Z n a) fun Y => coverW T Z m c Y w

/-! ### 확인하는 함수가 옳다 -/

theorem drop_bit (X p i : Nat) : (drop' X p).testBit i = (X.testBit i && !p.testBit i) := by
  show (X ^^^ (X &&& p)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_and]; cases X.testBit i <;> cases p.testBit i <;> rfl
theorem land_bit (X p i : Nat) : (Nat.land X p).testBit i = (X.testBit i && p.testBit i) := Nat.testBit_and X p i
theorem lor_bit (X p i : Nat) : (Nat.lor X p).testBit i = (X.testBit i || p.testBit i) := Nat.testBit_or X p i
theorem one_bit (x y : Nat) : (Nat.shiftLeft 1 x).testBit y = decide (x = y) := by
  show (1 <<< x).testBit y = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem aft_mem {x y : Nat} : ∀ {l : List Nat}, aft x l = some y → y ∈ l := by
  intro l; induction l with
  | nil => intro h; cases h
  | cons z t ih =>
    intro h
    unfold aft at h
    split at h
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_head? h)
    · exact List.mem_cons_of_mem _ (ih h)

/-- 만나는 글자는 줄 위에 있다 -/
theorem nxt_mem {S : Shape} {f x y} (h : S.nxt f x = some y) : y ∈ S.E ++ S.O := by
  have key : ∀ (E O : List Nat) (p : Bool), (if x ∈ E then (aft x E).or (if p then E.head? else O.head?) else (aft x O).or (if p then E.head? else O.head?)) = some y → y ∈ E ∨ y ∈ O := by
    intro E O p h
    have hd : (if p then E.head? else O.head?) = some y → y ∈ E ∨ y ∈ O := by
      intro h; cases p
      · exact .inr (List.mem_of_mem_head? h)
      · exact .inl (List.mem_of_mem_head? h)
    split at h <;> rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
    · exact .inl (aft_mem h)
    · exact hd h
    · exact .inr (aft_mem h)
    · exact hd h
  unfold Shape.nxt at h
  cases f
  · have := key S.E.reverse S.O.reverse S.pb h
    simpa using this
  · exact List.mem_append.2 (key S.E S.O S.pf h)

theorem hop_mem {S : Shape} {con w} : ∀ {n d x y δ}, S.hop con w n d x = some (y, δ) → y ∈ S.E ++ S.O := by
  intro n; induction n with
  | zero => intro d x y δ h; cases h
  | succ n ih =>
    intro d x y δ h
    unfold Shape.hop at h
    cases e : S.nxt d x with
    | none => rw [e] at h; cases h
    | some t =>
      rw [e] at h
      simp only at h
      cases g : con && Nat.beq t 4 with
      | true => rw [g] at h; exact ih h
      | false => rw [g] at h; cases h; exact nxt_mem e

theorem sel_has {t j} : ∀ {l : Mv}, (l.sel t).testBit j = true → l.Has t j := by
  intro l; induction l with
  | n => intro h; simp [Mv.sel] at h
  | c t' z tl ih =>
    intro h
    unfold Mv.sel at h
    cases e : Nat.beq t' t with
    | true => rw [e] at h; exact .inl ⟨Nat.eq_of_beq_eq_true e, h⟩
    | false => rw [e] at h; exact .inr (ih h)

/-- 모양의 표의 번호 j 가 모양 S 와 똑같이 움직인다 -/
structure Alike (Z : ShTab) (S : Shape) (j : Nat) : Prop where
  ge : 64 ≤ j
  full : Z.full.testBit j = true
  mv : ∀ x < 5, ∀ d, (Z.at x d).Has (ocode (S.nxt d x)) j
  on : ∀ x < 5, (nth 0 Z.on x).testBit j = true → x ∈ S.E ++ S.O

theorem shape_alike {Z S} (h : shapeOk Z S = true) : ∃ j, Alike Z S j := by
  have on : ∀ x X d, Nat.rec (motive := fun _ => Nat) (Nat.rec (motive := fun _ => Nat) d (fun _ _ => X) (aftK x S.O)) (fun _ _ => X) (aftK x S.E) =
      bif (S.E ++ S.O).contains x then X else d := by
    intro x X d
    have nz : ∀ l : List Nat, x ∈ l → ∃ n, aftK x l = n + 1 := fun l h => by
      cases e : aftK x l with
      | succ n => exact ⟨n, rfl⟩
      | zero => have := (aftK_eq x l).1 h 0 (some 0); have g := (aftK_eq x l).1 h 5 (some 0); rw [e] at this g; exact absurd (this.trans g.symm) (by decide)
    by_cases h1 : x ∈ S.E
    · obtain ⟨n, e⟩ := nz _ h1
      rw [e, List.contains_iff_mem.2 (List.mem_append_left _ h1)]; rfl
    · rw [((aftK_eq x S.E).2 h1).1]
      by_cases h2 : x ∈ S.O
      · obtain ⟨n, e⟩ := nz _ h2
        rw [e, List.contains_iff_mem.2 (List.mem_append_right _ h2)]; rfl
      · have : (S.E ++ S.O).contains x = false := by
          cases g : (S.E ++ S.O).contains x with
          | false => rfl
          | true => exact absurd (List.mem_append.1 (List.contains_iff_mem.1 g)) (by simp [h1, h2])
        rw [((aftK_eq x S.O).2 h2).1, this]; rfl
  unfold shapeOk at h
  simp only [frl_eq, frc_eq, Bool.not_eq_true', on] at h
  have nf : ∀ x, nxtK S.E S.O (headK (if S.pf then S.E else S.O)) x = ocode (S.nxt true x) := nxtK_eq S.E S.O S.pf
  have nb : ∀ x, nxtK S.E.reverse S.O.reverse (headK (if S.pb then S.E.reverse else S.O.reverse)) x = ocode (S.nxt false x) := nxtK_eq S.E.reverse S.O.reverse S.pb
  simp only [nf, nb] at h
  obtain ⟨j, hj, hb⟩ := emp_bit h
  have key : ∀ (l : List Nat) (X : Nat), (l.foldl (fun X x =>
      frs X fun X => frs (Nat.land X ((Z.at x true).sel (ocode (S.nxt true x)))) fun X => frs (Nat.land X ((Z.at x false).sel (ocode (S.nxt false x)))) fun X =>
        bif (S.E ++ S.O).contains x then X else drop' X (nth 0 Z.on x)) X).testBit j = true →
      X.testBit j = true ∧ ∀ x ∈ l, (∀ d, (Z.at x d).Has (ocode (S.nxt d x)) j) ∧ ((nth 0 Z.on x).testBit j = true → x ∈ S.E ++ S.O) := by
    intro l; induction l with
    | nil => intro X h; exact ⟨h, fun _ h => by cases h⟩
    | cons x l ih =>
      intro X h
      obtain ⟨h1, h2⟩ := ih _ h
      simp only [frs_eq] at h1
      have h3 : (salt (Nat.land (salt (Nat.land (salt X) ((Z.at x true).sel (ocode (S.nxt true x))))) ((Z.at x false).sel (ocode (S.nxt false x))))).testBit j = true ∧
          ((nth 0 Z.on x).testBit j = true → x ∈ S.E ++ S.O) := by
        cases e : (S.E ++ S.O).contains x with
        | true => rw [e, cond_true] at h1; exact ⟨h1, fun _ => List.contains_iff_mem.1 e⟩
        | false =>
          rw [e, cond_false, drop_bit, Bool.and_eq_true] at h1
          exact ⟨h1.1, fun g => by rw [g] at h1; cases h1.2⟩
      obtain ⟨h3, h4⟩ := h3
      rw [salt_bit hj, land_bit, salt_bit hj, land_bit, salt_bit hj, Bool.and_eq_true, Bool.and_eq_true] at h3
      refine ⟨h3.1.1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨fun d => by cases d; exact sel_has h3.2; exact sel_has h3.1.2, h4⟩
      · exact h2 y hy
  obtain ⟨h1, h2⟩ := key _ _ hb
  have mem : ∀ x < 5, x ∈ [0, 1, 2, 3, 4] := by decide
  exact ⟨j, hj, h1, fun x hx => (h2 x (mem x hx)).1, fun x hx => (h2 x (mem x hx)).2⟩

theorem each_has {f : Nat → Nat → Bool} {Y t j} (hj : 64 ≤ j) (hy : Y.testBit j = true) : ∀ {l : Mv}, l.each f Y = true → l.Has t j →
    ∃ Y', f t Y' = true ∧ Y'.testBit j = true := by
  intro l; induction l with
  | n => intro _ h; cases h
  | c t' z tl ih =>
    intro h hh
    have e : Mv.each f Y (.c t' z tl) = bif' (emp (Nat.land Y z)) (Mv.each f Y tl) (bif' (f t' (salt (Nat.land Y z))) (Mv.each f Y tl) false) := by
      show frc (Nat.land Y z) (fun Y' => bif' (emp Y') (Mv.each f Y tl) (frc (salt Y') fun Y' => bif' (f t' Y') (Mv.each f Y tl) false)) = _
      simp only [frc_eq]
    rw [e] at h
    rcases hh with ⟨rfl, hz⟩ | hh
    · have hb : (Nat.land Y z).testBit j = true := by rw [land_bit, hy, hz]; rfl
      rw [emp_false hj hb] at h
      refine ⟨_, ?_, (salt_bit hj).trans hb⟩
      cases g : f t' (salt (Nat.land Y z)) with
      | true => rfl
      | false => rw [g] at h; cases h
    · cases g : emp (Nat.land Y z) with
      | true => rw [g] at h; exact ih h hh
      | false =>
        rw [g] at h
        cases g2 : f t' (salt (Nat.land Y z)) with
        | true => rw [g2] at h; exact ih h hh
        | false => rw [g2] at h; cases h

/-- 상태를 수로: 칸 y 에 앞쪽(true)이나 뒤쪽으로 닿음 -/
def enc (y : Nat) (δ : Bool) : Nat := 2 * y + (bif δ then 1 else 0)

theorem out_ok {Z S j m con w r X todo k} (hj : Alike Z S j) : ∀ {n d x Y}, x < 5 → Y.testBit j = true →
    out Z m con w r X todo k n d x Y = true → (∀ st ∈ todo, st / 2 ∈ S.E ++ S.O) →
    ∃ Y' X' todo', k Y' X' todo' = true ∧ Y'.testBit j = true ∧ (∀ st ∈ todo, st ∈ todo') ∧ (∀ st ∈ todo', st / 2 ∈ S.E ++ S.O) ∧
      ∀ i, 64 ≤ i → X'.testBit i = true → X.testBit i = true ∧ ∀ y δ, S.hop con w n d x = some (y, δ) →
        r.Has y (δ || m.testBit y) i ∧ (m.testBit y = false → enc y δ ∈ todo') := by
  intro n; induction n with
  | zero => intro d x Y _ hY h ht; exact ⟨Y, X, todo, h, hY, fun _ h => h, ht, fun i _ h => ⟨h, fun y δ e => by cases e⟩⟩
  | succ n ih =>
    intro d x Y hx hY h ht
    obtain ⟨Y', hf, hY'⟩ := each_has hj.ge hY h (hj.mv x hx d)
    cases e : S.nxt d x with
    | none =>
      rw [e] at hf
      refine ⟨Y', X, todo, hf, hY', fun _ h => h, ht, fun i _ h => ⟨h, fun y δ g => ?_⟩⟩
      unfold Shape.hop at g; rw [e] at g; cases g
    | some t =>
      rw [e] at hf
      have hf : bif' (bif' con (Nat.beq t 4) false) (out Z m con w r X todo k n (d ^^ w) 4 Y')
        (bif' (m.testBit t) (frs (Nat.land X (r.pick t true)) fun X => k Y' X todo)
          (frs (Nat.land X (r.pick t d)) fun X => frc (Nat.add (Nat.mul 2 t) (Bool.rec 0 1 d)) fun st => k Y' X (st :: todo))) = true := hf
      have ec : (bif' con (Nat.beq t 4) false) = (con && Nat.beq t 4) := by cases con <;> rfl
      rw [ec] at hf
      cases g : con && Nat.beq t 4 with
      | true =>
        rw [g] at hf
        obtain ⟨Y2, X2, t2, h1, h2, h3, h4, h5⟩ := ih (by decide) hY' hf ht
        refine ⟨Y2, X2, t2, h1, h2, h3, h4, fun i hi hb => ⟨(h5 i hi hb).1, fun y δ q => (h5 i hi hb).2 y δ ?_⟩⟩
        unfold Shape.hop at q; rw [e] at q; simp only [g, cond_true] at q; exact q
      | false =>
        rw [g] at hf
        have hop : ∀ y δ, S.hop con w (n+1) d x = some (y, δ) → y = t ∧ δ = d := by
          intro y δ q
          unfold Shape.hop at q; rw [e] at q; simp only [g, cond_false] at q; cases q; exact ⟨rfl, rfl⟩
        cases hm : m.testBit t with
        | true =>
          rw [hm] at hf
          simp only [frs_eq] at hf
          refine ⟨Y', _, todo, hf, hY', fun _ h => h, ht, fun i hi hb => ?_⟩
          rw [salt_bit hi, land_bit, Bool.and_eq_true] at hb
          refine ⟨hb.1, fun y δ q => ?_⟩
          obtain ⟨rfl, rfl⟩ := hop y δ q
          rw [hm, Bool.or_true]
          exact ⟨pick_has hb.2, fun h => by cases h⟩
        | false =>
          rw [hm] at hf
          simp only [frs_eq, frc_eq] at hf
          have he : Nat.add (Nat.mul 2 t) (Bool.rec 0 1 d) = enc t d := by cases d <;> rfl
          rw [he] at hf
          refine ⟨Y', _, _, hf, hY', fun _ h => List.mem_cons_of_mem _ h, fun st hs => ?_, fun i hi hb => ?_⟩
          · rcases List.mem_cons.1 hs with rfl | hs
            · have : enc t d / 2 = t := by unfold enc; cases d <;> simp <;> omega
              rw [this]; exact nxt_mem e
            · exact ht st hs
          · rw [salt_bit hi, land_bit, Bool.and_eq_true] at hb
            refine ⟨hb.1, fun y δ q => ?_⟩
            obtain ⟨rfl, rfl⟩ := hop y δ q
            rw [hm, Bool.or_false]
            exact ⟨pick_has hb.2, fun _ => List.mem_cons_self ..⟩

theorem enc_div (y δ) : enc y δ / 2 = y := by unfold enc; cases δ <;> simp <;> omega
theorem enc_mod (y δ) : Nat.beq (enc y δ % 2) 1 = δ := by
  unfold enc; cases δ
  · have : (2 * y + (bif false then 1 else 0)) % 2 = 0 := by simp
    rw [this]; rfl
  · have : (2 * y + (bif true then 1 else 0)) % 2 = 1 := by simp
    rw [this]; rfl
theorem enc_dec (st) : enc (st / 2) (Nat.beq (st % 2) 1) = st := by
  unfold enc
  rcases Nat.mod_two_eq_zero_or_one st with h | h <;> rw [h]
  · show 2 * (st / 2) + 0 = st; omega
  · show 2 * (st / 2) + 1 = st; omega

/-- 상태 st 에서 나가는 두 길을 비행 i 가 따른다 -/
def Keeps (T : Tab) (m : Nat) (S : Shape) (con w : Bool) (b : Nat → Bool) (i : Nat) (R : Nat → Prop) (st : Nat) : Prop :=
  ∀ f y ε, S.mv con w (Nat.beq (st % 2) 1 ^^ (b (st / 2) ^^ !f)) (st / 2) = some (y, ε) →
    (T.row (st / 2) (Nat.beq (st % 2) 1) f).Has y (ε || m.testBit y) i ∧ (m.testBit y = false → R (enc y ε))

/-- 비행 i 의 통과·반사·지남이 실제와 맞는다 -/
structure Marks (T : Tab) (S : Shape) (b : Nat → Bool) (i : Nat) : Prop where
  pass : ∀ x < 5, (nth 0 T.pass x).testBit i = true → b x = false
  bnc : ∀ x < 5, (nth 0 T.bnc x).testBit i = true → b x = true
  vis : ∀ x < 5, (nth 0 T.vis x).testBit i = true → x ∈ S.E ++ S.O

theorem tidy_ok {T m} (h : tidy T m = true) {x i} (hx : x < 5) (hi : 64 ≤ i) :
    ((nth 0 T.pass x).testBit i = true → (nth 0 T.bnc x).testBit i = false ∧ (nth 0 T.vis x).testBit i = true ∧ m.testBit x = false) ∧
    ((nth 0 T.bnc x).testBit i = true → (nth 0 T.pass x).testBit i = false ∧ (nth 0 T.vis x).testBit i = true ∧ m.testBit x = false) := by
  have := List.all_eq_true.1 h x ((by decide : ∀ x < 5, x ∈ [0, 1, 2, 3, 4]) x hx)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have no : ∀ {X : Nat}, emp X = true → X.testBit i = true → False := fun e hb => by rw [emp_false hi hb] at e; cases e
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · cases hq : (nth 0 T.bnc x).testBit i with
      | false => rfl
      | true => exact (no h1 (by rw [Nat.testBit_and, hp, hq]; rfl)).elim
    · rw [← h2, Nat.testBit_and, Bool.and_eq_true] at hp; exact hp.2
    · rcases h4 with h4 | h4
      · exact h4
      · exact (no h4.1 hp).elim
  · intro hq
    refine ⟨?_, ?_, ?_⟩
    · cases hp : (nth 0 T.pass x).testBit i with
      | false => rfl
      | true => exact (no h1 (by rw [Nat.testBit_and, hp, hq]; rfl)).elim
    · rw [← h3, Nat.testBit_and, Bool.and_eq_true] at hq; exact hq.2
    · rcases h4 with h4 | h4
      · exact h4
      · exact (no h4.2 hq).elim

/-- 지금까지 정한 모음 -/
structure Set' (T : Tab) (S : Shape) (b : Nat → Bool) (P Q X : Nat) : Prop where
  p : ∀ x, P.testBit x = true → x ∈ S.E ++ S.O ∧ b x = false ∧ ∀ i, 64 ≤ i → X.testBit i = true → (nth 0 T.pass x).testBit i = true
  q : ∀ x, Q.testBit x = true → x ∈ S.E ++ S.O ∧ b x = true ∧ ∀ i, 64 ≤ i → X.testBit i = true → (nth 0 T.bnc x).testBit i = true

theorem Set'.sub {T S b P Q X X'} (h : Set' T S b P Q X) (hs : ∀ i, 64 ≤ i → X'.testBit i = true → X.testBit i = true) : Set' T S b P Q X' :=
  ⟨fun x hx => ⟨(h.p x hx).1, (h.p x hx).2.1, fun i hi hb => (h.p x hx).2.2 i hi (hs i hi hb)⟩,
   fun x hx => ⟨(h.q x hx).1, (h.q x hx).2.1, fun i hi hb => (h.q x hx).2.2 i hi (hs i hi hb)⟩⟩

theorem leaf_ok {T Z S j m b P Q Y X} (hj : Alike Z S j) (hY : Y.testBit j = true) (ht : tidy T m = true) (hs : Set' T S b P Q X)
    (h : leaf T Z m P Q Y X = true) : ∃ i, 64 ≤ i ∧ X.testBit i = true ∧ Marks T S b i := by
  have key : ∀ (l : List Nat) (X : Nat), List.rec (motive := fun _ => Nat → Bool) (fun X => !emp X) (fun x _ ih X =>
      bif' (bif' (P.testBit x) true (bif' (Q.testBit x) true (bif' (m.testBit x) (Nat.beq (Nat.land Y (nth 0 Z.on x)) Y) false))) (ih X)
        (frs (drop' X (nth 0 T.vis x)) ih)) l X = true →
      ∃ i, 64 ≤ i ∧ X.testBit i = true ∧ ∀ x ∈ l, P.testBit x = true ∨ Q.testBit x = true ∨
        (m.testBit x = true ∧ (nth 0 Z.on x).testBit j = true) ∨ (nth 0 T.vis x).testBit i = false := by
    intro l; induction l with
    | nil => intro X h; obtain ⟨i, hi, hb⟩ := emp_bit (Bool.not_eq_true' _ ▸ h); exact ⟨i, hi, hb, fun _ h => by cases h⟩
    | cons x l ih =>
      intro X h
      simp only [frs_eq] at h
      have keep : (P.testBit x = true ∨ Q.testBit x = true ∨ (m.testBit x = true ∧ (nth 0 Z.on x).testBit j = true)) →
          (∃ i, 64 ≤ i ∧ X.testBit i = true ∧ ∀ x ∈ l, P.testBit x = true ∨ Q.testBit x = true ∨
            (m.testBit x = true ∧ (nth 0 Z.on x).testBit j = true) ∨ (nth 0 T.vis x).testBit i = false) →
          ∃ i, 64 ≤ i ∧ X.testBit i = true ∧ ∀ y ∈ x :: l, P.testBit y = true ∨ Q.testBit y = true ∨
            (m.testBit y = true ∧ (nth 0 Z.on y).testBit j = true) ∨ (nth 0 T.vis y).testBit i = false := by
        rintro hx ⟨i, h1, h2, h3⟩
        refine ⟨i, h1, h2, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · rcases hx with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inl hx))
        · exact h3 y hy
      have dr : List.rec (motive := fun _ => Nat → Bool) (fun X => !emp X) (fun x _ ih X =>
          bif' (bif' (P.testBit x) true (bif' (Q.testBit x) true (bif' (m.testBit x) (Nat.beq (Nat.land Y (nth 0 Z.on x)) Y) false))) (ih X)
            (frs (drop' X (nth 0 T.vis x)) ih)) l (salt (drop' X (nth 0 T.vis x))) = true →
          ∃ i, 64 ≤ i ∧ X.testBit i = true ∧ ∀ y ∈ x :: l, P.testBit y = true ∨ Q.testBit y = true ∨
            (m.testBit y = true ∧ (nth 0 Z.on y).testBit j = true) ∨ (nth 0 T.vis y).testBit i = false := by
        intro h
        obtain ⟨i, h1, h2, h3⟩ := ih _ h
        rw [salt_bit h1, drop_bit, Bool.and_eq_true] at h2
        refine ⟨i, h1, h2.1, fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr (.inr (.inr (by simpa using h2.2)))
        · exact h3 y hy
      simp only [← frs_eq] at dr
      simp only [frs_eq] at dr
      cases hp : P.testBit x with
      | true => simp only [hp] at h; exact keep (.inl hp) (ih X (by simpa only [frs_eq] using h))
      | false =>
        cases hq : Q.testBit x with
        | true => simp only [hp, hq] at h; exact keep (.inr (.inl hq)) (ih X (by simpa only [frs_eq] using h))
        | false =>
          cases hm : m.testBit x with
          | false => simp only [hp, hq, hm] at h; exact dr h
          | true =>
            cases hb : Nat.beq (Nat.land Y (nth 0 Z.on x)) Y with
            | false => simp only [hp, hq, hm, hb] at h; exact dr h
            | true =>
              simp only [hp, hq, hm, hb] at h
              refine keep (.inr (.inr ⟨hm, ?_⟩)) (ih X (by simpa only [frs_eq] using h))
              rw [← Nat.eq_of_beq_eq_true hb, land_bit, Bool.and_eq_true] at hY
              exact hY.2
  obtain ⟨i, hi, hX, hl⟩ := key [0, 1, 2, 3, 4] X h
  have hl : ∀ x < 5, _ := fun x hx => hl x ((by decide : ∀ x < 5, x ∈ [0, 1, 2, 3, 4]) x hx)
  refine ⟨i, hi, hX, fun x hx hb => ?_, fun x hx hb => ?_, fun x hx hb => ?_⟩
  · obtain ⟨t1, t2, t3⟩ := (tidy_ok ht hx hi).1 hb
    rcases hl x hx with h | h | h | h
    · exact (hs.p x h).2.1
    · rw [(hs.q x h).2.2 i hi hX] at t1; cases t1
    · rw [h.1] at t3; cases t3
    · rw [h] at t2; cases t2
  · obtain ⟨t1, t2, t3⟩ := (tidy_ok ht hx hi).2 hb
    rcases hl x hx with h | h | h | h
    · rw [(hs.p x h).2.2 i hi hX] at t1; cases t1
    · exact (hs.q x h).2.1
    · rw [h.1] at t3; cases t3
    · rw [h] at t2; cases t2
  · rcases hl x hx with h | h | h | h
    · exact (hs.p x h).1
    · exact (hs.q x h).1
    · exact hj.on x hx h.2
    · rw [h] at hb; cases hb

theorem sweep_ok {T Z S j m con w b} (hS : S.Ok) (hj : Alike Z S j) (ht : tidy T m = true) : ∀ {n todo seen P Q Y X},
    sweep T Z m con w n todo seen P Q Y X = true → Y.testBit j = true → (∀ st ∈ todo, st / 2 ∈ S.E ++ S.O) → Set' T S b P Q X →
    ∃ i, 64 ≤ i ∧ X.testBit i = true ∧ Marks T S b i ∧ ∃ R : Nat → Prop, (∀ st, seen.testBit st = true → R st) ∧ (∀ st ∈ todo, R st) ∧
      ∀ st, R st → seen.testBit st = false → Keeps T m S con w b i R st := by
  intro n; induction n with
  | zero => intro todo seen P Q Y X h; cases h
  | succ n ih =>
    intro todo seen P Q Y X h hY hd hs
    cases todo with
    | nil =>
      obtain ⟨i, h1, h2, h3⟩ := leaf_ok hj hY ht hs h
      exact ⟨i, h1, h2, h3, fun st => seen.testBit st = true, fun _ h => h, fun _ h => (by cases h), fun st h g => by rw [h] at g; cases g⟩
    | cons st todo =>
      have hx : st / 2 ∈ S.E ++ S.O := hd st (List.mem_cons_self ..)
      have hx5 := hS.lt _ hx
      have hd' : ∀ s ∈ todo, s / 2 ∈ S.E ++ S.O := fun s hs => hd s (List.mem_cons_of_mem _ hs)
      cases hse : seen.testBit st with
      | true =>
        have h : sweep T Z m con w n todo seen P Q Y X = true := by
          have h : bif' (seen.testBit st) (sweep T Z m con w n todo seen P Q Y X) _ = true := h
          rw [hse] at h; exact h
        obtain ⟨i, h1, h2, h3, R, h4, h5, h6⟩ := ih h hY hd' hs
        refine ⟨i, h1, h2, h3, R, h4, fun s hs => ?_, h6⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · exact h4 _ hse
        · exact h5 s hs
      | false =>
        -- 이 상태를 모음 u 로 살핀다
        have go : ∀ (u : Bool) (P Q X' : Nat), b (st / 2) = u → Set' T S b P Q X' → (∀ i, 64 ≤ i → X'.testBit i = true → X.testBit i = true) →
            out Z m con w (T.row (st / 2) (Nat.beq (st % 2) 1) true) X' todo (fun Y X todo =>
              out Z m con w (T.row (st / 2) (Nat.beq (st % 2) 1) false) X todo (fun Y X todo => sweep T Z m con w n todo (Nat.lor seen (Nat.shiftLeft 1 st)) P Q Y X)
                3 (!(Nat.beq (st % 2) 1 ^^ u)) (st / 2) Y) 3 (Nat.beq (st % 2) 1 ^^ u) (st / 2) Y = true →
            ∃ i, 64 ≤ i ∧ X.testBit i = true ∧ Marks T S b i ∧ ∃ R : Nat → Prop, (∀ st, seen.testBit st = true → R st) ∧ (∀ s ∈ st :: todo, R s) ∧
              ∀ st, R st → seen.testBit st = false → Keeps T m S con w b i R st := by
          intro u P Q X' hu hs' hsub h
          obtain ⟨Y1, X1, t1, h1, hY1, sub1, on1, g1⟩ := out_ok hj hx5 hY h hd'
          obtain ⟨Y2, X2, t2, h2, hY2, sub2, on2, g2⟩ := out_ok hj hx5 hY1 h1 on1
          obtain ⟨i, hi, hb, hm, R, r1, r2, r3⟩ := ih h2 hY2 on2 (hs'.sub fun i hi hb => (g1 i hi (g2 i hi hb).1).1)
          have hb1 := (g2 i hi hb).1
          have seen' : ∀ s, (Nat.lor seen (Nat.shiftLeft 1 st)).testBit s = (seen.testBit s || decide (st = s)) := fun s => by rw [lor_bit, one_bit]
          refine ⟨i, hi, hsub i hi (g1 i hi hb1).1, hm, R, fun s hs => r1 s (by rw [seen', hs]; rfl), fun s hs => ?_, fun s hR hns => ?_⟩
          · rcases List.mem_cons.1 hs with rfl | hs
            · exact r1 _ (by rw [seen']; simp)
            · exact r2 s (sub2 s (sub1 s hs))
          · by_cases e : st = s
            · subst e
              intro f y ε q
              rw [hu] at q
              cases f with
              | true =>
                have e : (Nat.beq (st % 2) 1 ^^ (u ^^ !true)) = (Nat.beq (st % 2) 1 ^^ u) := by cases u <;> rfl
                rw [e] at q
                have := (g1 i hi hb1).2 y ε q
                exact ⟨this.1, fun h => r2 _ (sub2 _ (this.2 h))⟩
              | false =>
                have e : (Nat.beq (st % 2) 1 ^^ (u ^^ !false)) = !(Nat.beq (st % 2) 1 ^^ u) := by cases u <;> cases Nat.beq (st % 2) 1 <;> rfl
                rw [e] at q
                have := (g2 i hi hb).2 y ε q
                exact ⟨this.1, fun h => r2 _ (this.2 h)⟩
            · exact r3 s hR (by rw [seen', hns]; simpa using e)
        have h : bif' (seen.testBit st) (sweep T Z m con w n todo seen P Q Y X) (frc (Nat.div st 2) fun x => frc (Nat.lor seen (Nat.shiftLeft 1 st)) fun seen =>
          let δ := Nat.beq (Nat.mod st 2) 1
          let go := fun (u : Bool) (P Q X : Nat) =>
            out Z m con w (T.row x δ true) X todo (fun Y X todo =>
              out Z m con w (T.row x δ false) X todo (fun Y X todo => sweep T Z m con w n todo seen P Q Y X) 3 (!(δ ^^ u)) x Y) 3 (δ ^^ u) x Y
          bif' (P.testBit x) (go false P Q X) (bif' (Q.testBit x) (go true P Q X)
            (bif' (frs (Nat.land X (nth 0 T.pass x)) fun X => frc (Nat.lor P (Nat.shiftLeft 1 x)) fun P => go false P Q X)
              (frs (Nat.land X (nth 0 T.bnc x)) fun X => frc (Nat.lor Q (Nat.shiftLeft 1 x)) fun Q => go true P Q X) false))) = true := h
        rw [hse] at h
        simp only [frs_eq, frc_eq] at h
        have e1 : Nat.div st 2 = st / 2 := rfl
        have e2 : Nat.mod st 2 = st % 2 := rfl
        rw [e1, e2] at h
        cases hp : P.testBit (st / 2) with
        | true => rw [hp] at h; exact go false P Q X (hs.p _ hp).2.1 hs (fun _ _ h => h) h
        | false =>
          rw [hp] at h
          cases hq : Q.testBit (st / 2) with
          | true => rw [hq] at h; exact go true P Q X (hs.q _ hq).2.1 hs (fun _ _ h => h) h
          | false =>
            rw [hq] at h
            have both : ∀ A B : Bool, (bif' A B false) = true → A = true ∧ B = true := by intro A B h; cases A <;> cases B <;> first | exact ⟨rfl, rfl⟩ | cases h
            obtain ⟨ha, hc⟩ := both _ _ h
            have sub : ∀ p i, 64 ≤ i → (salt (Nat.land X p)).testBit i = true → X.testBit i = true ∧ p.testBit i = true := fun p i hi hb => by
              rw [salt_bit hi, land_bit, Bool.and_eq_true] at hb; exact hb
            cases hb : b (st / 2) with
            | false =>
              refine go false _ Q _ hb ⟨fun x hx' => ?_, (hs.sub fun i hi h => (sub _ i hi h).1).q⟩ (fun i hi h => (sub _ i hi h).1) ha
              rw [lor_bit, one_bit, Bool.or_eq_true] at hx'
              rcases hx' with h | h
              · exact (hs.sub fun i hi h => (sub _ i hi h).1).p x h
              · have h := of_decide_eq_true h; subst h; exact ⟨hx, hb, fun i hi h => (sub _ i hi h).2⟩
            | true =>
              refine go true P _ _ hb ⟨(hs.sub fun i hi h => (sub _ i hi h).1).p, fun x hx' => ?_⟩ (fun i hi h => (sub _ i hi h).1) hc
              rw [lor_bit, one_bit, Bool.or_eq_true] at hx'
              rcases hx' with h | h
              · exact (hs.sub fun i hi h => (sub _ i hi h).1).q x h
              · have h := of_decide_eq_true h; subst h; exact ⟨hx, hb, fun i hi h => (sub _ i hi h).2⟩

/-- 모양 S 의 번호 j 가 Y0 에 들어 있으면 비행이 표에 있다 -/
theorem coverW_ok {T Z S m c j w Y0} {b : Nat → Bool} (hS : S.Ok) (hcE : c ∈ S.E) (hj : Alike Z S j) (hY0 : Y0.testBit j = true) (ht : tidy T m = true)
    (hw : coverW T Z m c Y0 w = true) (hmv : ∀ d x, S.mv (!m.testBit 4) (b 4) d x = S.mv (!m.testBit 4) w d x) : ∃ i R, Follows T m c S b i R := by
  have hcL : c ∈ S.E ++ S.O := List.mem_append_left _ hcE
  have hc : c < 5 := hS.lt c hcL
  have none' : ∀ X, Set' T S b 0 0 X := fun X => ⟨fun x h => by simp at h, fun x h => by simp at h⟩
  -- 훑기의 결과를 옮긴다
  have fin : ∀ {i : Nat} {R : Nat → Prop}, 64 ≤ i → T.full.testBit i = true → Marks T S b i → (∀ st, R st → (0 : Nat).testBit st = false → Keeps T m S (!m.testBit 4) w b i R st) →
      (m.testBit c = false → R (enc c true)) → (m.testBit c = true → ∀ f y δ, S.mv (!m.testBit 4) w f c = some (y, δ) →
        (T.row0 f).Has y (δ || m.testBit y) i ∧ (m.testBit y = false → R (enc y δ))) → Follows T m c S b i fun x δ => R (enc x δ) := by
    intro i R hi hf hm hk hb hs
    refine ⟨hi, hf, hb, fun h f y δ q => hs h f y δ (by rw [← hmv]; exact q), fun x δ hR f y ε q => ?_, hm.pass, hm.bnc, hm.vis⟩
    have := hk _ hR (Nat.zero_testBit _) f y ε (by rw [enc_div, enc_mod, ← hmv]; exact q)
    rwa [enc_div, enc_mod] at this
  unfold coverW at hw
  cases hm : m.testBit c with
  | false =>
    simp only [hm, cond_false] at hw
    have e : 2 * c + 1 = enc c true := rfl
    rw [e] at hw
    obtain ⟨i, h1, h2, h3, R, _, h5, h6⟩ := sweep_ok hS hj ht hw hY0 (fun st hs => by
      rw [List.mem_singleton.1 hs, enc_div]; exact hcL) (none' _)
    exact ⟨i, _, fin h1 h2 h3 h6 (fun _ => h5 _ (List.mem_cons_self ..)) (fun h => by rw [hm] at h; cases h)⟩
  | true =>
    simp only [hm, cond_true] at hw
    obtain ⟨Y1, X1, t1, h1, hY1, sub1, on1, g1⟩ := out_ok hj hc hY0 hw (fun _ h => by cases h)
    obtain ⟨Y2, X2, t2, h2, hY2, sub2, on2, g2⟩ := out_ok hj hc hY1 h1 on1
    obtain ⟨i, hi, hb, hk, R, _, r2, r3⟩ := sweep_ok hS hj ht h2 hY2 on2 (none' _)
    have hb1 := (g2 i hi hb).1
    refine ⟨i, _, fin hi (g1 i hi hb1).1 hk r3 (fun h => by rw [hm] at h; cases h) (fun _ f y δ q => ?_)⟩
    cases f with
    | true => have := (g1 i hi hb1).2 y δ q; exact ⟨this.1, fun h => r2 _ (sub2 _ (this.2 h))⟩
    | false => have := (g2 i hi hb).2 y δ q; exact ⟨this.1, fun h => r2 _ (this.2 h)⟩

/-- 상 의 모음에 따라 필요한 확인만 고른다 -/
theorem covers_sel {T Z m c} (hZ : shapesOk Z c = true) (ht : tidy T m = true)
    (h : ∀ j, 64 ≤ j → Z.full.testBit j = true → ∀ w, (m.testBit 4 = true → w = false) → ∃ Y0, Y0.testBit j = true ∧ coverW T Z m c Y0 w = true) : Covers T m c := by
  intro S hS hcE b
  obtain ⟨j, hj⟩ := shape_alike (all_shapes hZ hS hcE)
  cases hm : m.testBit 4 with
  | true =>
    obtain ⟨Y0, h1, h2⟩ := h j hj.ge hj.full false (fun _ => rfl)
    exact coverW_ok hS hcE hj h1 ht h2 fun d x => by rw [hm]; exact hop_free S (b 4) 3 d x
  | false =>
    obtain ⟨Y0, h1, h2⟩ := h j hj.ge hj.full (b 4) (fun h => by rw [hm] at h; cases h)
    exact coverW_ok hS hcE hj h1 ht h2 fun _ _ => rfl

/-- **`covers` 가 참이면 표는 빠짐없다.** 모양의 표 Z 는 칸마다 한 번만 확인하면 된다. -/
theorem covers_ok {T Z m c} (hZ : shapesOk Z c = true) (h : covers T Z m c = true) : Covers T m c := by
  unfold covers at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  refine covers_sel hZ h.1.1 fun j _ hf w hw => ⟨_, hf, ?_⟩
  cases w with
  | false => exact h.1.2
  | true => rcases h.2 with g | g; exact absurd (hw g) (by decide); exact g

theorem slab_bit {Z n j} (hn : 0 < n) (hj : 64 ≤ j) (hf : Z.full.testBit j = true) : (slab Z n ((j - 64) / n)).testBit j = true := by
  have e : slab Z n ((j - 64) / n) = Z.full &&& (18446744073709551615 ||| ((2 ^ n - 1) <<< (64 + n * ((j - 64) / n)))) := rfl
  have h1 := Nat.div_add_mod (j - 64) n
  have h2 := Nat.mod_lt (j - 64) hn
  rw [e, Nat.testBit_and, hf, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega : j ≥ 64 + n * ((j - 64) / n)), decide_eq_true (by omega : j - (64 + n * ((j - 64) / n)) < n)]
  simp

/-- 묶음으로 나누어 확인한 경우. k 묶음이면 모든 모양이 들어간다. -/
theorem covers_slabs {T Z m c n k} (hn : 0 < n) (hZ : shapesOk Z c = true) (ht : tidy T m = true) (hk : Nat.ble (Nat.pow 2 (Nat.add 64 (Nat.mul n k))) Z.full = false)
    (h : ∀ a < k, coversAt T Z m c n a false = true ∧ (m.testBit 4 = false → coversAt T Z m c n a true = true)) : Covers T m c := by
  refine covers_sel hZ ht fun j hj hf w hw => ⟨_, slab_bit hn hj hf, ?_⟩
  have hlt : Z.full < 2 ^ (64 + n * k) := Nat.lt_of_not_le fun g => by
    have := Nat.ble_eq_true_of_le g
    exact absurd (hk.symm.trans this) (by decide)
  have hjk : j < 64 + n * k := by
    refine Nat.lt_of_not_le fun g => ?_
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) g))] at hf; cases hf
  have ha : (j - 64) / n < k := (Nat.div_lt_iff_lt_mul hn).2 (by rw [Nat.mul_comm]; omega)
  obtain ⟨h1, h2⟩ := h _ ha
  unfold coversAt at h1 h2
  simp only [frc_eq] at h1 h2
  cases w with
  | false => exact h1
  | true => exact h2 (by cases g : m.testBit 4 with | false => rfl | true => exact absurd (hw g) (by decide))

end Aheui
#print axioms Aheui.hop_mv
#print axioms Aheui.pick_has
#print axioms Aheui.shape_alike
#print axioms Aheui.out_ok
#print axioms Aheui.sweep_ok
#print axioms Aheui.covers_ok
#print axioms Aheui.covers_slabs
