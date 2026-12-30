import RailFn
/-! # 비행의 표를 확인하는 함수
  여기에는 정의만 있다. 뜻과 증명은 `Flight` 와 `Table` 에 있다. 그래서 증명을 고쳐도 표를 다시 확인할 필요가 없다. -/
namespace Aheui

/-- `av` 의 번호를 겹치지 않게 늘어놓는 모든 방법에 P 를 확인한다 (n 은 늘어놓을 수 있는 최대 개수) -/
def allArr (P : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, l => P l
  | n+1, av, l => P l && av.all fun x => allArr P n (av.erase x) (x :: l)
/-- 칸 c 가 `E` 에 있는 모든 모양에 P 를 확인한다 -/
def allShapes (c : Nat) (P : Shape → Bool) : Bool :=
  allArr (fun l => (List.range (l.length + 1)).all fun i => !(l.take i).contains c ||
    (P ⟨l.take i, l.drop i, true, true⟩ && P ⟨l.take i, l.drop i, true, false⟩ && P ⟨l.take i, l.drop i, false, true⟩ && P ⟨l.take i, l.drop i, false, false⟩)) 5 [0, 1, 2, 3, 4] []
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
def Row.pick (t : Nat) (δ : Bool) : Row → Nat
  | .n => 0
  | .c t' s a b tl => bif Nat.beq t' t then s &&& (bif δ then a else b) else tl.pick t δ
noncomputable def Tab.row (T : Tab) (x : Nat) (δ f : Bool) : Row := nth .n T.rows (Nat.add (Nat.mul 4 x) (Bool.rec (Bool.rec 2 3 f) (Bool.rec 0 1 f) δ))
noncomputable def Tab.row0 (T : Tab) (f : Bool) : Row := nth .n T.rows (Bool.rec 20 21 f)
/-- x 에서 d 쪽으로 떠나 처음 만나는 글자와 그때의 방향. `con` 이면 상(4)은 지나가는 칸일 뿐이고 `w` 이면 방향을 되돌린다. -/
def Shape.hop (S : Shape) (con w : Bool) : Nat → Bool → Nat → Option (Nat × Bool)
  | 0, _, _ => none
  | n+1, d, x => match S.nxt d x with
    | none => none
    | some t => bif con && Nat.beq t 4 then S.hop con w n (d ^^ w) 4 else some (t, d)
/-- 상 을 세 번 넘게 지나면 영원히 상 위에 있다 -/
def Shape.mv (S : Shape) (con w d : Bool) (x : Nat) : Option (Nat × Bool) := S.hop con w 3 d x
/-- 먼저 계산하고 소금을 친 뒤 넘긴다 -/
noncomputable def frs {α : Type} (n : Nat) (f : Nat → α) : α := frc n fun n => frc (salt n) f
/-- 모양들의 이동 한 줄: 갈 곳(없으면 0, 아니면 칸 + 1)과 그리로 가는 모양의 집합 -/
inductive Mv where
  | n
  | c (t z : Nat) (tl : Mv)
/-- 모양의 표: 번호 전체, 칸과 방향마다 이동 한 줄, 칸마다 그 칸이 줄 위에 있는 모양 -/
structure ShTab where
  full : Nat
  mv : List Mv
  on : List Nat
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
/-- x 가 없으면 0, 마지막이면 1, 다음이 z 이면 z + 2 -/
noncomputable def aftK (x : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun y t ih => Bool.rec (motive := fun _ => Nat) ih (List.rec (motive := fun _ => Nat) 1 (fun z _ _ => Nat.succ (Nat.succ z)) t) (Nat.beq y x)) l
noncomputable def headK (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun z _ _ => Nat.succ z) l
noncomputable def pickK (a els wrap : Nat) : Nat := Nat.rec (motive := fun _ => Nat) els (fun a _ => Nat.rec (motive := fun _ => Nat) wrap (fun z _ => Nat.succ z) a) a
noncomputable def nxtK (E O : List Nat) (wrap x : Nat) : Nat := pickK (aftK x E) (pickK (aftK x O) wrap wrap) wrap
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

end Aheui
