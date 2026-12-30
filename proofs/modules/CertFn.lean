import Bits
import Lean
/-! # 증명서를 확인하는 함수
  여기에는 정의만 있다. 뜻과 증명은 이름이 같은 정리가 있는 파일에 있다. 그래서 증명을 고쳐도 표를 다시 확인할 필요가 없다. -/
namespace Aheui
noncomputable section

/-- 명령 c 가 앞으로 가려면 있어야 하는 원소 수 -/
def nC : Nat → Nat | 0 => 1 | 2 => 2 | 3 => 1 | _ => 0
/-- 길이 n 에서 명령 c 를 마친 뒤의 길이 -/
def lnC (c n : Nat) : Nat := if nC c ≤ n then (match c with | 0 => n - 1 | 1 => n + 1 | 2 => n - 1 | 3 => n + 1 | _ => n) else n
def lnL : List Nat → Nat → Nat
  | [], n => n
  | c :: l, n => lnL l (lnC c n)
/-- 방향을 붙인 명령열 -/
def fl : List Nat → Nat → List (Nat × Bool)
  | [], _ => []
  | c :: l, n => (c, decide (nC c ≤ n)) :: fl l (lnC c n)
/-- `one` 을 자연수로. 정해 둔 글자 z 를 다 읽었으면 `none`. -/
def oneN (c : Nat) (q z : List Nat) : Option (List Nat × List Nat × Bool) :=
  match c with
  | 0 => (match q with | [] => some ([], z, false) | a :: t => some (t, z, !(Nat.beq a 0)))
  | 1 => (match z with | [] => none | c :: z => some (q ++ [c], z, true))
  | 2 => (match q with | a :: b :: t => some (t ++ [(a + b) % 18446744073709551616], z, true) | _ => some (q, z, false))
  | 3 => (match q with | [] => some ([], z, false) | a :: t => some (a :: a :: t, z, true))
  | _ => some (q, z, true)
/-- 방향까지 맞는지 보며 자연수로 돌린다 -/
def runN : List (Nat × Bool) → List Nat → List Nat → Option (List Nat × List Nat)
  | [], q, z => some (q, z)
  | (c, f) :: l, q, z => match oneN c q z with
    | none => none
    | some (q', z', f') => if f' = f then runN l q' z' else none
/-- 명령열을 수 하나로. `상` 은 적지 않는다. -/
def hK (c h : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.add (Nat.mul 8 h) (Nat.succ c)) h (Nat.ble 4 c)
def cde (l : List Nat) : Nat := l.foldl (fun h c => hK c h) 0

/-- 명령 하나: 방향, 맨 앞 값의 사본을 다 썼는가, 사본의 수, 나머지의 길이. md 이면 길이를 세지 않는다. -/
def ab1 (md : Bool) (c h : Nat) (z : Bool) (l : Nat) : Option (Bool × Bool × Nat × Nat) :=
  match c with
  | 0 => if Nat.ble 2 h then some (!z, false, h - 1, l) else some (!z, true, 0, l)
  | 1 => some (true, false, h, l + 1)
  | 2 => if Nat.ble 3 h then some (true, false, h - 2, l + 1) else if Nat.beq h 2 then some (true, true, 0, l + 1) else if !md && Nat.beq l 0 then some (false, false, h, l) else none
  | 3 => some (true, false, h + 1, l)
  | _ => some (true, false, h, l)
/-- v 를 m 번 -/
def Rp {α : Type} (m : Nat) (v : List α) : List α := (List.replicate m v).flatten
/-- 명령열을 따라 맨 앞 값의 사본 수. 이웃한 두 값을 더하면 `none`. -/
def hsL : List Nat → Nat → Option Nat
  | [], h => some h
  | c :: l, h => match ab1 true c h false 0 with | some (true, ng, h', _) => hsL l (if ng then 1 else h') | _ => none
/-- 명령 하나. `ㅊ` 이 0 을 보거나 읽을 글자가 없으면 `none`. -/
def stp (c : Nat) (q z : List Nat) : Option (List Nat × List Nat) :=
  match c with
  | 0 => (match q with | [] => some ([], z) | a :: t => bif Nat.beq a 0 then none else some (t, z))
  | 1 => (match z with | [] => none | c :: z => some (q ++ [c], z))
  | 2 => (match q with | a :: b :: t => some (t ++ [(a + b) % 18446744073709551616], z) | _ => some (q, z))
  | 3 => (match q with | [] => some ([], z) | a :: t => some (a :: a :: t, z))
  | _ => some (q, z)
def rn : List Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | [], q, z => some (q, z)
  | c :: l, q, z => match stp c q z with | none => none | some (q', z') => rn l q' z'
/-- 맨 앞이 `-` 나 `1` 이 아니다 -/
def okH : List Nat → Bool | [] => false | a :: _ => !(Nat.beq a 45) && !(Nat.beq a 49)
def rnH : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | c :: l, q, z => match stp c q z with | none => false | some (q', z') => okH q' && rnH l q' z'
inductive Crt where
  | lose (a b : Nat) (m k : Nat)
  | dbl (a b : Nat) (j h M r : Nat)
  | odd (a : Nat) (j : Nat)
/-- 2^M 배가 같고 2^(M-1) 배가 0 이 아니다 -/
def mtN (M x y : Nat) : Bool := Nat.beq (2^M * x % 18446744073709551616) (2^M * y % 18446744073709551616) &&
  (Nat.beq M 0 || (!(Nat.beq (2^(M-1) * x % 18446744073709551616) 0) && !(Nat.beq (2^(M-1) * y % 18446744073709551616) 0)))
/-- 앞의 것은 M+1, 끝의 r 개는 M -/
def mtL (M : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | n, x :: l, y :: l' => mtN (bif Nat.ble 1 n then M+1 else M) x y && mtL M (n-1) l l'
  | _, _, _ => false
/-- 32로 나눈 나머지로 돌린다. `ㅊ` 이 0 을 보면 `none`. -/
def st32 (c : Nat) (q : List Nat) : Option (List Nat) :=
  match c with
  | 0 => (match q with | [] => some [] | a :: t => bif Nat.beq a 0 then none else some t)
  | 1 => none
  | 2 => (match q with | a :: b :: t => some (t ++ [(a + b) % 32]) | _ => some q)
  | 3 => (match q with | [] => some [] | a :: t => some (a :: a :: t))
  | _ => some q
def rn32 : List Nat → List Nat → Option (List Nat)
  | [], q => some q
  | c :: l, q => match st32 c q with | none => none | some q' => rn32 l q'
/-- 증명서 확인. L 은 입력들의 목록, c 는 앞에 정해진 글자. -/
def Crt.chk (L : List (List Nat)) (c u v : List Nat) : Crt → Bool
  | .lose a b m k =>
    let x := L.getD a []; let y := L.getD b []; let w := (u ++ Rp m v).take k
    Nat.blt a L.length && Nat.blt b L.length && rnH (u ++ v) [] (c ++ x) && (match rn w [] (c ++ x), rn w [] (c ++ y) with | some s, some t => !(x == y) && s == t | _, _ => false)
  | .dbl a b j h M r =>
    let x := L.getD a []; let y := L.getD b []; let w := u ++ Rp j v
    Nat.blt a L.length && Nat.blt b L.length && rnH (u ++ v) [] (c ++ x) && Nat.ble M 60 && Nat.ble 1 h && (hsL v h == some h) && !(x == y) &&
    (match rn w [] (c ++ x), rn w [] (c ++ y) with
      | some (q, z), some (q', z') => z == z' && (z.all fun a => !(Nat.beq (a % 32) 0)) && Nat.ble (h + r) q.length && q.take h == List.replicate h (q.getD 0 0) && q'.take h == List.replicate h (q'.getD 0 0) && mtL M (q.length - r) q q' &&
          (fl v q.length).all fun x => x.2
      | _, _ => false)
  | .odd a j =>
    let x := L.getD a []
    Nat.blt a L.length && rnH (u ++ v) [] (c ++ x) && Nat.ble 1 j && (match rn u [] (c ++ x) with
      | some (q, _) => Nat.beq (lnL v q.length) q.length && (rn32 (Rp j v) (q.map (· % 32)) == some (q.map (· % 32)))
      | none => false)

/-- 수를 명령열로 -/
def dcdF : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n+1, h, acc => bif Nat.beq h 0 then acc else dcdF n (h / 8) ((h % 8 - 1) :: acc)
def dcd (h : Nat) : List Nat := dcdF 60 h []
/-- 표의 한 줄: u, u ++ v, 증명서 -/
abbrev Row1 := Nat × Nat × Crt
def Row1.ok (L : List (List Nat)) (c : List Nat) (r : Row1) : Bool :=
  let u := dcd r.1; r.2.2.chk L c u ((dcd r.2.1).drop u.length)

section
open Lean Elab Term Meta
/-- 글로 적은 표를 읽는다: 줄마다 `u w l a b m k`, `u w d a b j h M r`, `u w o a j` -/
elab "row_tab% " s:str : term => do
  let lit := mkRawNatLit
  let ty ← elabType (← `(Nat × Nat × Crt))
  let nat := Lean.mkConst ``Nat; let crt := Lean.mkConst ``Crt
  let pr := mkApp2 (Lean.mkConst ``Prod [levelZero, levelZero]) nat crt
  let mut l := mkApp (Lean.mkConst ``List.nil [levelZero]) ty
  for ln in (s.getString.splitOn ";").reverse do
    let w := (ln.splitOn " ").toArray
    if w.size < 4 then continue
    let a := w.map fun x => x.toNat!
    let cr := match w[2]! with
      | "0" => mkApp4 (Lean.mkConst ``Crt.lose) (lit a[3]!) (lit a[4]!) (lit a[5]!) (lit a[6]!)
      | "1" => mkAppN (Lean.mkConst ``Crt.dbl) #[lit a[3]!, lit a[4]!, lit a[5]!, lit a[6]!, lit a[7]!, lit a[8]!]
      | _ => mkApp2 (Lean.mkConst ``Crt.odd) (lit a[3]!) (lit a[4]!)
    let e := mkApp4 (Lean.mkConst ``Prod.mk [levelZero, levelZero]) nat pr (lit a[0]!) (mkApp4 (Lean.mkConst ``Prod.mk [levelZero, levelZero]) nat crt (lit a[1]!) cr)
    l := mkApp3 (Lean.mkConst ``List.cons [levelZero]) ty e l
  return l
end

def eqL (a b : List Nat) : Bool := List.rec (motive := fun _ => List Nat → Bool) (fun b => List.rec true (fun _ _ _ => false) b) (fun x _ ih b => List.rec false (fun y b _ => bif' (Nat.beq x y) (ih b) false) b) a b
/-- 맨 앞의 값들만으로 명령 하나를 한다. 뒤에 붙는 값은 버린다. -/
def lop (c : Nat) (F : List Nat) : Option (List Nat) := match c, F with
  | 0, _ :: t => some t
  | 1, F => some F
  | 2, _ :: _ :: t => some t
  | 3, a :: t => some (a :: a :: t)
  | _+4, F => some F
  | _, _ => none
def lopL : List Nat → List Nat → Option (List Nat)
  | [], F => some F
  | c :: l, F => match lop c F with | none => none | some F' => lopL l F'
def loc (l q : List Nat) (m : Nat) : Bool := Nat.ble m q.length && (match lopL l (q.take m) with | none => false | some F => eqL (F.take m) (q.take m))
inductive Crx where
  | grow (a j m : Nat)
  | odd (a j : Nat)
/-- 증명서 확인. L 은 입력들의 목록, c 는 앞에 정해진 글자. -/
noncomputable def Crx.chk (L : List (List Nat)) (c u v : List Nat) : Crx → Bool
  | .grow a j m =>
    let x := L.getD a []
    Nat.blt a L.length && rnH (u ++ v) [] (c ++ x) && (match rn (u ++ Rp j v) [] (c ++ x) with
      | some (q, z) => (rn v q z).isSome && loc v q m
      | none => false)
  | .odd a j => (Crt.odd a j).chk L c (u ++ v) v
/-- 표의 한 줄: u, u ++ v, 증명서 -/
abbrev Row2 := Nat × Nat × Crx
noncomputable def Row2.ok (L : List (List Nat)) (c : List Nat) (r : Row2) : Bool :=
  let u := dcd r.1; r.2.2.chk L c u ((dcd r.2.1).drop u.length)


/-- u 와 w 의 쌍을 w, u 의 순서로 놓은 나무 -/
inductive Tr where
  | n
  | c (u w : Nat) (a b : Tr)
noncomputable def Tr.has (t : Tr) (u w : Nat) : Bool :=
  Tr.rec (motive := fun _ => Bool) false (fun u' w' _ _ a b => bif' (Nat.beq w w') (bif' (Nat.beq u u') true (bif' (Nat.ble u u') a b)) (bif' (Nat.ble w w') a b)) t
def Tr.list : Tr → List (Nat × Nat)
  | .n => []
  | .c u w a b => a.list ++ (u, w) :: b.list

section
open Lean Elab Term Meta
def readNums (s : String) : List Nat := (s.splitOn " ").filterMap String.toNat?
/-- 정렬된 `u w` 목록에서 나무를 만든다 -/
partial def mkTr (a : Array (Nat × Nat)) (i j : Nat) : Expr :=
  if i ≥ j then Lean.mkConst ``Tr.n else
    let m := (i + j) / 2
    mkApp4 (Lean.mkConst ``Tr.c) (mkRawNatLit a[m]!.1) (mkRawNatLit a[m]!.2) (mkTr a i m) (mkTr a (m+1) j)
elab "tree_tab% " s:str : term => do
  let a := ((s.getString.splitOn ";").filterMap fun ln => match readNums ln with | [u, w] => some (u, w) | _ => none).toArray
  return mkTr a 0 a.size
end

end
end Aheui
