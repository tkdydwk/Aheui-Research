import FlyFn
import Lean
/-! # 비행의 표를 만드는 프로그램
  `fly_tab% m c` 는 방향이 정해진 칸의 집합이 m 일 때 칸 c 에서 떠나는 비행의 표를 만들어 수로 적어 넣는다.
  이 프로그램이 옳은지는 믿지 않아도 된다. 표가 빠짐없는지는 `covers` 로 커널이 확인한다. -/
namespace Aheui.Gen
open Lean Elab Term Meta

/-- 칸 c 가 E 에 있는 모든 모양 -/
partial def shapes (c : Nat) : Array Shape := Id.run do
  let rec go (av l : List Nat) (r : Array Shape) : Array Shape := Id.run do
    let mut r := r
    for i in [0 : l.length + 1] do
      if (l.take i).contains c then
        for a in [true, false] do for b in [true, false] do r := r.push ⟨l.take i, l.drop i, a, b⟩
    for x in av do r := go (av.erase x) (x :: l) r
    return r
  go [0, 1, 2, 3, 4] [] #[]

structure Out where
  seen : Std.HashSet (List Nat) := {}
  keys : Array (List Nat) := #[]

/-- 비행 하나 = 줄마다 갈 곳(줄·칸·방향을 한 수로)의 정렬된 목록. 100000 부터는 통과(칸), 100010 부터는 반사, 100020 부터는 지남. -/
partial def walk (S : Shape) (m c : Nat) (w : Bool) (todo seen : List Nat) (P Q : List Nat) (tr : List Nat) (o : Out) : Out :=
  let mv := fun d x => S.mv (!m.testBit 4) w d x
  let put := fun (row : Nat) (d : Bool) (x : Nat) (todo tr : List Nat) =>
    match mv d x with
    | none => (todo, tr)
    | some (y, δ) =>
      let v := 2 * y + (if δ || m.testBit y then 1 else 0)
      (if m.testBit y then todo else v :: todo, (row * 16 + v) :: tr)
  match todo with
  | [] =>
    let vis := (tr.map fun t => t % 16 / 2) ++ [c]
    let key := (tr ++ P.map (100000 + ·) ++ Q.map (100010 + ·) ++ vis.eraseDups.map (100020 + ·)).mergeSort
    if o.seen.contains key then o else ⟨o.seen.insert key, o.keys.push key⟩
  | st :: todo =>
    if st == 1000 then
      let (todo, tr) := put 21 true c todo tr
      let (todo, tr) := put 20 false c todo tr
      walk S m c w todo seen P Q tr o
    else if seen.contains st then walk S m c w todo seen P Q tr o else
      let x := st / 2; let δ := st % 2 == 1; let r := 4 * x + (if δ then 0 else 2)
      let go := fun (u : Bool) (P Q : List Nat) (o : Out) =>
        let (todo, tr) := put (r + 1) (δ ^^ u) x todo tr
        let (todo, tr) := put r (!(δ ^^ u)) x todo tr
        walk S m c w todo (st :: seen) P Q tr o
      if P.contains x then go false P Q o else if Q.contains x then go true P Q o else go true P (x :: Q) (go false (x :: P) Q o)

def flights (m c : Nat) : Array (List Nat) := Id.run do
  let mut o : Out := {}
  for S in shapes c do for w in (if m.testBit 4 then [false] else [false, true]) do
    o := walk S m c w [if m.testBit c then 1000 else 2 * c + 1] [] [] [] [] o
  return o.keys

def table (m c : Nat) : Tab := Id.run do
  let ks := flights m c
  let mut a : Array Nat := Array.replicate 352 0
  let mut e : Array Nat := Array.replicate 30 0
  for i in [0 : ks.size] do for t in ks[i]! do
    if t < 100000 then a := a.modify t (· ||| 1 <<< i) else e := e.modify (t - 100000) (· ||| 1 <<< i)
  let row := fun r => (List.range 5).foldr (fun t tl => let f := a[16 * r + 2 * t + 1]!; let b := a[16 * r + 2 * t]!; if f ||| b == 0 then tl else .c t (f ||| b) f b tl) Row.n
  let g := fun k => (List.range 5).map fun x => e[k + x]!
  return ⟨(1 <<< ks.size - 1), (List.range 22).map row, g 0, g 10, g 20⟩

/-- 떠나는 칸 c 의 모양의 표. 똑같이 움직이는 모양은 한 번호로 묶는다. -/
def shTable (c : Nat) : ShTab := Id.run do
  let key := fun (S : Shape) => ((List.range 5).flatMap fun x => [ocode (S.nxt true x), ocode (S.nxt false x)]) ++ (List.range 5).map fun x => if (S.E ++ S.O).contains x then 1 else 0
  let mut seen : Std.HashSet (List Nat) := {}
  let mut a : Array (Array Nat) := Array.replicate 15 (Array.replicate 6 0)
  let mut n := 0
  for S in shapes c do
    let k := key S
    unless seen.contains k do
      seen := seen.insert k
      let mut i := 0
      for t in k do a := a.modify i (·.modify t (· ||| 1 <<< n)); i := i + 1
      n := n + 1
  let mv := fun (r : Array Nat) => (List.range 6).foldr (fun t tl => if r[t]! == 0 then tl else .c t r[t]! tl) Mv.n
  return ⟨(1 <<< n - 1), (List.range 10).map fun i => mv a[i]!, (List.range 5).map fun x => a[10 + x]![1]!⟩

/-- 번호를 64 부터 쓰고 아래 64비트는 모두 채운다 -/
def up (X : Nat) : Expr := mkRawNatLit (X <<< 64 ||| (2^64 - 1))

def rowE : Row → Expr
  | .n => mkConst ``Row.n
  | .c t s a b tl => mkAppN (mkConst ``Row.c) #[mkRawNatLit t, up s, up a, up b, rowE tl]
def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkAppN (mkConst ``List.cons [levelZero]) #[ty, a, r]) (mkApp (mkConst ``List.nil [levelZero]) ty)
def mvE : Mv → Expr
  | .n => mkConst ``Mv.n
  | .c t z tl => mkAppN (mkConst ``Mv.c) #[mkRawNatLit t, up z, mvE tl]
def shE (Z : ShTab) : Expr :=
  mkAppN (mkConst ``ShTab.mk) #[up Z.full, listE (mkConst ``Mv) (Z.mv.map mvE), listE (mkConst ``Nat) (Z.on.map up)]
def tabE (T : Tab) : Expr :=
  let ns := fun l => listE (mkConst ``Nat) (l.map up)
  mkAppN (mkConst ``Tab.mk) #[up T.full, listE (mkConst ``Row) (T.rows.map rowE), ns T.pass, ns T.bnc, ns T.vis]

elab "fly_tab% " m:num c:num : term => return tabE (table m.getNat c.getNat)

elab "shape_tab% " c:num : term => return shE (shTable c.getNat)

end Aheui.Gen
