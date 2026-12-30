import Bits
import Lean
/-! # 줄의 모양과 그 표를 만드는 함수
  여기에는 정의만 있다. 뜻과 증명은 `Flight`, `Rail`, `Rails` 에 있다. 그래서 증명을 고쳐도 표를 다시 확인할 필요가 없다. -/
namespace Aheui

structure Shape where
  E : List Nat
  O : List Nat
  pf : Bool
  pb : Bool
/-- 목록에서 x 바로 뒤의 것 -/
def aft (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: t => if y = x then t.head? else aft x t
/-- 다음에 만나는 글자. 넘은 뒤에는 `E` 나 `O` 의 처음부터 본다. -/
def Shape.nxt (S : Shape) (f : Bool) (x : Nat) : Option Nat :=
  let E := if f then S.E else S.E.reverse
  let O := if f then S.O else S.O.reverse
  let p := if f then S.pf else S.pb
  if x ∈ E then (aft x E).or (if p then E.head? else O.head?) else (aft x O).or (if p then E.head? else O.head?)
/-- 줄 하나: 앞에서부터 글자의 번호와 홀짝, 앞으로 넘어 닿는 자리와 뒤로 넘어 닿는 자리의 홀짝 -/
structure Rail where
  l : List (Nat × Bool)
  lo : Bool
  hi : Bool
/-- 글자 x 의 홀짝 -/
def parOf (x : Nat) : List (Nat × Bool) → Bool
  | [] => false
  | a :: t => if a.1 = x then a.2 else parOf x t
/-- x 에서 걸음 크기 s (참이면 두 칸) 로 떠날 때의 모양 -/
def Rail.shape (J : Rail) (s : Bool) (x : Nat) : Shape :=
  if s then ⟨(J.l.filter fun a => a.2 == parOf x J.l).map Prod.fst, (J.l.filter fun a => !(a.2 == parOf x J.l)).map Prod.fst, J.lo == parOf x J.l, J.hi == parOf x J.l⟩
  else ⟨J.l.map Prod.fst, [], true, true⟩
def Rail.nxt (J : Rail) (s f : Bool) (x : Nat) : Option Nat := (J.shape s x).nxt f x
/-- av 에서 겹치지 않게 n 개까지 늘어놓는 모든 방법 -/
def arrs : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, av => [] :: av.flatMap fun x => (arrs n (av.erase x)).map (x :: ·)
def pars : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (pars n).flatMap fun p => [false :: p, true :: p]
/-- 첫 글자의 홀짝을 거짓으로 맞춘 모든 줄 -/
def railsOf (a : List Nat) : List Rail := match a with
  | [] => []
  | _ :: t => (pars t.length).flatMap fun p => [⟨a.zip (false :: p), false, false⟩, ⟨a.zip (false :: p), false, true⟩, ⟨a.zip (false :: p), true, false⟩, ⟨a.zip (false :: p), true, true⟩]
def rails : List Rail := (arrs 5 [0, 1, 2, 3, 4]).flatMap railsOf
/-- 줄에 놓인 칸 x 의 다음 칸들이 표에 있는가 -/
def nxtOk (T : List Nat) (J : Rail) (i : Nat) (x : Nat) : Bool :=
  [(false, false, 0), (false, true, 1), (true, false, 2), (true, true, 3)].all fun a => match J.nxt a.1 a.2.1 x with
    | none => true
    | some y => (T.getD (25 * a.2.2 + 5 * x + y) 0).testBit i
def railOk (T N H : List Nat) (J : Rail) (i : Nat) : Bool :=
  let ns := J.l.map Prod.fst
  ns.all (fun x => nxtOk T J i x && (H.getD x 0).testBit i) && [0, 1, 2, 3, 4].all fun y => ns.contains y || (N.getD y 0).testBit i
def allOk (T N H : List Nat) : List Rail → Nat → Bool
  | [], _ => true
  | J :: l, i => railOk T N H J i && allOk T N H l (i+1)

open Lean Elab Term Meta in
/-- 표를 만들어 수로 적어 넣는다 -/
elab "rail_tab% " k:num : term => do
  let rs := rails.toArray
  let bits := fun (p : Rail → Bool) => Id.run do
    let mut a : Nat := 0
    let mut chunk : Nat := 0
    let mut parts : Array Nat := #[]
    for h : i in [0 : rs.size] do
      if p rs[i] then chunk := chunk ||| (1 <<< (i % 512))
      if i % 512 == 511 then parts := parts.push chunk; chunk := 0
    parts := parts.push chunk
    for c in parts.reverse do a := (a <<< 512) ||| c
    return salt (a <<< 64)
  let mut r : List Nat := []
  if k.getNat == 0 then
    for s in [false, true] do for f in [false, true] do for x in [0:5] do for y in [0:5] do
      r := bits (fun J => J.nxt s f x == some y && (J.l.map Prod.fst).contains x) :: r
  else if k.getNat == 1 then
    for y in [0:5] do r := bits (fun J => !(J.l.map Prod.fst).contains y) :: r
  else for y in [0:5] do r := bits (fun J => (J.l.map Prod.fst).contains y) :: r
  return toExpr r.reverse

end Aheui
