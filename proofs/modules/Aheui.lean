/-
  아희(rpaheui 1.2.5) 의미론과 BOJ 2750 「수 정렬하기」의 명세.
  외부 라이브러리 없이 Lean 4 core 만 사용한다.
-/
namespace Aheui

/-! ## 명령 -/

inductive Op where
  | nop | halt
  | add | mul | sub | div | mod | cmp
  | br | pop | printNum | printChr
  | push (n : Nat) | readNum | readChr
  | dup | swap | sel (i : Nat) | mov (i : Nat)
  deriving DecidableEq, Repr

/-- ㅂ 이 넣는 상수 = 받침의 획수 (받침 번호 순서) -/
def strokes : List Nat :=
  [0,2,4,4,2,5,5,3,5,7,9,9,7,9,9,8,4,4,6,2,4,1,3,4,3,4,4,3]

def isHangul (c : Char) : Bool := 0xAC00 ≤ c.toNat && c.toNat ≤ 0xD7A3

/-- 초성 번호 l, 종성 번호 t → 명령 -/
def opLT (l t : Nat) : Op :=
    match l with
    | 2 => .div | 3 => .add | 4 => .mul | 5 => .mod
    | 6 => if t = 21 then .printNum else if t = 27 then .printChr else .pop
    | 7 => if t = 21 then .readNum else if t = 27 then .readChr else .push (strokes.getD t 0)
    | 8 => .dup | 9 => .sel t | 10 => .mov t
    | 12 => .cmp | 14 => .br | 16 => .sub | 17 => .swap | 18 => .halt
    | _ => .nop

def opOf (ch : Char) : Op :=
  if isHangul ch then opLT ((ch.toNat - 0xAC00) / 588) ((ch.toNat - 0xAC00) % 28) else .nop

inductive Dir where | right | down | left | up
  deriving DecidableEq, Repr

def Dir.rev : Dir → Dir
  | .right => .left | .left => .right | .up => .down | .down => .up

/-- 중성 번호 → 새 방향과 걸음 수 -/
def turnV (v : Nat) (d : Dir) (s : Nat) : Dir × Nat :=
    match v with
    | 0 => (.right, 1) | 2 => (.right, 2)
    | 4 => (.left, 1)  | 6 => (.left, 2)
    | 8 => (.up, 1)    | 12 => (.up, 2)
    | 13 => (.down, 1) | 17 => (.down, 2)
    | 18 => (match d with | .up => .down | .down => .up | x => x, s)      -- ㅡ
    | 19 => (d.rev, s)                                                     -- ㅢ
    | 20 => (match d with | .left => .right | .right => .left | x => x, s) -- ㅣ
    | _ => (d, s)

/-- 글자 → 새 방향과 걸음 수. 한글이 아니면 그대로 지나간다. -/
def turn (ch : Char) (d : Dir) (s : Nat) : Dir × Nat :=
  if isHangul ch then turnV ((ch.toNat - 0xAC00) / 28 % 21) d s else (d, s)

/-! ## 코드 공간 -/

/-- 원시 코드를 줄 단위로 나눈다. -/
def rows : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '\n' then [] :: rows cs
    else match rows cs with
      | [] => [[c]]
      | l :: ls => (c :: l) :: ls

structure Ctl where
  r : Nat
  c : Nat
  d : Dir
  s : Nat

def start : Ctl := ⟨0, 0, .down, 1⟩

def cellAt (g : List (List Char)) (r c : Nat) : Option Char :=
  match g[r]? with
  | none => none
  | some l => l[c]?

/-- rpaheui 의 `advance_position` -/
def advance (g : List (List Char)) (r c : Nat) (d : Dir) (s : Nat) : Nat × Nat :=
  let mc := g.foldl (fun m l => max m l.length) 0
  match d with
  | .right => (r, if mc < c + s then 0 else c + s)
  | .left  => (r, if c < s then (g.getD r []).length - 1 else c - s)
  | .down  => (if g.length ≤ r + s then g.findIdx (fun l => decide (c < l.length)) else r + s, c)
  | .up    => (if r < s then g.length - 1 - g.reverse.findIdx (fun l => decide (c < l.length)) else r - s, c)

def fetch (g : List (List Char)) (k : Ctl) : Op :=
  match cellAt g k.r k.c with
  | none => .nop
  | some ch => opOf ch

/-- 명령을 마친 뒤의 이동. `fwd = false` 이면 반대 방향으로 간다. -/
def next (g : List (List Char)) (k : Ctl) (fwd : Bool) : Ctl :=
  let (d, s) := match cellAt g k.r k.c with
    | none => (k.d, k.s)
    | some ch => turn ch k.d k.s
  let d := if fwd then d else d.rev
  let (r, c) := advance g k.r k.c d s
  ⟨r, c, d, s⟩

/-! ## 저장 공간 -/

/-- 21 = ㅇ(큐), 27 = ㅎ(통로), 나머지는 스택. 리스트의 머리가 다음에 꺼낼 값이다. -/
structure Mem where
  sel : Nat
  sto : Nat → List Int
  last : Int          -- 통로에 마지막으로 넣은 값
  inp : List Char

def Mem.set (m : Mem) (i : Nat) (l : List Int) : Mem :=
  { m with sto := fun j => if j = i then l else m.sto j }

/-- 저장 공간 i 에 v 를 넣은 결과 리스트 -/
def ins (i : Nat) (v : Int) (l : List Int) : List Int :=
  if i = 21 then l ++ [v] else v :: l

def Mem.push (m : Mem) (i : Nat) (v : Int) : Mem :=
  { m.set i (ins i v (m.sto i)) with last := if i = 27 then v else m.last }

/-! ## 입출력 -/

def digit (k : Nat) : Char :=
  match k with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

def showNatAux : Nat → Nat → List Char
  | 0, n => [digit (n % 10)]
  | f+1, n => if n < 10 then [digit n] else showNatAux f (n / 10) ++ [digit (n % 10)]

def showNat (n : Nat) : List Char := showNatAux n n

def showInt : Int → List Char
  | .ofNat n => showNat n
  | .negSucc n => '-' :: showNat (n + 1)

def chr (v : Int) : Char :=
  if 0 ≤ v ∧ v.toNat.isValidChar then Char.ofNat v.toNat else '\uFFFD'

def takeDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if c.isDigit then let (a, b) := takeDigits cs; (c :: a, b) else ([], c :: cs)

def digitsVal (l : List Char) : Nat := l.foldl (fun a c => 10 * a + (c.toNat - 48)) 0

def skipWs : List Char → List Char
  | [] => []
  | c :: cs => if c = ' ' ∨ c = '\t' ∨ c = '\n' then cs else c :: cs

/-- 정수 하나를 읽는다. 숫자가 없으면 실패(런타임 오류). -/
def parseNum (inp : List Char) : Option (Int × List Char) :=
  let (neg, r) := match inp with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (ds, rest) := takeDigits r
  if ds = [] then none
  else some (if neg then - (digitsVal ds : Int) else (digitsVal ds : Int), skipWs rest)

/-! ## 명령의 실행 -/

inductive Eff where
  | halt
  | stuck                                  -- 런타임 오류
  | ok (fwd : Bool) (out : List Char) (m : Mem)

/-- 이항 연산: 먼저 꺼낸 값이 a, 나중에 꺼낸 값이 b 이면 `f b a` -/
def bin (f : Int → Int → Option Int) (m : Mem) : Eff :=
  match m.sto m.sel with
  | a :: b :: l =>
    match f b a with
    | none => .stuck
    | some v => .ok true [] (m.set m.sel (ins m.sel v l))
  | _ => .ok false [] m

/-- `w` 는 산술 결과를 정규화하는 함수: `id` 이면 무한 정밀도, 64비트 랩어라운드도 표현 가능하다. -/
def exec (w : Int → Int) (o : Op) (m : Mem) : Eff :=
  match o with
  | .nop => .ok true [] m
  | .halt => .halt
  | .add => bin (fun b a => some (w (b + a))) m
  | .mul => bin (fun b a => some (w (b * a))) m
  | .sub => bin (fun b a => some (w (b - a))) m
  | .div => bin (fun b a => if a = 0 then none else some (w (b.fdiv a))) m
  | .mod => bin (fun b a => if a = 0 then none else some (w (b.fmod a))) m
  | .cmp => bin (fun b a => some (if a ≤ b then 1 else 0)) m
  | .br => match m.sto m.sel with
    | [] => .ok false [] m
    | a :: l => .ok (decide (a ≠ 0)) [] (m.set m.sel l)
  | .pop => match m.sto m.sel with
    | [] => .ok false [] m
    | _ :: l => .ok true [] (m.set m.sel l)
  | .printNum => match m.sto m.sel with
    | [] => .ok false [] m
    | a :: l => .ok true (showInt a) (m.set m.sel l)
  | .printChr => match m.sto m.sel with
    | [] => .ok false [] m
    | a :: l => .ok true [chr a] (m.set m.sel l)
  | .push n => .ok true [] (m.push m.sel (n : Int))
  | .readNum => match parseNum m.inp with
    | none => .stuck
    | some (v, r) => .ok true [] ({ m with inp := r }.push m.sel v)
  | .readChr => match m.inp with
    | [] => .ok true [] (m.push m.sel (-1))
    | c :: r => .ok true [] ({ m with inp := r }.push m.sel (c.toNat : Int))
  | .dup => match m.sto m.sel with
    | [] => .ok false [] m
    | a :: l => .ok true [] (m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l))
  | .swap => match m.sto m.sel with
    | a :: b :: l => .ok true [] (m.set m.sel (b :: a :: l))
    | _ => .ok false [] m
  | .sel i => .ok true [] { m with sel := i }
  | .mov i => match m.sto m.sel with
    | [] => .ok false [] m
    | a :: l => .ok true [] ((m.set m.sel l).push i a)

/-- n 걸음 안에 ㅎ 으로 정상 종료하면 그때까지의 출력 -/
def eval (w : Int → Int) (g : List (List Char)) : Nat → Ctl → Mem → Option (List Char)
  | 0, _, _ => none
  | n+1, k, m =>
    match exec w (fetch g k) m with
    | .halt => some []
    | .stuck => none
    | .ok fwd out m' => (eval w g n (next g k fwd) m').map (out ++ ·)

/-! ## 문제 명세 -/

def text (ys : List Int) : List Char := ys.flatMap (fun y => showInt y ++ ['\n'])

def inputText (xs : List Int) : List Char := showNat xs.length ++ '\n' :: text xs

def insertSorted (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sort : List Int → List Int
  | [] => []
  | x :: xs => insertSorted x (sort xs)

def Valid (xs : List Int) : Prop :=
  1 ≤ xs.length ∧ xs.length ≤ 1000 ∧ (∀ x ∈ xs, -1000 ≤ x ∧ x ≤ 1000) ∧ xs.Nodup

def mem0 (xs : List Int) : Mem := ⟨0, fun _ => [], 0, inputText xs⟩

/-- 출력이 정답: 수마다 줄바꿈(10). 맨 끝 줄바꿈은 없어도 인정한다. -/
def Accept (xs : List Int) (out : List Char) : Prop :=
  out = text (sort xs) ∨ out ++ ['\n'] = text (sort xs)

/-- `src` 가 BOJ 2750 을 푼다. 시간 제한과 종료 코드는 (하한을 더 강하게 하려고) 따지지 않는다. -/
def Solves (w : Int → Int) (src : List Char) : Prop :=
  ∀ xs, Valid xs → ∃ n out, eval w (rows src) n start (mem0 xs) = some out ∧ Accept xs out

/-- 한글 글자 수 -/
def hangulCount (src : List Char) : Nat := (src.filter isHangul).length

/-- `src` 에 명령 `o` 를 가진 글자가 있다. -/
def Uses (src : List Char) (o : Op) : Prop := ∃ c ∈ src, opOf c = o

end Aheui
