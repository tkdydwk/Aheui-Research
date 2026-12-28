import Table
/-! # `타` 의 탐색 함수
  빈 큐로 `밯` 에 온 순간부터, 가능한 모든 비행을 비트로 들고 명령을 하나씩 따라간다. 커널이 빨리 계산하도록 큐를 수 하나에 담는다.
  큐의 원소는 20비트이다. 상수 c 는 2c (mod 2^20), 자유 글자는 2·번호 + 1. 자유 글자의 부호와 더해진 상수는 기억하지 않는다. -/
namespace Aheui
noncomputable section

macro "nif " b:term:max t:term:max f:term:max : term => `(Bool.rec (motive := fun _ => Nat) $f $t $b)
def odd (a : Nat) : Bool := Nat.beq (Nat.mod a 2) 1
def z (a : Nat) : Bool := Nat.beq a 0
def cut (q : Nat) : Nat := Nat.mod q 1048576
def shr (q i : Nat) : Nat := Nat.shiftRight q (Nat.mul 20 i)
/-- 큐의 i 번째 -/
def el (q i : Nat) : Nat := cut (shr q i)
/-- 길이 n 인 큐의 끝에 v 를 붙인다 -/
def snoc (q n v : Nat) : Nat := Nat.add q (Nat.shiftLeft v (Nat.mul 20 n))

/-- i 번째로 읽는 글자: 수의 개수(`8`), 줄바꿈, 그 뒤로 숫자 셋과 줄바꿈이 되풀이된다 -/
def rdc (i : Nat) : Nat :=
  nif (z i) 112 (nif (Nat.beq (Nat.mod i 4) 1) 20 (Nat.add (Nat.mul 2 i) 1))

/-- 지나온 자리: 칸과 비행과 방향, 읽은 수, 맨 앞이 바뀐 횟수, 맨 앞의 사본 수, 큐(끝에 1 을 붙여 길이도 담는다) -/
inductive Past where | mk (key rd ep m q : Nat)

/-- 맨 앞이 자유 글자이고 사본 m 벌 뒤가 다른 자유 글자 -/
def front2 (q m : Nat) : Bool := frc (cut q) fun a => bif' (odd a) (frc (el q m) fun b => bif' (odd b) (bif' (Nat.beq a b) false true) false) false
/-- 끝의 셋이 서로 다른 자유 글자 -/
def last3 (q n : Nat) : Bool :=
  bif' (Nat.ble 3 n) (frc (shr q (Nat.sub n 3)) fun t => bif' (odd t) (frc (el t 1) fun b => bif' (odd b) (frc (shr t 2) fun d => bif' (odd d)
    (bif' (Nat.beq (cut t) b) false (bif' (Nat.beq b d) false true)) false) false) false) false

/-- 명령을 마친 뒤. 틀린 것이 드러났으면 끝난다. -/
def post (k : Nat → Nat → Nat → Nat → Nat → Bool → Bool) (q n m rd ep : Nat) (f : Bool) : Bool :=
  frc q fun q => frc n fun n => frc m fun m => bif' (front2 q m) true (bif' (last3 q n) true (frc rd fun rd => frc ep fun ep => k q n m rd ep f))
/-- 맨 앞이 바뀌었다: 큐가 모두 0 이면 길이가 곧 사본 수이다 -/
def fresh (k : Nat → Nat → Nat → Nat → Nat → Bool → Bool) (q n rd ep : Nat) (f : Bool) : Bool :=
  frc q fun q => post k q n (nif (z q) n 1) rd (Nat.succ ep) f

/-- 상수 b - a -/
def mns (a b : Nat) : Nat := Nat.mod (Nat.sub (Nat.add b 1048576) a) 1048576
/-- 상수의 크기가 4096 이하인가 -/
def tiny (v : Nat) : Bool := Nat.ble (Nat.mod (Nat.add v 8192) 1048576) 16384

/-- 서로 다른 두 상수의 차를 뒤로 보낸다. 너무 크면 거짓. -/
def takc (tiny : Nat → Bool) (k : Nat → Nat → Nat → Nat → Nat → Bool → Bool) (r n' a b rd ep : Nat) : Bool :=
  frc (mns a b) fun v => bif' (tiny v) (fresh k (snoc r (Nat.pred n') v) n' rd ep true) false

/-- 타: 맨 앞의 두 원소를 빼서 뒤로 보낸다 -/
def tak (k : Nat → Nat → Nat → Nat → Nat → Bool → Bool) (q n m rd ep : Nat) : Bool :=
  bif' (Nat.ble n 1) (post k q n m rd (Nat.succ ep) false)
    (frc (cut q) fun a => frc (el q 1) fun b => frc (shr q 2) fun r => frc (Nat.pred n) fun n' =>
      bif' (odd a)
        (bif' (odd b)
          (bif' (bif' (Nat.beq a b) (bif' (Nat.ble 3 n) (Nat.beq (cut r) a) false) false)
            (bif' (Nat.ble 3 m) (post k r n' (Nat.sub m 2) rd ep true) (fresh k r n' rd ep true)) true)
          (fresh k (snoc r (Nat.pred n') a) n' rd ep true))
        (bif' (odd b) (fresh k (snoc r (Nat.pred n') b) n' rd ep true)
          (bif' (z q) (post k 0 n' (Nat.pred m) rd ep true)
            (bif' (Nat.ble 3 m) (post k r n' (Nat.sub m 2) rd ep true)
              (takc tiny k r n' a b rd ep)))))

/-- 명령 c 하나. 글자를 잃거나 큐가 비면 참으로 끝난다. -/
def oper (k : Nat → Nat → Nat → Nat → Nat → Bool → Bool) (q n m rd ep : Nat) (c : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool)
    (bif' (Nat.ble n 1) true (frc (cut q) fun a => frc (shr q 1) fun r =>                         -- ㅊ
      bif' (bif' (odd a) (bif' (Nat.beq (cut r) a) false true) false) true
        (bif' (Nat.ble 2 m) (post k r (Nat.pred n) (Nat.pred m) rd ep (bif' (z a) false true)) (fresh k r (Nat.pred n) rd ep (bif' (z a) false true)))))
    (fun c _ => Nat.rec (motive := fun _ => Bool)
      (bif' (Nat.ble rd 19) (bif' (z q) (post k (snoc q n (rdc rd)) (Nat.succ n) 1 (Nat.succ rd) (Nat.succ ep) true)      -- 밯
        (post k (snoc q n (rdc rd)) (Nat.succ n) m (Nat.succ rd) ep true)) false)
      (fun c _ => Nat.rec (motive := fun _ => Bool)
        (tak k q n m rd ep)                                                                         -- 타
        (fun c _ => Nat.rec (motive := fun _ => Bool)
          (post k (Nat.add (Nat.shiftLeft q 20) (cut q)) (Nat.succ n) (Nat.succ m) rd ep true)       -- ㅃ
          (fun _ _ => k q n m rd ep true) c) c) c) c                                                  -- 상

/-- 전에 지난 자리와 견주어 갇혔으면 참이다. 읽은 수도 맨 앞도 다른 자리에 이르면 더 보지 않는다. -/
def trap (key rd ep m q : Nat) (k : Bool) (l : List Past) : Bool :=
  List.rec (motive := fun _ => Bool) k (fun p _ ih => Past.rec (motive := fun _ => Bool) (fun key' rd' ep' m' q' =>
    bif' (Nat.beq ep' ep)
      (bif' (Nat.beq key' key) (bif' (Nat.ble m' m) true (bif' (bif' (Nat.beq q' q) (Nat.beq rd' rd) false) true ih)) ih)
      (bif' (Nat.beq rd' rd) (bif' (bif' (Nat.beq key' key) (Nat.beq q' q) false) true ih) k)) p) l

/-- 집합 X 의 모든 비행이 가지는 성질의 칸들 -/
def every (X : Nat) (l : List Nat) (k : Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun _ r => k r) (fun s _ ih w r => bif' (Nat.beq (Nat.land X s) X) (frc (Nat.add r w) (ih (Nat.mul w 2))) (ih (Nat.mul w 2) r)) l 1 0
/-- 두 칸을 함께 지나는데 어느 칸에서 하나는 통과하고 하나는 되돌린다. 한 비행의 성질은 통과 + 32 반사 + 1024 지남. -/
def clash1 (u v : Nat) : Bool :=
  bif' (z (Nat.lor (Nat.land (Nat.mod u 32) (Nat.mod (Nat.div v 32) 32)) (Nat.land (Nat.mod v 32) (Nat.mod (Nat.div u 32) 32)))) false
    (frc (Nat.land (Nat.div u 1024) (Nat.div v 1024)) fun w => bif' (z (Nat.land w (Nat.pred w))) false true)
def clash (l : List Nat) (e v : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun u _ ih i => bif' (Nat.beq i e) (ih (Nat.succ i)) (bif' (clash1 u v) true (ih (Nat.succ i)))) l 0

/-- 한 비행의 성질을 수 하나로: 통과 + 32 반사 + 1024 지남 -/
def tri (P Q V : Nat) : Nat := Nat.add (Nat.mod P 32) (Nat.add (Nat.mul 32 (Nat.mod Q 32)) (Nat.mul 1024 (Nat.mod V 32)))

/-- e 번째를 v 로 바꾼 목록을 넘긴다 -/
def setK (l : List Nat) : Nat → Nat → (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → Nat → (List Nat → Bool) → Bool) (fun _ _ k => k [])
    (fun a t ih e v k => Nat.rec (motive := fun _ => Bool) (k (v :: t)) (fun j _ => ih j v fun t' => k (a :: t')) e) l

/-- 재귀 호출: 자리 2·칸 + 방향, 비행이 떠난 칸 e (5 는 처음, 6 은 정해진 칸 위), 비행의 명령열 fw, 큐 …, 비행마다 남은 집합 al 과 그 성질 pq -/
abbrev Go := (st e fw q n m rd ep : Nat) → List Past → (al pq dad : List Nat) → Bool

/-- ㅃ 타 ㅃ 를 지나 t 로 간 다른 비행이 있는가 -/
def dads (dad : List Nat) (e t : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun d _ ih i =>
    bif' (bif' (z d) true (bif' (Nat.beq i e) true (Nat.beq d (Nat.succ t)))) (ih (Nat.succ i)) true) dad 0

/-- 비행 집합이 정해진 뒤 칸 t 로 간다. fw 는 t 까지의 명령열이다 (723 = ㅃ 타 ㅃ). -/
def land' (m0 : Nat) (go : Go) (e fw t : Nat) (δ : Bool) (q n m rd ep : Nat) (past : List Past) (al pq dad : List Nat) : Bool :=
  frc (Bool.rec (Nat.mul 2 t) (Nat.succ (Nat.mul 2 t)) δ) fun st =>
  bif' (m0.testBit t)
    (bif' (bif' (Nat.beq (Nat.div fw 8) 723) (bif' (Nat.beq t e) false true) false)
      (bif' (dads dad e t) true (frc (Nat.succ t) fun t1 => setK dad e t1 fun dad => go st 6 0 q n m rd ep past al pq dad))
      (go st 6 0 q n m rd ep past al pq dad))
    (go st e fw q n m rd ep past al pq dad)
/-- 비행 집합이 줄었으면 다른 비행과 어긋나는지 본다. f 가 거짓인 걸음이 있으면 명령열은 더 보지 않는다 (2). -/
def leg (m0 : Nat) (go : Go) (T : Tab) (e fw old : Nat) (f : Bool) (q n m rd ep : Nat) (past : List Past) (al pq dad : List Nat) (t : Nat) (δ : Bool) (X : Nat) : Bool :=
  frc X fun X => bif' (emp X) true
    (frc (Bool.rec 2 (Nat.add (Nat.mul 8 fw) t) f) fun fw =>
      bif' (Nat.beq X old) (land' m0 go e fw t δ q n m rd ep past al pq dad)
        (frc (salt X) fun X => every X T.pass fun P => every X T.bnc fun Q => every X T.vis fun V => frc (tri P Q V) fun v =>
          bif' (clash pq e v) true (setK al e X fun al => setK pq e v fun pq => land' m0 go e fw t δ q n m rd ep past al pq dad)))
/-- 표의 한 줄에서 갈 수 있는 곳마다 -/
def each (g : Nat → Bool → Nat → Bool) (X : Nat) (r : Row) : Bool :=
  Row.rec (motive := fun _ => Bool) true (fun t _ a b _ ih => bif' (g t true (Nat.land X a)) (bif' (g t false (Nat.land X b)) ih false) false) r

/-- 다음 칸을 찾는다 -/
def fly (m0 : Nat) (tb : List Tab) (go : Go) (st e fw : Nat) (past : List Past) (al pq dad : List Nat) (q n m rd ep : Nat) (f : Bool) : Bool :=
  frc (Nat.div st 2) fun c =>
  bif' (Nat.beq e 6)
    (frc (nth 0 al c) fun old => each (leg m0 go (nth noTab tb c) c 1 old f q n m rd ep past al pq dad) old ((nth noTab tb c).row0 f))
    (frc (nth 0 al e) fun old => each (leg m0 go (nth noTab tb e) e fw old f q n m rd ep past al pq dad) old ((nth noTab tb e).row c (odd st) f))

def node (m0 : Nat) (tb : List Tab) (go : Go) : Go := fun st e fw q n m rd ep past al pq dad =>
  frc (Nat.add (Nat.mul 16 e) st) fun key => frc (snoc q n 1) fun q1 =>
    trap key rd ep m q1 (oper (fly m0 tb go st e fw (.mk key rd ep m q1 :: past) al pq dad) q n m rd ep (Nat.div st 2)) past
/-- 탐색. 걸음이 fuel 을 넘으면 거짓. -/
def walk (m0 : Nat) (tb : List Tab) (fuel : Nat) : Go :=
  Nat.rec (motive := fun _ => Go) (fun _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ go => node m0 tb go) fuel
/-- 탐색의 한 조각: 처음 몇 걸음은 path 가 정한 칸으로만 간다 -/
def part (m0 : Nat) (tb : List Tab) (fuel : Nat) (path : List Nat) : Go :=
  List.rec (motive := fun _ => Go) (walk m0 tb fuel) (fun s _ go => fun st e fw q n m rd ep past al pq dad =>
    bif' (s.testBit (Nat.div st 2)) (node m0 tb go st e fw q n m rd ep past al pq dad) true) path
/-- 빈 큐로 밯 에서 시작한다 -/
def start' (m0 : Nat) (tb : List Tab) (rd : Nat) (path : List Nat) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun T _ ih k => frc T.full fun a => ih fun l => k (a :: l)) tb fun al =>
  part m0 tb 100 path 3 (nif (m0.testBit 1) 6 5) (nif (m0.testBit 1) 0 2) 0 0 0 rd 0 [] al [0,0,0,0,0,0] [0,0,0,0,0,0]
end
end Aheui
