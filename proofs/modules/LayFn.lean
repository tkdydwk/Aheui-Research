import CertFn
/-! # `다` 의 배치를 훑는 함수
  여기에는 정의만 있다. 뜻과 증명은 이름이 같은 정리가 있는 파일에 있다. 그래서 증명을 고쳐도 표를 다시 확인할 필요가 없다. -/
namespace Aheui
noncomputable section

/-! ### 배치의 한 걸음 (`Scan`) -/

/-- 축마다 다섯 칸의 줄 집합 -/
abbrev K2 := (XA XB : List Nat) → (Z m F : Nat) → (y : Nat) → (a v s d : Bool) → (first : Bool) → (ov os od : Bool) → Bool
/-- 칸 y 의 모음을 적은 바이트 -/
def fld (F y : Nat) : Nat := Nat.mod (Nat.shiftRight F (Nat.mul 8 y)) 256
def add8 (F y t : Nat) : Nat := Nat.add F (Nat.shiftLeft t (Nat.mul 8 y))
/-- 정해진 모음의 칸 -/
def firm2 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (a first : Bool) (u : Nat) : Bool :=
  K XA XB Z m F y a false false false first (Nat.testBit u 0) (Nat.testBit u 1) (Nat.testBit u 2)
/-- 처음 온 칸의 모음이 정해져 있는 여덟 경우 -/
def frs2 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (a : Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun u _ ih => bif' (frc (add8 F y (Nat.add u 2)) fun F => firm2 K XA XB Z m F y a true u) ih false) [0, 1, 2, 3, 4, 5, 6, 7]
/-- 정해지지 않은 모음이 이 축에서 통과하는 경우와 되돌리는 경우 -/
def sld2 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (v s d first : Bool) (w : Nat) : Bool :=
  bif' (frc (add8 F y w) fun F => K XA XB Z m F y v v s d first v s d) (frc (add8 F y (Nat.mul 2 w)) fun F => K XA XB Z m F y v v s d first v s (!d)) false
def arr3 (K : K2) (XA XB : List Nat) (Z m F y : Nat) (v s d : Bool) (b : Nat) : Bool :=
  bif' (Nat.beq b 0) (sld2 K XA XB Z m F y v s d false (Bool.rec 4 1 v)) (K XA XB Z m F y v v s d false v s (Bool.rec (!d) d (Nat.beq b 1)))
/-- 칸 y 에 (v, s, d) 로 왔다 -/
def arr2 (K : K2) (XA XB : List Nat) (F y : Nat) (v s d : Bool) (Z m : Nat) (f : Nat) : Bool :=
  bif' (Nat.beq f 0) (bif' (frc (add8 F y 16) fun F => sld2 K XA XB Z m F y v s d true (Bool.rec 4 1 v)) (frs2 K XA XB Z m F y v) false)
    (bif' (Nat.ble 16 f) (frc (Bool.rec (Nat.mod (Nat.div f 4) 4) (Nat.mod f 4) v) (arr3 K XA XB Z m F y v s d)) (firm2 K XA XB Z m F y v false (Nat.sub f 2)))
def tgt2 (K : K2) (XA XB : List Nat) (m F : Nat) (v s d : Bool) (y Z : Nat) (ih : Bool) : Bool :=
  bif' (emp Z) ih (bif' (frc (Nat.lor m (Nat.shiftLeft 1 y)) fun m => frc (fld F y) (arr2 K XA XB F y v s d (salt Z) m)) ih false)
/-- 지금 줄 Z 위에서 갈 수 있는 칸마다 -/
def mv2 (K : K2) (XA XB : List Nat) (m F : Nat) (v s d : Bool) (Z : Nat) (row xv : List Nat) : Bool :=
  List.rec (motive := fun _ => List Nat → Nat → Bool) (fun _ _ => true) (fun t _ ih xs y => List.rec (motive := fun _ => Bool) true (fun x xs _ => tgt2 K XA XB m F v s d y (Nat.land (Nat.land Z t) x) (ih xs (Nat.succ y))) xs) row xv 0
/-- 줄 위의 칸(m)마다 Z 를 겹쳐 둔다 -/
def put2 (m Z : Nat) (l : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (Nat.land x Z) fun x => ih (Nat.succ y) fun t => k (x :: t)) (ih (Nat.succ y) fun t => k (x :: t))) l 0 k
/-- c 말고 m 의 칸들이 없는 모양만 -/
def cut2 (N : List Nat) (m c W : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ W => W) (fun n _ ih y W => Bool.rec (motive := fun _ => Nat) (ih (Nat.succ y) W) (ih (Nat.succ y) (Nat.land W n)) (bif' (Nat.testBit m y) (bif' (Nat.beq y c) false true) false)) N 0 W
/-- 새 줄 W 로 바꾸어 떠난다 -/
def trn2 (K : K2) (N : List Nat) (XA XB : List Nat) (F c : Nat) (v s d : Bool) (row : List Nat) (W : Nat) : Bool :=
  bif' (emp W) true (frc (Nat.shiftLeft 1 c) fun m => mv2 K XA XB m F v s d (salt W) row (Bool.rec XA XB v))
/-- 칸 c 에 축 a 로 와서 (v, s, d) 로 떠난다 -/
def lv2 (K : K2) (T : List (List Nat)) (N : List Nat) (XA XB : List Nat) (Z m F c : Nat) (a v s d : Bool) : Bool :=
  (fun row : List Nat => bif' (Bool.rec (Bool.rec true false v) v a) (mv2 K XA XB m F v s d Z row (Bool.rec XA XB v))
    (put2 m Z (Bool.rec XA XB a) fun l => Bool.rec (trn2 K N l XB F c v s d row (cut2 N m c (nth 0 XB c))) (trn2 K N XA l F c v s d row (cut2 N m c (nth 0 XA c))) a))
  (nth [] T (Nat.add (Nat.add (Bool.rec 0 10 s) (Bool.rec 0 5 d)) c))

/-! ### 되풀이할 때까지 (`Round`) -/

/-- 지나온 자리: 자리 번호, 길이, 모자라 튕겼는가, `다` 를 했는가, `ㅊ` 을 했는가, 그때까지의 명령 -/
inductive Ent where | mk (key len : Nat) (uf a b : Bool) (h : Nat)
def kyK (c : Nat) (v s d : Bool) : Nat := Nat.add (Nat.mul 8 c) (Nat.add (Bool.rec 0 4 v) (Nat.add (Bool.rec 0 2 s) (Bool.rec 0 1 d)))
def lnK (c n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) n (Nat.rec (motive := fun _ => Nat) (Nat.pred n) (fun c _ => Nat.rec (motive := fun _ => Nat) (Nat.succ n)
  (fun c _ => Nat.rec (motive := fun _ => Nat) (Nat.pred n) (fun c _ => Nat.rec (motive := fun _ => Nat) (Nat.succ n) (fun _ _ => n) c) c) c) c) (Nat.ble (nC c) n)
/-- 지나온 자리를 새것부터 훑는다. 되풀이를 찾으면 거기서 답이 정해지고, 없으면 k 이다. -/
def scanK (tb : Nat → Nat → Bool) (key len h : Nat) (k : Bool) (l : List Ent) : Bool → Bool → Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool → Bool → Bool) (fun _ _ _ => k) (fun e _ ih uf a b => Ent.rec (motive := fun _ => Bool) (fun key' len' uf' a' b' h' =>
    let uf := bif' uf true uf'
    let a := bif' a true a'
    let b := bif' b true b'
    bif' (bif' (Nat.beq key' key) (bif' (Nat.beq len' len) true (bif' (Nat.ble len' len) (bif' uf false true) false)) false)
      (bif' (bif' a b false) (tb h' h) true) (ih uf a b)) e) l
/-- 같은 자리를 지난 적이 있는가 -/
def seenK (key : Nat) (l : List Ent) : Bool := List.rec (motive := fun _ => Bool) false (fun e _ ih => Ent.rec (motive := fun _ => Bool) (fun key' _ _ _ _ _ => bif' (Nat.beq key' key) true ih) e) l
/-- 되풀이를 찾았을 때 볼 것: 지나온 자리, 지금 자리의 번호, 배치에 대해 아는 것, 앞부분과 전체의 명령열 -/
abbrev TB := List Ent → Nat → (XA XB : List Nat) → (Z m F : Nat) → Bool → Nat → Nat → Bool
/-- 이어 갈 함수에 길이, 읽은 수, 명령열, 지나온 자리를 더한 것 -/
abbrev G2 := (len rd h : Nat) → List Ent → K2
def op4 (ih : G2) (T : List (List Nat)) (N : List Nat) (len rd h : Nat) (past : List Ent) (XA XB : List Nat) (Z m F c : Nat) (a ov os od : Bool) (key n : Nat) (f : Bool) : Bool :=
  frc (hK c h) fun h' => lv2 (ih n rd h' (.mk key len (!f) (bif' (Nat.beq c 2) f false) (bif' (Nat.beq c 0) f false) h :: past)) T N XA XB Z m F c a ov os (Bool.rec (!od) od f)
def op3 (ih : G2) (T : List (List Nat)) (N : List Nat) (len rd h : Nat) (past : List Ent) (XA XB : List Nat) (Z m F c : Nat) (a ov os od : Bool) (key : Nat) : Bool :=
  frc (Nat.add rd (Bool.rec 0 1 (Nat.beq c 1))) fun rd => bif' (Nat.ble rd 17) (frc (lnK c len) fun n => bif' (Nat.beq n 0) true (op4 ih T N len rd h past XA XB Z m F c a ov os od key n (Nat.ble (nC c) len))) false
/-- 한 자리. 처음 온 칸이면 되풀이를 찾지 않는다. -/
def stpG (ih : G2) (T : List (List Nat)) (N : List Nat) (tb : TB) : G2 := fun len rd h past XA XB Z m F c a v s d first ov os od => frc (kyK c v s d) fun key =>
      bif' first (op3 ih T N len rd h past XA XB Z m F c a ov os od key)
       (bif' (seenK key past) (scanK (tb past key XA XB Z m F a) key len h (op3 ih T N len rd h past XA XB Z m F c a ov os od key) past false false false) (op3 ih T N len rd h past XA XB Z m F c a ov os od key))
/-- 다음 칸과 떠나는 방향이 S 에 있을 때만 본다. 나머지는 다른 조각이 맡는다. -/
def sel2 (S : Nat) (ih : G2) : G2 := fun len rd h past XA XB Z m F y a v s d first ov os od =>
  bif' (Nat.testBit S (Nat.add (Nat.mul 8 y) (Nat.add (Bool.rec 0 4 ov) (Nat.add (Bool.rec 0 2 os) (Bool.rec 0 1 od))))) (ih len rd h past XA XB Z m F y a v s d first ov os od) true
def go2 (T : List (List Nat)) (N : List Nat) (tb : TB) (fuel : Nat) : G2 :=
  Nat.rec (motive := fun _ => G2) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ ih => stpG ih T N tb) fuel
/-- 탐색의 한 조각: 처음 몇 걸음은 path 가 정한 쪽으로만 간다 -/
def go2S (T : List (List Nat)) (N : List Nat) (tb : TB) (path : List Nat) : G2 :=
  List.rec (motive := fun _ => G2) (go2 T N tb 40) (fun S _ ih => stpG (sel2 S ih) T N tb) path
/-- `밯` 의 모음: 0 이면 정해져 있고(가로의 앞쪽으로 떠난다), 1 이면 통과, 2 이면 반사 -/
def stF (s : Bool) (a : Nat) : Nat := Nat.mul 256 (Nat.rec (Bool.rec 6 8 s) (fun a _ => Nat.rec 20 (fun _ _ => 24) a) a)
/-- 시작의 한 조각 -/
def strt (T : List (List Nat)) (N H : List Nat) (tb : TB) (s : Bool) (a : Nat) (path : List Nat) : Bool :=
  go2S T N tb path 0 0 0 [] H H (nth 0 H 1) 2 (stF s a) 1 false false (Nat.rec false (fun _ _ => s) a) (Nat.rec false (fun _ _ => true) a) true false s (Nat.rec true (fun a _ => Nat.rec true (fun _ _ => false) a) a)

/-! ### 조각 나누기 (`Split`) -/

/-- 다음 자리의 번호가 k 일 때 남는 조각들 -/
def tls (k : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | [] :: ps => tls k ps
  | (A :: t) :: ps => if A.testBit k then t :: tls k ps else tls k ps
/-- 번호가 B 보다 작은 어떤 자리들로 가든 조각 하나는 맞는다 -/
def cvr (B : Nat) : Nat → List (List Nat) → Bool
  | 0, _ => false
  | n+1, ps => ps.any List.isEmpty || (List.range B).all fun k => cvr B n (tls k ps)

/-! ### 값을 계산하며 따라가기 (`Vals`) -/

abbrev Run1 := List Nat × List Nat
def snc (q : List Nat) (a : Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [a]) (fun x _ ih k => ih fun t => k (x :: t)) q k
/-- 명령 하나를 한 실행에 -/
def st1 (c : Nat) (r : Run1) (k : Bool → Run1 → Bool) : Bool :=
  Prod.rec (fun q z => Nat.rec (List.rec (k false ([], z)) (fun a t _ => Nat.rec (k false (t, z)) (fun _ _ => k true (t, z)) a) q)
    (fun c _ => Nat.rec (List.rec false (fun a z' _ => snc q a fun q' => k true (q', z')) z)
      (fun c _ => Nat.rec (List.rec (k false (q, z)) (fun a t _ => List.rec (k false (q, z)) (fun b t' _ => frc (Nat.mod (Nat.add a b) 18446744073709551616) fun s => snc t' s fun q' => k true (q', z)) t) q)
        (fun c _ => Nat.rec (List.rec (k false ([], z)) (fun a t _ => k true (a :: a :: t, z)) q) (fun _ _ => k true (q, z)) c) c) c) c) r
def bxr (a b : Bool) : Bool := Bool.rec (Bool.rec true false b) b a
/-- 첫 실행의 방향이 f 일 때 나머지도 모두 f 여야 한다 -/
def stB (c : Nat) (f : Bool) (rs : List Run1) (k : List Run1 → Bool) : Bool :=
  List.rec (motive := fun _ => (List Run1 → Bool) → Bool) (fun k => k []) (fun r _ ih k => st1 c r fun f' r' => bif' (bxr f' f) (ih fun t => k (r' :: t)) false) rs k
def stA (c : Nat) (rs : List Run1) (k : Bool → List Run1 → Bool) : Bool :=
  List.rec false (fun r t _ => st1 c r fun f r' => stB c f t fun t' => k f (r' :: t')) rs
/-- 숫자를 처음 읽을 때 입력마다의 실행으로 나눈다 -/
def stS (XT : List (List Nat)) (c : Nat) (dig : Bool) (rs : List Run1) (k : Bool → Bool → List Run1 → Bool) : Bool :=
  Bool.rec (bif' (Nat.beq c 1) (List.rec false (fun r _ _ => Prod.rec (fun q z => List.rec (stA c (List.map (fun t => (q, t)) XT) fun f rs' => k f true rs') (fun _ _ _ => stA c rs fun f rs' => k f false rs') z) r) rs)
    (stA c rs fun f rs' => k f false rs')) (stA c rs fun f rs' => k f true rs') dig
/-- 길의 표에서 찾는다 -/
def look (e : Nat) (E : List (Nat × Nat)) (n : Bool) (k : Nat → Bool) : Bool :=
  List.rec n (fun p _ ih => Prod.rec (fun a b => bif' (Nat.beq a e) (k b) ih) p) E
def ekey (key : Nat) (f : Bool) : Nat := Nat.add (Nat.mul 2 key) (Bool.rec 0 1 f)
/-- 지나온 자리: 번호, 방향, 그때 첫 실행의 큐 -/
abbrev TE := Nat × Bool × List Nat
def kn1 (E : List (Nat × Nat)) (br : Nat → Bool → Bool → List Run1 → Bool) (em : Bool → List Run1 → Bool) (ih : Nat → Bool → List Run1 → List TE → Bool) (key : Nat) (rs : List Run1) (tr : List TE) (f dig' : Bool) (rs' : List Run1) : Bool :=
  List.rec false (fun r _ _ => Prod.rec (fun q _ => List.rec (em dig' rs') (fun _ _ _ => look (ekey key f) E (br key f dig' rs') fun key' => ih key' dig' rs' ((key, f, (List.rec [] (fun r _ _ => r.1) rs : List Nat)) :: tr)) q) r) rs'
/-- 아는 길을 n 걸음까지 따라간다. 모르는 데로 나가면 br, 큐가 비면 em, 다 가면 en 이다. -/
def kn (XT : List (List Nat)) (E : List (Nat × Nat)) (br : Nat → Bool → Bool → List Run1 → Bool) (em : Bool → List Run1 → Bool) (en : Nat → Bool → List Run1 → List TE → Bool) (n : Nat) :
    Nat → Bool → List Run1 → List TE → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool → List Run1 → List TE → Bool) en (fun _ ih key dig rs tr => stS XT (Nat.div key 8) dig rs (kn1 E br em ih key rs tr)) n
def eqR (r r' : Run1) : Bool := bif' (eqL r.1 r'.1) (eqL r.2 r'.2) false
/-- 두 실행이 같아졌는가 -/
def lst2 (rs : List Run1) : Bool := List.rec false (fun r t ih => bif' (List.rec false (fun r' _ ih => bif' (eqR r r') true ih) t) true ih) rs
/-- 첫 실행의 큐 -/
def hdq (rs : List Run1) : List Nat := List.rec [] (fun r _ _ => r.1) rs

/-! ### 끝나지 않는 까닭 (`Loops`) -/

def lps (key : Nat) (q : List Nat) (n : Nat) : List TE → List Nat → Bool → Bool → Bool → Bool
  | [], _, _, _, _ => false
  | (key', f, q') :: tr, l, uf, bb, rd =>
    let c := key' / 8
    let uf := uf || !f
    let bb := bb || (Nat.beq c 0 && !q'.isEmpty)
    let rd := rd || Nat.beq c 1
    (Nat.beq key' key && ((!bb && (Nat.beq q'.length n || (Nat.ble q'.length n && !uf))) || (!rd && eqL q' q) || loc (c :: l) q' 1 || loc (c :: l) q' 2 || loc (c :: l) q' 3)) ||
      lps key q n tr (c :: l) uf bb rd

/-! ### 0 이 섞인 큐 (`Zeros`) -/

def fnd (e : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (a, b) :: E => if Nat.beq a e then some b else fnd e E
/-- 상태의 번호: 자리·256 + 사본의 수·16 + 0 인가·8 + 나머지의 길이 -/
def acd (key h : Nat) (z : Bool) (l : Nat) : Nat := 256 * key + (16 * h + (8 * z.toNat + l))
def suc (E : List (Nat × Nat)) (md hz : Bool) (s : Nat) : Option (List Nat) :=
  match ab1 md (s / 256 / 8) (s / 16 % 16) (Nat.beq (s / 8 % 2) 1) (s % 8) with
  | none => none
  | some (f, ng, h, l) =>
    let l := if md then 0 else l
    if !(Nat.ble h 15 && Nat.ble l 7) then none else
    match fnd (ekey (s / 256) f) E with
    | none => none
    | some k => some (if ng then (if !md && Nat.beq l 0 then [] else acd k 1 false (l - 1) :: (if hz then [acd k 1 true (l - 1)] else [])) else [acd k h (Nat.beq (s / 8 % 2) 1) l])
def dfs (E : List (Nat × Nat)) (md hz : Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | _+1, [], _ => true
  | n+1, s :: todo, seen => if seen.any (Nat.beq s) then dfs E md hz n todo seen else match suc E md hz s with | none => false | some ss => dfs E md hz n (ss ++ todo) (s :: seen)
def zp (M x y : Nat) : Bool := (Nat.beq x 0 && Nat.beq y 0) || mtN M x y
def zpL (M : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: t, y :: t' => zp M x y && zpL M t t'
  | _, _ => false
def mOf : Nat → List Nat → List Nat → Nat
  | g, x :: t, y :: t' => mOf (Nat.gcd g (x + 18446744073709551616 - y)) t t'
  | g, _, _ => 64 - Nat.log2 g
def cnt (a b : Nat) : Nat → List Nat → List Nat → Nat
  | n+1, x :: t, y :: t' => if Nat.beq x a && Nat.beq y b then cnt a b n t t' + 1 else 0
  | _, _, _ => 0
/-- 두 실행이 나란하고, 유한한 그림이 아는 길 안에서 닫힌다 -/
def abP (E : List (Nat × Nat)) (key : Nat) (r r' : Run1) : Bool :=
  match r.1, r'.1 with
  | a :: t, b :: t' =>
    let M := mOf 18446744073709551616 (a :: t) (b :: t')
    eqL r.2 r'.2 && Nat.ble M 60 && zp (M + 1) a b && zpL M t t' && (r.2.all fun c => !(Nat.beq (c % 32) 0)) &&
      (let k := cnt a b 2 t t'; let l := t.length - k; let hz := (a :: t).any (Nat.beq 0); let z := Nat.beq a 0
       (Nat.ble l 7 && dfs E false hz 60 [acd key (k + 1) z l] []) || dfs E true hz 60 [acd key (k + 1) z 0] [])
  | _, _ => false
def absc (E : List (Nat × Nat)) (key : Nat) : List Run1 → Bool
  | r :: r' :: rs => abP E key r r' || absc E key (r' :: rs)
  | _ => false

/-! ### 0 이 나온 뒤의 탐색 (`Post`) -/

/-- 줄 위의 칸 m 마다, 그 칸을 지나는 다른 축의 줄에는 m 의 다른 칸이 없다 -/
def cutA (N : List Nat) (m : Nat) (l : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (cut2 N m y x) fun x => bif' (emp x) true (ih (Nat.succ y) fun t => k (x :: t))) (ih (Nat.succ y) fun t => k (x :: t))) l 0 k
/-- 지금 줄에 대해 아는 것을 적어 둔다 -/
def svK (N : List Nat) (XA XB : List Nat) (Z m : Nat) (a : Bool) (k : List Nat → List Nat → Bool) : Bool :=
  put2 m Z (Bool.rec XA XB a) fun l => cutA N m (Bool.rec XB XA a) fun l' => Bool.rec (k l l') (k l' l) a
/-- 이미 아는 칸 c 에 (v, s, d) 로 왔을 때 떠나는 쪽 -/
def outF (F c : Nat) (v s d : Bool) (k : Bool → Bool → Bool → Bool) : Bool :=
  frc (fld F c) fun f => bif' (Nat.ble 16 f) (frc (Bool.rec (Nat.mod (Nat.div f 4) 4) (Nat.mod f 4) v) fun b => bif' (Nat.beq b 0) false (k v s (Bool.rec (!d) d (Nat.beq b 1))))
    (bif' (Nat.beq f 0) false (frc (Nat.sub f 2) fun u => k (Nat.testBit u 0) (Nat.testBit u 1) (Nat.testBit u 2)))
def brm (K : K2) (T : List (List Nat)) (XA XB : List Nat) (F c : Nat) (v s d : Bool) : Bool :=
  mv2 K XA XB (Nat.shiftLeft 1 c) F v s d (nth 0 (Bool.rec XA XB v) c) (nth [] T (Nat.add (Nat.add (Bool.rec 0 10 s) (Bool.rec 0 5 d)) c)) (Bool.rec XA XB v)
/-- 아는 칸(번호 key)에서 f 쪽으로 떠난다 -/
def brn (K : K2) (T : List (List Nat)) (XA XB : List Nat) (F key : Nat) (f : Bool) : Bool :=
  frc (Nat.div key 8) fun c => outF F c (Nat.testBit key 2) (Nat.testBit key 1) (Nat.testBit key 0) fun v s d => brm K T XA XB F c v s (Bool.rec (!d) d f)
def okhd (rs : List Run1) : Bool := List.rec false (fun r _ ih => bif' (okH r.1) true ih) rs
def ded (dig : Bool) (rs : List Run1) : Bool := Bool.rec false (lst2 rs) dig
abbrev S3 := (XA XB : List Nat) → (F : Nat) → List (Nat × Nat) → Nat → Bool → List Run1 → Bool
def arrK (ih : S3) (N : List Nat) (E : List (Nat × Nat)) (key : Nat) (f dig : Bool) (rs : List Run1) : K2 := fun XA XB Z m F y a v s d _ _ _ _ =>
  svK N XA XB Z m a fun XA XB => frc (kyK y v s d) fun key' => frc (ekey key f) fun e => ih XA XB F ((e, key') :: E) key' dig rs
def brk (ih : S3) (T : List (List Nat)) (N : List Nat) (XA XB : List Nat) (F : Nat) (E : List (Nat × Nat)) (key : Nat) (f dig : Bool) (rs : List Run1) : Bool :=
  bif' (ded dig rs) true (bif' (okhd rs) (brn (arrK ih N E key f dig rs) T XA XB F key f) false)
def emk (dig : Bool) (rs : List Run1) : Bool := Bool.rec true (lst2 rs) dig
def chk1 (E : List (Nat × Nat)) (key : Nat) (dig : Bool) (rs : List Run1) (tr : List TE) : Bool :=
  bif' (ded dig rs) true (bif' (lps key (hdq rs) (hdq rs).length tr [] false false false) true (Bool.rec false (absc E key rs) dig))
/-- 값을 2^m 배 한 큐 -/
def scl (m : Nat) (q : List Nat) : List Nat := q.map fun a => a * 2^m % 18446744073709551616
/-- 두 배만 하는 되풀이에서 넘치기 직전까지 남은 바퀴 수. 맞는지는 따로 확인한다. -/
def mjp (q : List Nat) : Nat := 62 - q.foldl (fun e x => if Nat.beq x 0 then e else Nat.max e (Nat.log2 (Nat.gcd x 18446744073709551616))) 0
/-- 한 바퀴 L 이 Q 를 정확히 두 배로 만들고, 2^m 배에서도 같은 길을 간다 -/
def jok (L : List (Nat × Bool)) (Q : List Nat) (m : Nat) : Bool :=
  (match runN L Q [] with | some (q, _) => eqL q (scl 1 Q) | none => false) && (runN L (scl m Q) []).isSome
/-- 두 배만 하는 되풀이를 찾으면 넘치기 직전으로 건너뛴다 -/
def jmp (key : Nat) (q : List Nat) (n : Bool) (k : List Nat → Bool) : List TE → List (Nat × Bool) → Bool
  | [], _ => n
  | (key', f, q') :: tr, L =>
    let L := (key' / 8, f) :: L
    if Nat.beq key' key && eqL q (scl 1 q') && jok L q' (mjp q') then k (scl (mjp q' + 1) q') else jmp key q n k tr L
def jp1 (key : Nat) (rs : List Run1) (tr : List TE) (n : Bool) (k : List Run1 → Bool) : Bool := match rs with
  | [(q, z)] => jmp key q n (fun q' => k [(q', z)]) tr []
  | _ => n
def laps (ih : S3) (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (XA XB : List Nat) (F : Nat) (E : List (Nat × Nat)) (n : Nat) : Nat → Bool → List Run1 → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool → List Run1 → Bool) (fun _ _ _ => false) (fun _ lih key dig rs =>
    kn XT E (brk ih T N XA XB F E) emk (fun key dig rs tr => bif' (chk1 E key dig rs tr) true
      ((fun n : Bool => Bool.rec (jp1 key rs tr n fun rs => lih key false rs) n dig) (kn XT E (brk ih T N XA XB F E) emk (fun key dig rs _ => lih key dig rs) 40 key dig rs []))) 14 key dig rs []) n
def srch (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (n : Nat) : S3 :=
  Nat.rec (motive := fun _ => S3) (fun _ _ _ _ _ _ _ => false) (fun _ ih XA XB F E key dig rs => laps ih T N XT XA XB F E 12 key dig rs) n

/-! ### 되풀이의 값과 이어 붙이기 (`Wrap`) -/

inductive Tz where
  | n
  | c (u w k : Nat) (q z : List Nat) (a b : Tz)
def Tz.look (t : Tz) (u w : Nat) (f : List Nat → List Nat → Bool) : Bool :=
  Tz.rec (motive := fun _ => Bool) true (fun u' w' _ q z _ _ a b => bif' (Nat.beq w w') (bif' (Nat.beq u u') (f q z) (bif' (Nat.ble u u') a b)) (bif' (Nat.ble w w') a b)) t
def Tz.list : Tz → List (Nat × Nat × Nat × List Nat × List Nat)
  | .n => []
  | .c u w k q z a b => a.list ++ (u, w, k, q, z) :: b.list
/-- 지나온 자리들의 길: 떠난 자리와 방향에서 다음 자리로 -/
def etab (past : List Ent) (nxt : Nat) : List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun e _ ih nxt => Ent.rec (fun key _ uf _ _ _ => (ekey key (Bool.rec true false uf), nxt) :: ih key) e) past nxt
def pst (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (past : List Ent) (key : Nat) (XA XB : List Nat) (Z m F : Nat) (a : Bool) (q z : List Nat) : Bool :=
  svK N XA XB Z m a fun XA XB => srch T N XT 13 XA XB F (etab past key) key false [(q, z)]
def tbP (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (t : Tr) (t1 t0 : Tz) : TB := fun past key XA XB Z m F a h' h =>
  bif' (t.has h' h) (bif' (t1.look h' h (pst T N XT past key XA XB Z m F a)) (t0.look h' h (pst T N XT past key XA XB Z m F a)) false) false
/-- 표의 한 줄이 옳다: 앞부분 u 뒤에 순환을 k 번 돌면 큐가 q 이고 c 가운데 z 가 남는다. x 는 길에 ㅎ 과 맣 이 없음을 아는 데 쓰는 입력이다. -/
def zok (c x : List Nat) (r : Nat × Nat × Nat × List Nat × List Nat) : Bool :=
  let u := dcd r.1; let v := (dcd r.2.1).drop u.length
  rnH (u ++ v) [] (c ++ x) && (rn (u ++ Rp r.2.2.1 v) [] c == some (r.2.2.2.1, r.2.2.2.2)) && Nat.ble (r.2.2.2.2.length + 1) c.length && (c.drop (c.length - r.2.2.2.2.length) == r.2.2.2.2)

section
open Lean Elab Term Meta
/-- 정렬된 `u w k q z` 목록에서 나무를 만든다. q 와 z 는 쉼표로 잇는다(비었으면 `-`). -/
partial def mkTz (a : Array (Nat × Nat × Nat × List Nat × List Nat)) (i j : Nat) : Expr :=
  if i ≥ j then Lean.mkConst ``Tz.n else
    let m := (i + j) / 2
    let r := a[m]!
    let ls (l : List Nat) : Expr := l.foldr (fun x e => mkApp3 (Lean.mkConst ``List.cons [levelZero]) (Lean.mkConst ``Nat) (mkRawNatLit x) e) (mkApp (Lean.mkConst ``List.nil [levelZero]) (Lean.mkConst ``Nat))
    mkAppN (Lean.mkConst ``Tz.c) #[mkRawNatLit r.1, mkRawNatLit r.2.1, mkRawNatLit r.2.2.1, ls r.2.2.2.1, ls r.2.2.2.2, mkTz a i m, mkTz a (m+1) j]
elab "tz_tab% " s:str : term => do
  let ls (x : String) : List Nat := (x.splitOn ",").filterMap String.toNat?
  let rows := (s.getString.splitOn ";").filterMap fun ln => match ln.splitOn " " with
    | [u, w, k, q, z] => some (u.toNat!, w.toNat!, k.toNat!, ls q, ls z)
    | _ => none
  return mkTz rows.toArray 0 rows.length
end

/-! ### 읽으면서 자라는 되풀이 (`Side`, `Pair`, `PairW`) -/

/-- 알고 있는 길: 두 칸 걸음으로 밯 ↔ 다, ㅃ → 다, ㅃ → ㅊ, 한 칸 걸음으로 ㅊ → ㅃ, ㅊ → 다 -/
def eK (d : Bool) : List (Bool × Bool × Nat × Nat) := [(true, d, 1, 2), (true, !d, 2, 1), (true, !d, 3, 2), (true, d, 3, 0), (false, d, 0, 3), (false, !d, 0, 2)]
/-- 그러면 한 칸 걸음으로 다 → 밯, 밯 → 다, 다 → ㅊ 사이에는 다른 글자가 없다 -/
def eL (d : Bool) : List (Bool × Nat) := [(!d, 2), (d, 1), (d, 2)]
/-- 표 T 에서 그 길이 모두 되는 줄의 집합 -/
noncomputable def sdT (T : List (List Nat)) : List (Bool × Bool × Nat × Nat) → Nat
  | [] => 0
  | [a] => nth 0 (nth [] T (10 * a.1.toNat + 5 * a.2.1.toNat + a.2.2.1)) a.2.2.2
  | a :: l => Nat.land (nth 0 (nth [] T (10 * a.1.toNat + 5 * a.2.1.toNat + a.2.2.1)) a.2.2.2) (sdT T l)
/-- 그런 줄은 없다 -/
def SideOk (T : List (List Nat)) : Prop := ∀ d : Bool, ∀ a ∈ eL d, emp (sdT T ((false, a.1, a.2, 4) :: eK d)) = true
/-- 길의 표 E 에 x 에서 (v, s, d) 로 떠나 y 로 가는 길이 있는가 -/
def hasE (F : Nat) (E : List (Nat × Nat)) (v : Bool) (a : Bool × Bool × Nat × Nat) : Bool := E.any fun e =>
  Nat.beq (e.1 / 2 / 8) a.2.2.1 && Nat.beq (e.2 / 8) a.2.2.2 && outF F (Nat.div (e.1 / 2) 8) (Nat.testBit (e.1 / 2) 2) (Nat.testBit (e.1 / 2) 1) (Nat.testBit (e.1 / 2) 0) fun v1 s1 d1 =>
    v1 == v && s1 == a.1 && (d1 ^^ !(Nat.beq (e.1 % 2) 1)) == a.2.1
def adjB (F : Nat) (E : List (Nat × Nat)) (key : Nat) (f : Bool) : Bool := outF F (Nat.div key 8) (Nat.testBit key 2) (Nat.testBit key 1) (Nat.testBit key 0) fun v s d1 =>
  !s && [true, false].any fun δ => (eK δ).all (hasE F E v) && (eL δ).contains (d1 ^^ !f, Nat.div key 8)
/-- 맨 앞의 값이 h 개 이어지고(z 이면 0 이다) 큐에 값이 둘 이상일 때, 명령 c 가 보내는 쪽과 그 뒤의 맨 앞 -/
def nx3 (c h : Nat) (z : Bool) : List (Bool × Nat × Bool) := match c with
  | 0 => let r := fun z => if Nat.ble 2 h then (h - 1, z) else (1, false)
         if z then [(false, r true)] else [(true, r false), (false, r true)]
  | 2 => [(true, if Nat.ble 3 h then (h - 2, z) else (1, false))]
  | 3 => [(true, if Nat.ble 5 h then h else h + 1, z)]
  | _ => [(true, h, z)]
abbrev Z3 := Nat × Nat × Bool
/-- 갈 수 없는 길의 목록에 있는가. 둘째 항이 거짓이면 맨 앞이 0 일 때만이다. -/
def ddB (D : List (Nat × Bool)) (e : Nat) (z : Bool) : Bool := D.any fun a => Nat.beq a.1 e && (a.2 || z)
/-- 모르는 길을 만나면 배치를 살핀다. D 는 갈 수 없는 길이다. -/
def clz (T : List (List Nat)) (N : List Nat) : Nat → (XA XB : List Nat) → (F : Nat) → List (Nat × Nat) → List (Nat × Bool) → List Z3 → List Z3 → Bool
  | 0, _, _, _, _, _, _, _ => false
  | _+1, _, _, _, _, _, [], _ => true
  | n+1, XA, XB, F, E, D, (key, h, z) :: t, seen =>
    if seen.contains (key, h, z) then clz T N n XA XB F E D t seen else
    match (nx3 (key / 8) h z).find? fun o => (fnd (ekey key o.1) E).isNone && !(ddB D (ekey key o.1) o.2.2) with
    | some o => brn (fun XA XB Z m F y a v s d _ _ _ _ => svK N XA XB Z m a fun XA XB => clz T N n XA XB F ((ekey key o.1, kyK y v s d) :: E) D ((key, h, z) :: t) seen) T XA XB F key o.1 &&
        (o.2.2 || adjB F E key o.1) && clz T N n XA XB F E ((ekey key o.1, !o.2.2) :: D) ((key, h, z) :: t) seen
    | none => clz T N n XA XB F E D (((nx3 (key / 8) h z).filterMap fun o => (fnd (ekey key o.1) E).map fun k => (k, o.2)) ++ t) ((key, h, z) :: seen)
/-- 순환이 `ㅃ` 으로 끝나면 돌아왔을 때 맨 앞의 두 값이 같다 -/
def hd0 (h : Nat) : Nat := if (dcd h).getLast? = some 3 then 2 else 1
/-- 표 ps 에 있는 되풀이이면, 거기서 벗어날 수 없는 자리들의 모임을 찾는다 -/
def tbR (T : List (List Nat)) (N : List Nat) (ps : List (Nat × Nat)) : TB := fun past key XA XB Z m F a h' h =>
  bif' (ps.any fun x => Nat.beq x.2 h && Nat.beq x.1 h') (svK N XA XB Z m a fun XA XB => clz T N 200 XA XB F (etab past key) [] [(key, hd0 h, false)] []) true
def tbA (a b : TB) : TB := fun past key XA XB Z m F x h' h => bif' (a past key XA XB Z m F x h' h) (b past key XA XB Z m F x h' h) false

end
end Aheui
