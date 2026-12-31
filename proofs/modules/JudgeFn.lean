/-! # 사건만 보고 따지는 탐색
  여기에는 정의만 있다. 뜻과 증명은 `Judge` 에 있다.
  자리와 명령을 번호로 부른다. 아직 모르는 사건을 만나면 가능한 것을 모두 해 본다. 배치는 보지 않는다. -/
namespace Aheui.Wall.Judge

/-- 어떤 자리의 다음 사건. d f: `ㅃ` 을 지나 출구 f. o t q: 명령 t 의 `타` 를 지나 자리 q. p t q0 q1: 명령 t 에서 하나를 꺼내고, 값의 종류에 따라 q0 이나 q1. -/
inductive Ev where
  | d (f : Nat)
  | o (t q : Nat)
  | p (t q0 q1 : Nat)

def Ev.eqb : Ev → Ev → Bool
  | .d f, .d f' => Nat.beq f f'
  | .o t q, .o t' q' => Nat.beq t t' && Nat.beq q q'
  | .p t a b, .p t' a' b' => Nat.beq t t' && Nat.beq a a' && Nat.beq b b'
  | _, _ => false

/-- 아는 것: 자리마다 다음 사건, 되짚을 수 있는 명령(번호와 거꾸로 나간 자리), 이미 되짚어 본 자리, 지금 자리와 되풀이의 자리들, 새 번호 -/
structure St where
  ev : List (Nat × Ev)
  gt : List (Nat × Nat)
  dn : List Nat
  cx : List Nat
  nx : Nat

/-- 출구의 수, 되짚을 수 있는 출구, 출구의 반대쪽 -/
structure Env where
  ne : Nat
  gd : List (Nat × Nat)
  op : List (Nat × Nat)

def look {α : Type} (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (a, e) :: l => bif Nat.beq a k then some e else look k l
def has (k : Nat) : List Nat → Bool
  | [] => false
  | a :: l => Nat.beq a k || has k l
def rp (p q x : Nat) : Nat := bif Nat.beq x p then q else x
def Ev.sp (p q : Nat) : Ev → Ev
  | .d f => .d f
  | .o t a => .o t (rp p q a)
  | .p t a b => .p t (rp p q a) (rp p q b)
def Ev.sc (t u : Nat) : Ev → Ev
  | .d f => .d f
  | .o x a => .o (rp t u x) a
  | .p x a b => .p (rp t u x) a b
/-- 자리 p 를 q 로 부른다. -/
def St.sp (p q : Nat) (S : St) : St := ⟨S.ev.map fun x => (rp p q x.1, x.2.sp p q), S.gt.map fun x => (x.1, rp p q x.2), S.dn.map (rp p q), S.cx.map (rp p q), S.nx⟩
/-- 명령 t 를 u 로 부른다. -/
def St.sc (t u : Nat) (S : St) : St := ⟨S.ev.map fun x => (x.1, x.2.sc t u), S.gt.map fun x => (rp t u x.1, x.2), S.dn, S.cx, S.nx⟩
/-- 같은 자리에 적힌 두 사건 -/
def dup2 : List (Nat × Ev) → Option (Ev × Ev × List (Nat × Ev))
  | [] => none
  | (a, e) :: l => match look a l with
    | some e' => some (e, e', l)
    | none => match dup2 l with
      | some (x, y, r) => some (x, y, (a, e) :: r)
      | none => none
/-- 같다고 알게 된 자리들을 합친다. 어긋나면 none 이다. -/
def unify (ne : Nat) : Nat → List (Nat × Nat) → St → Option St
  | 0, _, S => some S
  | n+1, (p, q) :: r, S =>
    bif Nat.beq p q then unify ne n r S else
      let lo := Nat.min p q; let hi := Nat.max p q
      bif Nat.blt hi ne then none else unify ne n (r.map fun x => (rp hi lo x.1, rp hi lo x.2)) (S.sp hi lo)
  | n+1, [], S => match dup2 S.ev with
    | none => some S
    | some (.d f, .d f', l) => bif Nat.beq f f' then unify ne n [] ⟨l, S.gt, S.dn, S.cx, S.nx⟩ else none
    | some (.o t q, .o t' q', l) => unify ne n [(q, q')] (St.sc t t' ⟨l, S.gt, S.dn, S.cx, S.nx⟩)
    | some (.p t a b, .p t' a' b', l) => unify ne n [(a, a'), (b, b')] (St.sc t t' ⟨l, S.gt, S.dn, S.cx, S.nx⟩)
    | some _ => none
def uni (E : Env) (l : List (Nat × Nat)) (S : St) : List St := match unify E.ne 40 l S with | some S => [S] | none => []

/-- 자리 p 로 나온 명령 -/
inductive Src where
  | x (f : Nat)
  | o (t : Nat)
  | p (t q0 q1 : Nat)
def srcL (p : Nat) : List (Nat × Ev) → Option Src
  | [] => none
  | (_, .d _) :: l => srcL p l
  | (_, .o t q) :: l => bif Nat.beq q p then some (.o t) else srcL p l
  | (_, .p t a b) :: l => bif Nat.beq a p || Nat.beq b p then some (.p t a b) else srcL p l
def src (E : Env) (S : St) (p : Nat) : Option Src := bif Nat.blt p E.ne then some (.x p) else srcL p S.ev
def gate (E : Env) (S : St) : Ev → Option Nat
  | .d f => look f E.gd
  | .o t _ => look t S.gt
  | .p t _ _ => look t S.gt
/-- 아직 되짚어 보지 않은 자리: 자리, 사건, 나온 명령, 거꾸로 나간 자리 -/
def bad (E : Env) (S : St) : List (Nat × Ev) → Option (Nat × Ev × Src × Nat)
  | [] => none
  | (p, e) :: l => bif has p S.dn then bad E S l else
    match gate E S e with
    | none => bad E S l
    | some u => match src E S p with
      | none => bad E S l
      | some s => some (p, e, s, u)
/-- 번호 n 을 쓰지 않았는가 -/
def Ev.free (n : Nat) : Ev → Bool
  | .d f => !Nat.beq f n
  | .o t q => !Nat.beq t n && !Nat.beq q n
  | .p t a b => !Nat.beq t n && !Nat.beq a n && !Nat.beq b n
def St.free (S : St) (n : Nat) : Bool := S.ev.all (fun x => !Nat.beq x.1 n && x.2.free n) && S.gt.all (fun x => !Nat.beq x.1 n && !Nat.beq x.2 n) && !has n S.cx
def St.put (S : St) (p : Nat) (e : Ev) (n : Nat) : St := ⟨(p, e) :: S.ev, S.gt, S.dn, S.cx, n⟩
def St.gts (S : St) (t u z v : Nat) : St := ⟨S.ev, (t, u) :: (z, v) :: S.gt, S.dn, S.cx, S.nx⟩

/-- 거꾸로 나간 자리 u 의 사건이 p 로 나온 명령 s 와 같은 글자일 때. o 는 u 에서 이미 아는 사건이다. -/
def altB (E : Env) (S : St) (p u : Nat) (s : Src) (o : Option Ev) : List St :=
  match s with
  | .x f => match look f E.op with
    | none => []
    | some f' => match o with
      | none => [S.put u (.d f') S.nx]
      | some (.d f'') => bif Nat.beq f' f'' then [S] else []
      | some _ => []
  | .o t =>
    let go := fun (S : St) (z q : Nat) => uni E [(p, q)] S ++ bif Nat.beq t z then [] else [S.gts t q z p]
    match o with
    | none => go (S.put u (.o S.nx S.nx) (S.nx + 1)) S.nx S.nx
    | some (.o z q) => go S z q
    | some _ => []
  | .p t a b =>
    let go := fun (S : St) (z a' b' : Nat) => uni E [(a, a'), (b, b')] S ++ bif Nat.beq t z then [] else uni E [(a, b'), (b, a')] S ++ uni E [(a, b), (a', b')] (S.gts t a' z a)
    match o with
    | none => go (S.put u (.p S.nx S.nx (S.nx + 1)) (S.nx + 2)) S.nx S.nx (S.nx + 1)
    | some (.p z a' b') => go S z a' b'
    | some _ => []
/-- 거꾸로 나간 자리 u 에서도 같은 명령에 이를 때 -/
def altA (E : Env) (S : St) (u : Nat) (e : Ev) : Option Ev → List St
  | none => [S.put u e S.nx]
  | some o => match o, e with
    | .o t q, .o t' q' => uni E [(q, q')] (S.sc t t')
    | .p t a b, .p t' a' b' => uni E [(a, a'), (b, b')] (S.sc t t')
    | .d f, .d f' => bif Nat.beq f f' then [S] else []
    | _, _ => []
def rev (E : Env) (S : St) (p : Nat) (e : Ev) (s : Src) (u : Nat) : List St :=
  let S : St := ⟨S.ev, S.gt, p :: S.dn, S.cx, S.nx⟩
  bif Nat.beq u p then [S] else
    match look u S.ev with
    | none => altA E S u e none ++ altB E S p u s none
    | some o => bif o.eqb e then [S] else altA E S u e (some o) ++ altB E S p u s (some o)
/-- 되짚을 것이 없을 때까지 되짚고 나서 k 를 한다. 새 번호가 쓰이지 않은 것도 확인한다. -/
def settle (E : Env) (k : St → Bool) : Nat → St → Bool
  | 0, _ => false
  | n+1, S => match bad E S S.ev with
    | none => k S
    | some (p, e, s, u) => S.free S.nx && S.free (S.nx + 1) && Nat.ble E.ne S.nx && (rev E S p e s u).all fun S => settle E k n S

/-- 맴도는 자리의 목록 -/
def ringL (S : St) : Nat → List (Nat × Nat) → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, _, _ => none
  | _, [], L => some L
  | n+1, (p, j) :: r, L =>
    bif (match look p L with | some i => Nat.ble i j | none => false) then ringL S n r L else
      match look p S.ev with
      | none => none
      | some (.d f) => ringL S n ((f, Nat.min 9 (j+1)) :: r) ((p, j) :: L)
      | some (.o _ q) => bif Nat.beq j 0 then none else ringL S n ((q, j-2) :: r) ((p, j) :: L)
      | some (.p _ a b) => ringL S n ((a, j-1) :: (b, j-1) :: r) ((p, j) :: L)
def le' (L : List (Nat × Nat)) (p j : Nat) : Bool := match look p L with | some i => Nat.ble i j | none => false
/-- 목록이 닫혀 있고 `타` 에는 늘 여벌이 있는가 -/
def ringOk (S : St) (L : List (Nat × Nat)) : Bool := L.all fun (p, _) => match look p L, look p S.ev with
  | some j, some (.d f) => le' L f (j+1)
  | some j, some (.o _ q) => Nat.ble 1 j && le' L q (j-2)
  | some j, some (.p _ a b) => le' L a (j-1) && le' L b (j-1)
  | _, _ => false
def ringB (S : St) (p j : Nat) : Bool := match ringL S 40 [(p, j)] [] with | none => false | some L => ringOk S L && le' L p j

def seen (f j : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (e, i) :: l => (Nat.beq e f && Nat.ble i j) || seen f j l
def St.at (S : St) (q : Nat) : St := ⟨S.ev, S.gt, S.dn, match S.cx with | [] => [q] | _ :: r => q :: r, S.nx⟩
def St.push (S : St) (q : Nat) : St := ⟨S.ev, S.gt, S.dn, match S.cx with | [] => [q, q] | _ :: r => q :: q :: r, S.nx⟩

/-- 되풀이의 자리 가운데 z 에서 a 이하로 이미 가정한 것이 있는가 -/
def hyp (q a : Nat) : List Nat → List Nat → Bool
  | z :: zs, b :: bs => (Nat.beq z q && Nat.ble b a) || hyp q a zs bs
  | _, _ => false
/-- 값 하나를 다룬다. j 는 여벌, c 는 값의 종류, vis 는 지난 출구, a 는 앞으로 늘어도 되는 양 + 4, bs 는 되풀이의 자리마다 가정한 양 + 4 이다. G + 4 까지는 늘 괜찮다. -/
def run (E : Env) (G : Nat) : Nat → St → Nat → Bool → List (Nat × Nat) → Nat → List Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, S, j, c, vis, a, bs =>
    match S.cx with
    | [] => false
    | p :: zs =>
      let fin := fun (q a : Nat) => Nat.ble G a || (Nat.ble 4 a && (hyp q a zs bs || (run E G n (S.push q) 0 false [] a (a :: bs) && run E G n (S.push q) 0 true [] a (a :: bs))))
      ringB S p j ||
      match look p S.ev with
      | some (.d f) => seen f (j+1) vis || run E G n (S.at f) (j+1) c ((f, j+1) :: vis) a bs
      | some (.o _ q) => match j, a with
        | 0, a => fin q (a+1)
        | 1, a => fin q a
        | j+2, a+1 => run E G n (S.at q) j c vis a bs
        | _+2, 0 => false
      | some (.p _ q0 q1) => let q := bif c then q1 else q0
        match j with
        | 0 => fin q (a+1)
        | j+1 => run E G n (S.at q) j c vis a bs
      | none =>
        S.free S.nx && S.free (S.nx + 1) && Nat.ble E.ne S.nx &&
        settle E (fun S => run E G n S j c vis a bs) 60 (S.put p (.o S.nx S.nx) (S.nx + 1)) &&
        settle E (fun S => run E G n S j c vis a bs) 60 (S.put p (.p S.nx S.nx (S.nx + 1)) (S.nx + 2)) &&
        (List.range E.ne).all fun f => seen f (j+1) vis || settle E (fun S => run E G n S j c vis a bs) 60 (S.put p (.d f) S.nx)

/-- 출구가 넷: 0 과 1 은 한 칸 걸음으로 왼쪽과 오른쪽, 2 와 3 은 두 칸 걸음. `ㅃ` 이 지나보낼 때와 되돌릴 때 -/
def envP : Env := ⟨4, [(0, 1), (1, 0)], [(0, 1), (1, 0)]⟩
def envR : Env := ⟨4, [(0, 0), (1, 1)], [(0, 0), (1, 1)]⟩
def ini (E : Env) : St := ⟨[], [], [], [E.ne], E.ne + 1⟩
def judge (E : Env) (G n : Nat) : Bool := run E (G+4) n (ini E) 0 false [] (G+4) []

end Aheui.Wall.Judge
