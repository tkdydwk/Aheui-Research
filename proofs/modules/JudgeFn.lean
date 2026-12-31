/-! # 사건만 보고 따지는 탐색
  여기에는 정의만 있다. 뜻과 증명은 `Judge` 에 있다.
  자리와 명령을 번호로 부른다. 아직 모르는 사건을 만나면 가능한 것을 모두 해 본다. 배치는 보지 않는다.
  커널이 직접 셈하므로 `bif`, `&&`, `||` 대신 `Bool.rec` 을 바로 쓴다(`ib`). 걸음 수가 몇 배 준다. -/
namespace Aheui.Wall.Judge
noncomputable section

/-- 어떤 자리의 다음 사건. d f: `ㅃ` 을 지나 출구 f. o t q: 명령 t 의 `타` 를 지나 자리 q. p t q0 q1: 명령 t 에서 하나를 꺼내고, 값의 종류에 따라 q0 이나 q1. -/
inductive Ev where
  | d (f : Nat)
  | o (t q : Nat)
  | p (t q0 q1 : Nat)

/-- c 이면 a, 아니면 b -/
notation:max "ib(" c ", " a ", " b ")" => Bool.rec (motive := fun _ => _) b a c
notation:max "an(" a ", " b ")" => Bool.rec (motive := fun _ => Bool) false b a
notation:max "or(" a ", " b ")" => Bool.rec (motive := fun _ => Bool) b true a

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

def look {α : Type} (k : Nat) (l : List (Nat × α)) : Option α := List.rec none (fun x _ ih => ib(Nat.beq x.1 k, some x.2, ih)) l
def has (k : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => or(Nat.beq x k, ih)) l
def mp {α β : Type} (f : α → β) (l : List α) : List β := List.rec [] (fun x _ ih => f x :: ih) l
/-- 모두 k 인가 -/
def al {α : Type} (k : α → Bool) (l : List α) : Bool := List.rec true (fun x _ ih => an(k x, ih)) l
def rp (p q x : Nat) : Nat := ib(Nat.beq x p, q, x)
def Ev.sp (p q : Nat) (e : Ev) : Ev := Ev.rec (motive := fun _ => Ev) (fun f => .d f) (fun t a => .o t (rp p q a)) (fun t a b => .p t (rp p q a) (rp p q b)) e
def Ev.sc (t u : Nat) (e : Ev) : Ev := Ev.rec (motive := fun _ => Ev) (fun f => .d f) (fun x a => .o (rp t u x) a) (fun x a b => .p (rp t u x) a b) e
/-- 자리 p 를 q 로 부른다. -/
def St.sp (p q : Nat) (S : St) : St := ⟨mp (fun x => (rp p q x.1, x.2.sp p q)) S.ev, mp (fun x => (x.1, rp p q x.2)) S.gt, mp (rp p q) S.dn, mp (rp p q) S.cx, S.nx⟩
/-- 명령 t 를 u 로 부른다. -/
def St.sc (t u : Nat) (S : St) : St := ⟨mp (fun x => (x.1, x.2.sc t u)) S.ev, mp (fun x => (rp t u x.1, x.2)) S.gt, S.dn, S.cx, S.nx⟩
/-- 자리 k 에 적힌 두 사건 -/
def dup2 (k : Nat) : List (Nat × Ev) → Option (Ev × Ev × List (Nat × Ev))
  | [] => none
  | x :: l => ib(Nat.beq x.1 k,
      match look k l with
      | some e' => some (x.2, e', l)
      | none => none,
      match dup2 k l with
      | some (a, b, r) => some (a, b, x :: r)
      | none => none)
/-- 같다고 알게 된 자리들을 합친다. 어긋나면 none 이다. -/
def unify (ne : Nat) : Nat → List (Nat × Nat) → St → Option St
  | 0, _, S => some S
  | _+1, [], S => some S
  | n+1, x :: r, S => ib(Nat.beq x.1 x.2, unify ne n r S,
      let lo := ib(Nat.ble x.1 x.2, x.1, x.2); let hi := ib(Nat.ble x.1 x.2, x.2, x.1)
      ib(Nat.ble (Nat.succ hi) ne, none,
        let S := S.sp hi lo; let r := mp (fun x => (rp hi lo x.1, rp hi lo x.2)) r
        match dup2 lo S.ev with
        | none => unify ne n r S
        | some (.d f, .d f', l) => ib(Nat.beq f f', unify ne n r ⟨l, S.gt, S.dn, S.cx, S.nx⟩, none)
        | some (.o t q, .o t' q', l) => unify ne n ((q, q') :: r) (St.sc t t' ⟨l, S.gt, S.dn, S.cx, S.nx⟩)
        | some (.p t a b, .p t' a' b', l) => unify ne n ((a, a') :: (b, b') :: r) (St.sc t t' ⟨l, S.gt, S.dn, S.cx, S.nx⟩)
        | some _ => none))
def uni (E : Env) (l : List (Nat × Nat)) (S : St) : List St := match unify E.ne 40 l S with | some S => [S] | none => []

/-- 자리 p 로 나온 명령 -/
inductive Src where
  | x (f : Nat)
  | o (t : Nat)
  | p (t q0 q1 : Nat)
def srcE (p : Nat) (ih : Option Src) (e : Ev) : Option Src := Ev.rec (motive := fun _ => Option Src) (fun _ => ih) (fun t q => ib(Nat.beq q p, some (.o t), ih)) (fun t a b => ib(Nat.beq a p, some (.p t a b), ib(Nat.beq b p, some (.p t a b), ih))) e
def srcL (p : Nat) (l : List (Nat × Ev)) : Option Src := List.rec none (fun x _ ih => srcE p ih x.2) l
def src (E : Env) (S : St) (p : Nat) : Option Src := ib(Nat.ble (Nat.succ p) E.ne, some (.x p), srcL p S.ev)
def gate (E : Env) (S : St) (e : Ev) : Option Nat := Ev.rec (motive := fun _ => Option Nat) (fun f => look f E.gd) (fun t _ => look t S.gt) (fun t _ _ => look t S.gt) e
/-- 아직 되짚어 보지 않은 자리: 자리, 사건, 나온 명령, 거꾸로 나간 자리 -/
def bad (E : Env) (S : St) : List (Nat × Ev) → Option (Nat × Ev × Src × Nat)
  | [] => none
  | x :: l => ib(has x.1 S.dn, bad E S l,
    match gate E S x.2 with
    | none => bad E S l
    | some u => match src E S x.1 with
      | none => bad E S l
      | some s => some (x.1, x.2, s, u))
/-- 번호가 모두 n 보다 작은가 -/
def Ev.free (n : Nat) (e : Ev) : Bool := Ev.rec (motive := fun _ => Bool) (fun _ => true) (fun t q => an(Nat.ble (Nat.succ t) n, Nat.ble (Nat.succ q) n)) (fun t a b => an(Nat.ble (Nat.succ t) n, an(Nat.ble (Nat.succ a) n, Nat.ble (Nat.succ b) n))) e
def St.free (S : St) (n : Nat) : Bool := an(al (fun x => an(Nat.ble (Nat.succ x.1) n, x.2.free n)) S.ev, an(al (fun x => an(Nat.ble (Nat.succ x.1) n, Nat.ble (Nat.succ x.2) n)) S.gt, al (fun x => Nat.ble (Nat.succ x) n) S.cx))
def fresh (E : Env) (S : St) : Bool := an(Nat.ble E.ne S.nx, S.free S.nx)
def St.put (S : St) (p : Nat) (e : Ev) (n : Nat) : St := ⟨(p, e) :: S.ev, S.gt, S.dn, S.cx, n⟩
def St.gts (S : St) (t u z v : Nat) : St := ⟨S.ev, (t, u) :: (z, v) :: S.gt, S.dn, S.cx, S.nx⟩

/-- 거꾸로 나간 자리 u 의 사건이 p 로 나온 명령 s 와 같은 글자일 때. o 는 u 에서 이미 아는 사건이다. -/
def goO (E : Env) (p t z q : Nat) (S : St) : List St := uni E [(p, q)] S ++ ib(Nat.beq t z, [], [S.gts t q z p])
def goP (E : Env) (t a b z a' b' : Nat) (S : St) : List St :=
  uni E [(a, a'), (b, b')] S ++ ib(Nat.beq t z, [], uni E [(a, b'), (b, a')] S ++ uni E [(a, b), (a', b')] (S.gts t a' z a))
def altB (E : Env) (S : St) (p u : Nat) (s : Src) (o : Option Ev) : List St :=
  match s with
  | .x f => match look f E.op with
    | none => []
    | some f' => match o with
      | none => [S.put u (.d f') S.nx]
      | some (.d f'') => ib(Nat.beq f' f'', [S], [])
      | some _ => []
  | .o t => match o with
    | none => goO E p t S.nx S.nx (S.put u (.o S.nx S.nx) (S.nx + 1))
    | some (.o z q) => goO E p t z q S
    | some _ => []
  | .p t a b => match o with
    | none => goP E t a b S.nx S.nx (S.nx + 1) (S.put u (.p S.nx S.nx (S.nx + 1)) (S.nx + 2))
    | some (.p z a' b') => goP E t a b z a' b' S
    | some _ => []
/-- 거꾸로 나간 자리 u 에서도 같은 명령에 이를 때 -/
def altA (E : Env) (S : St) (u : Nat) (e : Ev) : Option Ev → List St
  | none => [S.put u e S.nx]
  | some o => match o, e with
    | .o t q, .o t' q' => uni E [(q, q')] (S.sc t t')
    | .p t a b, .p t' a' b' => uni E [(a, a'), (b, b')] (S.sc t t')
    | .d f, .d f' => ib(Nat.beq f f', [S], [])
    | _, _ => []
def rev (E : Env) (S : St) (p : Nat) (e : Ev) (s : Src) (u : Nat) : List St :=
  ib(Nat.beq u p, [S], altA E S u e (look u S.ev) ++ altB E S p u s (look u S.ev))
def settle1 (E : Env) (k ih : St → Bool) (S : St) : Option (Nat × Ev × Src × Nat) → Bool
  | none => k S
  | some (p, e, s, u) => an(fresh E S, al ih (rev E ⟨S.ev, S.gt, p :: S.dn, S.cx, S.nx⟩ p e s u))
/-- 되짚을 것이 없을 때까지 되짚고 나서 k 를 한다. 새 번호가 쓰이지 않은 것도 확인한다. -/
def settle (E : Env) (k : St → Bool) (n : Nat) : St → Bool := Nat.rec (fun _ => false) (fun _ ih S => settle1 E k ih S (bad E S S.ev)) n

/-- 맴도는 자리의 목록 -/
def ringL (S : St) : Nat → List (Nat × Nat) → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, _, _ => none
  | _+1, [], L => some L
  | n+1, x :: r, L =>
    ib((match look x.1 L with | some i => Nat.ble i x.2 | none => false), ringL S n r L,
      match look x.1 S.ev with
      | none => none
      | some (.d f) => ringL S n ((f, x.2+1) :: r) (x :: L)
      | some (.o _ q) => ib(Nat.beq x.2 0, none, ringL S n ((q, x.2-2) :: r) (x :: L))
      | some (.p _ a b) => ringL S n ((a, x.2-1) :: (b, x.2-1) :: r) (x :: L))
def le' (L : List (Nat × Nat)) (p j : Nat) : Bool := match look p L with | some i => Nat.ble i j | none => false
/-- 목록이 닫혀 있고 `타` 에는 늘 여벌이 있는가 -/
def ringOk (S : St) (L : List (Nat × Nat)) : Bool := al (fun x => match look x.1 L, look x.1 S.ev with
  | some j, some (.d f) => le' L f (j+1)
  | some j, some (.o _ q) => an(Nat.ble 1 j, le' L q (j-2))
  | some j, some (.p _ a b) => an(le' L a (j-1), le' L b (j-1))
  | _, _ => false) L
def ringB (S : St) (p j : Nat) : Bool := match ringL S 40 [(p, j)] [] with | none => false | some L => an(ringOk S L, le' L p j)

def seen (f j : Nat) (l : List (Nat × Nat)) : Bool := List.rec false (fun x _ ih => or(an(Nat.beq x.1 f, Nat.ble x.2 j), ih)) l
/-- 되풀이의 자리 가운데 z 에서 a 이하로 이미 가정한 것이 있는가 -/
def hyp (q a : Nat) : List Nat → List Nat → Bool
  | z :: zs, b :: bs => or(an(Nat.beq z q, Nat.ble b a), hyp q a zs bs)
  | _, _ => false
/-- 지금 자리와 되풀이의 자리들을 cx 로 바꾼다. -/
def St.wc (S : St) (cx : List Nat) : St := ⟨S.ev, S.gt, S.dn, cx, S.nx⟩

abbrev Go := St → Nat → Bool → List (Nat × Nat) → Nat → List Nat → Bool
/-- 값 하나를 다 다루고 자리 q 로 왔다. -/
def fin (G : Nat) (ih : Go) (S : St) (zs bs : List Nat) (q a : Nat) : Bool :=
  or(Nat.ble G a, an(Nat.ble 4 a, or(hyp q a zs bs, an(ih (S.wc (q :: q :: zs)) 0 false [] a (a :: bs), ih (S.wc (q :: q :: zs)) 0 true [] a (a :: bs)))))
def runD (ih : Go) (S : St) (p : Nat) (zs : List Nat) (f j : Nat) (c : Bool) (vis : List (Nat × Nat)) (a : Nat) (bs : List Nat) : Bool :=
  or(seen f (j+1) vis, or(ringB S p j, ih (S.wc (f :: zs)) (j+1) c ((f, j+1) :: vis) a bs))
def runO (G : Nat) (ih : Go) (S : St) (zs : List Nat) (q : Nat) (c : Bool) (vis : List (Nat × Nat)) (bs : List Nat) : Nat → Nat → Bool
  | 0, a => fin G ih S zs bs q (a+1)
  | 1, a => fin G ih S zs bs q a
  | j+2, a+1 => ih (S.wc (q :: zs)) j c vis a bs
  | _+2, 0 => false
def runP (G : Nat) (ih : Go) (S : St) (zs : List Nat) (q : Nat) (c : Bool) (vis : List (Nat × Nat)) (a : Nat) (bs : List Nat) : Nat → Bool
  | 0 => fin G ih S zs bs q (a+1)
  | j+1 => ih (S.wc (q :: zs)) j c vis a bs
/-- n 보다 작은 f 마다 -/
def exB (k : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun f ih => an(ih, k f)) n
def runN (E : Env) (S : St) (p j : Nat) (vis : List (Nat × Nat)) (k : St → Bool) : Bool :=
  an(fresh E S, an(settle E k 60 (S.put p (.o S.nx S.nx) (S.nx + 1)), an(settle E k 60 (S.put p (.p S.nx S.nx (S.nx + 1)) (S.nx + 2)),
    exB (fun f => or(seen f (j+1) vis, settle E k 60 (S.put p (.d f) S.nx))) E.ne)))
def runE (E : Env) (G : Nat) (ih : Go) (S : St) (p : Nat) (zs : List Nat) (j : Nat) (c : Bool) (vis : List (Nat × Nat)) (a : Nat) (bs : List Nat) : Option Ev → Bool
  | some (.d f) => runD ih S p zs f j c vis a bs
  | some (.o _ q) => runO G ih S zs q c vis bs j a
  | some (.p _ q0 q1) => runP G ih S zs ib(c, q1, q0) c vis a bs j
  | none => runN E S p j vis fun S => ih S j c vis a bs
def step (E : Env) (G : Nat) (ih : Go) (S : St) (j : Nat) (c : Bool) (vis : List (Nat × Nat)) (a : Nat) (bs : List Nat) : List Nat → Bool
  | [] => false
  | p :: zs => runE E G ih S p zs j c vis a bs (look p S.ev)
/-- 값 하나를 다룬다. j 는 여벌, c 는 값의 종류, vis 는 지난 출구, a 는 앞으로 늘어도 되는 양 + 4, bs 는 되풀이의 자리마다 가정한 양 + 4 이다. G + 4 까지는 늘 괜찮다. -/
def run (E : Env) (G n : Nat) : Go := Nat.rec (fun _ _ _ _ _ _ => false) (fun _ ih S j c vis a bs => step E G ih S j c vis a bs S.cx) n

/-- 출구가 넷: 0 과 1 은 한 칸 걸음으로 왼쪽과 오른쪽, 2 와 3 은 두 칸 걸음. `ㅃ` 이 지나보낼 때와 되돌릴 때 -/
def envP : Env := ⟨4, [(0, 1), (1, 0)], [(0, 1), (1, 0)]⟩
def envR : Env := ⟨4, [(0, 0), (1, 1)], [(0, 0), (1, 1)]⟩
def ini (E : Env) : St := ⟨[], [], [], [E.ne], E.ne + 1⟩
def judge (E : Env) (G n : Nat) : Bool := run E (G+4) n (ini E) 0 false [] (G+4) []

end
end Aheui.Wall.Judge
