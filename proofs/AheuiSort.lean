/-
  아희로 수 정렬하기(BOJ 2750) — 상한과 하한의 형식 증명

  Lean 4.28.0, 외부 라이브러리 없음.  확인:  lean AheuiSort.lean
  (1분 남짓, 메모리 약 2 GB. 끝에 각 정리가 쓰는 공리가 출력된다. sorry 와 native_decide 는 쓰지 않는다.)

  주요 정리
    lower6, lower7, lower8   모든 풀이에 대한 글자 수 하한 (6 / 밯 없이 7 / 밯 없이 망을 쓰면 8)
    code23_solves            코드 1 (한글 23자 + 줄바꿈 2개) 이 모든 유효한 입력을 정렬한다
    code23_exit              … 정확히 정답만 출력하고 종료 코드 0 으로 끝난다
    codeB_both               코드 2 (한글 23자 + 줄바꿈 2개) 는 크기를 옛 방식으로 세는 판(1.2.2-24)에서도 옳다
    codeC_both               코드 3 (한글 24자 + 줄바꿈 2개) 도 두 판에서 모두 옳다
    code22_both              코드 4 (한글 22자 + 줄바꿈 2개) 도 두 판에서 모두 옳다
    code21_exit              코드 5 (한글 21자 + 줄바꿈 4개 + 빈칸 2개) 는 명세대로 세는 기계에서 옳다
    code21b_exit             코드 6 (한글 21자 + 줄바꿈 4개 + 빈칸 3개) 도 명세대로 세는 기계에서 옳다
    flow_exact               코드 1 과 같은 흐름도를 구현하고 글자를 겸용하지 않는 코드의 최소 길이 = 25
    kinds_exact6             필요한 명령 종류 수의 최솟값 = 6
    kinds_exact7             밯 을 쓰지 않을 때의 최솟값 = 7
-/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false


/- ════════ 1. 의미론과 문제 명세 ════════ -/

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


/- ════════ 2-1. 하한: 공통 보조정리 ════════ -/

/-! 공통 보조정리와 "두 실행을 나란히 돌리는" 논법 -/
namespace Aheui

/-- 줄바꿈의 개수 -/
def nl (l : List Char) : Nat := l.count '\n'

theorem nl_nil : nl [] = 0 := rfl
theorem nl_append (a b : List Char) : nl (a ++ b) = nl a + nl b := List.count_append
theorem nl_le (l : List Char) : nl l ≤ l.length := List.count_le_length

theorem digit_ne (k : Nat) : digit k ≠ '\n' := by
  unfold digit; split <;> decide

theorem nl_digit (k : Nat) : nl [digit k] = 0 := by
  have := digit_ne k
  simp [nl, this]

theorem nl_showNatAux (f n : Nat) : nl (showNatAux f n) = 0 := by
  induction f generalizing n with
  | zero => simp only [showNatAux]; exact nl_digit _
  | succ f ih =>
    simp only [showNatAux]; split
    · exact nl_digit _
    · rw [nl_append, ih, nl_digit]

theorem nl_showInt (v : Int) : nl (showInt v) = 0 := by
  cases v with
  | ofNat n => exact nl_showNatAux _ _
  | negSucc n =>
    have h := nl_showNatAux (n+1) (n+1)
    simp only [showInt, showNat, nl, List.count_cons] at *
    simp [h]

/-! ### 코드에 있는 명령만 실행된다 -/

theorem isHangul_of_op {c : Char} (h : opOf c ≠ .nop) : isHangul c = true := by
  by_cases hc : isHangul c = true
  · exact hc
  · exfalso; apply h; unfold opOf; simp [hc]

theorem mem_rows {src : List Char} : ∀ {l c}, l ∈ rows src → c ∈ l → c ∈ src := by
  induction src with
  | nil => intro l c h1 h2; simp [rows] at h1; subst h1; cases h2
  | cons a cs ih =>
    intro l c h1 h2
    unfold rows at h1
    split at h1
    · rcases List.mem_cons.1 h1 with h | h
      · subst h; cases h2
      · exact List.mem_cons_of_mem _ (ih h h2)
    · split at h1
      · simp at h1; subst h1; simp at h2; simp [h2]
      · rename_i l' ls heq
        rcases List.mem_cons.1 h1 with h | h
        · subst h
          rcases List.mem_cons.1 h2 with h | h
          · simp [h]
          · exact List.mem_cons_of_mem _ (ih (by rw [heq]; exact List.mem_cons_self) h)
        · exact List.mem_cons_of_mem _ (ih (by rw [heq]; exact List.mem_cons_of_mem _ h) h2)

theorem fetch_uses (src : List Char) (k : Ctl) :
    fetch (rows src) k = .nop ∨ Uses src (fetch (rows src) k) := by
  unfold fetch cellAt
  cases h : (rows src)[k.r]? with
  | none => left; rfl
  | some l =>
    simp only
    cases h2 : l[k.c]? with
    | none => left; rfl
    | some ch =>
      right
      exact ⟨ch, mem_rows (List.mem_of_getElem? h) (List.mem_of_getElem? h2), rfl⟩

/-- 쓰인 서로 다른 명령의 개수 ≤ 한글 글자 수 -/
theorem count_ops (src : List Char) (L : List Op) (hn : L.Nodup)
    (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) : L.length ≤ hangulCount src := by
  have aux : ∀ (L M : List Op), L.Nodup → (∀ o ∈ L, o ∈ M) → L.length ≤ M.length := by
    intro L
    induction L with
    | nil => intro M _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro M hn hs
      have ha : a ∈ M := hs a List.mem_cons_self
      have hn' := List.nodup_cons.1 hn
      have := ih (M.erase a) hn'.2 (by
        intro o ho
        have hne : o ≠ a := fun e => hn'.1 (e ▸ ho)
        exact (List.mem_erase_of_ne hne).2 (hs o (List.mem_cons_of_mem _ ho)))
      rw [List.length_erase_of_mem ha] at this
      have : 0 < M.length := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega
  have h := aux L ((src.filter isHangul).map opOf) hn (by
    intro o ho
    obtain ⟨h1, c, hc, he⟩ := hu o ho
    exact List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, isHangul_of_op (he ▸ h1)⟩, he⟩)
  simpa [hangulCount] using h

/-! ### 한 실행의 불변식: 줄바꿈이 출력되지 않는 경우 -/

/-- 모든 저장값이 P 를 만족하고 남은 입력이 J 에 있다. -/
structure Inv (P : Int → Prop) (J : List Char → Prop) (m : Mem) : Prop where
  sto : ∀ i, ∀ v ∈ m.sto i, P v
  last : P m.last
  inp : J m.inp

theorem mem_ins {i : Nat} {v x : Int} {l : List Int} (h : x ∈ ins i v l) : x = v ∨ x ∈ l := by
  unfold ins at h; split at h
  · rcases List.mem_append.1 h with h | h
    · exact Or.inr h
    · left; simpa using h
  · exact List.mem_cons.1 h

theorem Inv.set {P J m} (h : Inv P J m) (i : Nat) (l : List Int) (hl : ∀ v ∈ l, P v) :
    Inv P J (m.set i l) := by
  refine ⟨?_, h.last, h.inp⟩
  intro j v hv
  simp only [Mem.set] at hv
  split at hv
  · exact hl v hv
  · exact h.sto j v hv

theorem Inv.push {P J m} (h : Inv P J m) (i : Nat) (v : Int) (hv : P v) :
    Inv P J (m.push i v) := by
  have h1 := h.set i (ins i v (m.sto i)) (by
    intro x hx
    rcases mem_ins hx with e | e
    · exact e ▸ hv
    · exact h.sto i x e)
  refine ⟨h1.sto, ?_, h.inp⟩
  simp only [Mem.push]; split
  · exact hv
  · exact h.last

def binFun (w : Int → Int) : Op → Option (Int → Int → Option Int)
  | .add => some fun b a => some (w (b + a))
  | .mul => some fun b a => some (w (b * a))
  | .sub => some fun b a => some (w (b - a))
  | .div => some fun b a => if a = 0 then none else some (w (b.fdiv a))
  | .mod => some fun b a => if a = 0 then none else some (w (b.fmod a))
  | .cmp => some fun b a => some (if a ≤ b then 1 else 0)
  | _ => none

theorem exec_bin {w o f} (h : binFun w o = some f) (m : Mem) : exec w o m = bin f m := by
  cases o <;> simp [binFun] at h <;> subst h <;> rfl

/-- 명령 o 가 불변식을 지키기 위한 조건 -/
structure OK1 (w : Int → Int) (P : Int → Prop) (J : List Char → Prop) (o : Op) : Prop where
  bin : ∀ f, binFun w o = some f → ∀ b a v, P b → P a → f b a = some v → P v
  push : ∀ n, o = .push n → P (n : Int)
  num : o = .readNum → ∀ i v r, J i → parseNum i = some (v, r) → P v ∧ J r
  rch : o = .readChr → P (-1) ∧ ∀ c r, J (c :: r) → P (c.toNat : Int) ∧ J r
  prc : o = .printChr → ∀ v, P v → chr v ≠ '\n'

theorem exec_inv {w P J o m f out m'} (hok : OK1 w P J o) (h : Inv P J m)
    (he : exec w o m = .ok f out m') : nl out = 0 ∧ Inv P J m' := by
  cases hb : binFun w o with
  | some g =>
    rw [exec_bin hb] at he
    unfold bin at he
    split at he
    · rename_i a b l hl
      split at he
      · cases he
      · rename_i v hv
        cases he
        refine ⟨rfl, h.set _ _ ?_⟩
        have hm := h.sto m.sel; rw [hl] at hm
        intro x hx
        rcases mem_ins hx with e | e
        · subst e; exact hok.bin g hb b a _ (hm b (by simp)) (hm a (by simp)) hv
        · exact hm x (by simp [e])
    · cases he; exact ⟨rfl, h⟩
  | none =>
    cases o <;> simp [binFun] at hb <;> simp only [exec] at he
    case nop => cases he; exact ⟨rfl, h⟩
    case halt => cases he
    case br =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        exact ⟨rfl, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
    case pop =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        exact ⟨rfl, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
    case printNum =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        exact ⟨nl_showInt _, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
    case printChr =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        refine ⟨?_, h.set _ _ fun x hx => h.sto m.sel x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
        have := hok.prc rfl a (h.sto m.sel a (by rw [hl]; exact List.mem_cons_self))
        simp [nl, this]
    case push n => cases he; exact ⟨rfl, h.push _ _ (hok.push n rfl)⟩
    case readNum =>
      split at he
      · cases he
      · rename_i v r hp
        cases he
        have ⟨h1, h2⟩ := hok.num rfl _ _ _ h.inp hp
        exact ⟨rfl, Inv.push (m := { m with inp := r }) ⟨h.sto, h.last, h2⟩ _ _ h1⟩
    case readChr =>
      have ⟨h1, h2⟩ := hok.rch rfl
      split at he <;> cases he
      · exact ⟨rfl, h.push _ _ h1⟩
      · rename_i c r hi
        have ⟨h3, h4⟩ := h2 c r (hi ▸ h.inp)
        exact ⟨rfl, Inv.push (m := { m with inp := r }) ⟨h.sto, h.last, h4⟩ _ _ h3⟩
    case dup =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        have hm := h.sto m.sel; rw [hl] at hm
        refine ⟨rfl, h.set _ _ fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with e | e
        · subst e; split
          · exact h.last
          · exact hm a (by simp)
        · exact hm x e
    case swap =>
      split at he <;> cases he
      · rename_i a b l hl
        have hm := h.sto m.sel; rw [hl] at hm
        refine ⟨rfl, h.set _ _ fun x hx => hm x ?_⟩
        simp at hx ⊢; rcases hx with e | e | e <;> simp [e]
      · exact ⟨rfl, h⟩
    case sel i => cases he; exact ⟨rfl, h.sto, h.last, h.inp⟩
    case mov i =>
      split at he <;> cases he
      · exact ⟨rfl, h⟩
      · rename_i a l hl
        have hm := h.sto m.sel; rw [hl] at hm
        exact ⟨rfl, (h.set _ _ fun x hx => hm x (List.mem_cons_of_mem _ hx)).push _ _ (hm a (by simp))⟩

theorem eval_inv {w g P J} (hok : ∀ k, OK1 w P J (fetch g k)) :
    ∀ n k m out, Inv P J m → eval w g n k m = some out → nl out = 0 := by
  intro n
  induction n with
  | zero => intro k m out _ h; simp [eval] at h
  | succ n ih =>
    intro k m out hi h
    simp only [eval] at h
    split at h
    · cases h; rfl
    · cases h
    · rename_i f o m' he
      have ⟨h1, h2⟩ := exec_inv (hok k) hi he
      cases h3 : eval w g n (next g k f) m' with
      | none => rw [h3] at h; cases h
      | some o' =>
        rw [h3] at h; cases h
        rw [nl_append, h1, ih _ _ _ h2 h3]

/-! ### 두 실행의 보조 맞추기 -/

inductive All2 (V : Int → Int → Prop) : List Int → List Int → Prop
  | nil : All2 V [] []
  | cons {a b l l'} : V a b → All2 V l l' → All2 V (a :: l) (b :: l')

theorem All2.snoc {V a b} (h : V a b) : ∀ {l l'}, All2 V l l' → All2 V (l ++ [a]) (l' ++ [b])
  | _, _, .nil => .cons h .nil
  | _, _, .cons h1 h2 => .cons h1 (h2.snoc h)

theorem All2.ins {V a b l l'} (i : Nat) (h : V a b) (hl : All2 V l l') :
    All2 V (Aheui.ins i a l) (Aheui.ins i b l') := by
  unfold Aheui.ins; split
  · exact hl.snoc h
  · exact .cons h hl

structure Pair (V : Int → Int → Prop) (J : List Char → List Char → Prop) (m m' : Mem) : Prop where
  sel : m.sel = m'.sel
  sto : ∀ i, All2 V (m.sto i) (m'.sto i)
  last : V m.last m'.last
  inp : J m.inp m'.inp

theorem Pair.set {V J m m'} (h : Pair V J m m') (i : Nat) {l l'} (hl : All2 V l l') :
    Pair V J (m.set i l) (m'.set i l') := by
  refine ⟨h.sel, ?_, h.last, h.inp⟩
  intro j; simp only [Mem.set]; split
  · exact hl
  · exact h.sto j

theorem Pair.push {V J m m'} (h : Pair V J m m') (i : Nat) {v v'} (hv : V v v') :
    Pair V J (m.push i v) (m'.push i v') := by
  have h1 := h.set i ((h.sto i).ins i hv)
  refine ⟨h1.sel, h1.sto, ?_, h.inp⟩
  simp only [Mem.push]; split
  · exact hv
  · exact h.last

/-- 두 실행의 한 걸음이 어울린다: 같은 갈래로 가고, 둘째의 줄바꿈 수 ≤ 첫째의 출력 길이 -/
def Compat (R : Mem → Mem → Prop) : Eff → Eff → Prop
  | .stuck, _ => True
  | _, .stuck => True
  | .halt, .halt => True
  | .ok f o m, .ok f' o' m' => f = f' ∧ nl o' ≤ o.length ∧ R m m'
  | _, _ => False

structure OK2 (w : Int → Int) (V : Int → Int → Prop) (J : List Char → List Char → Prop) (o : Op) : Prop where
  bin : ∀ f, binFun w o = some f → ∀ b a b' a' v v', V b b' → V a a' →
    f b a = some v → f b' a' = some v' → V v v'
  br : o = .br → ∀ a a', V a a' → (a = 0 ↔ a' = 0)
  push : ∀ n, o = .push n → V (n : Int) (n : Int)
  num : o = .readNum → ∀ i i' v v' r r', J i i' → parseNum i = some (v, r) →
    parseNum i' = some (v', r') → V v v' ∧ J r r'
  rch : o = .readChr → V (-1) (-1) ∧
    (∀ c r, J (c :: r) [] → V (c.toNat : Int) (-1) ∧ J r []) ∧
    (∀ c r, J [] (c :: r) → V (-1) (c.toNat : Int) ∧ J [] r) ∧
    (∀ c r c' r', J (c :: r) (c' :: r') → V (c.toNat : Int) (c'.toNat : Int) ∧ J r r')

theorem exec_pair {w V J o m m'} (hok : OK2 w V J o) (h : Pair V J m m') :
    Compat (Pair V J) (exec w o m) (exec w o m') := by
  have hs := h.sto m.sel
  cases hb : binFun w o with
  | some g =>
    rw [exec_bin hb, exec_bin hb]
    unfold bin
    rw [← h.sel]
    generalize he1 : m.sto m.sel = L at hs
    generalize he2 : m'.sto m.sel = L' at hs
    cases hs with
    | nil => exact ⟨rfl, Nat.zero_le _, h⟩
    | @cons a a' _ _ h1 t1 =>
      cases t1 with
      | nil => exact ⟨rfl, Nat.zero_le _, h⟩
      | @cons b b' l l' h2 t2 =>
        simp only
        cases e1 : g b a with
        | none => cases g b' a' <;> trivial
        | some v =>
          cases e2 : g b' a' with
          | none => trivial
          | some v' =>
            exact ⟨rfl, Nat.zero_le _, h.set _ (t2.ins _ (hok.bin g hb _ _ _ _ _ _ h2 h1 e1 e2))⟩
  | none =>
    cases o <;> simp [binFun] at hb <;> simp only [exec]
    case nop => exact ⟨rfl, Nat.zero_le _, h⟩
    case halt => trivial
    case push n => rw [← h.sel]; exact ⟨rfl, Nat.zero_le _, h.push _ (hok.push n rfl)⟩
    case sel i => exact ⟨rfl, Nat.zero_le _, rfl, h.sto, h.last, h.inp⟩
    case readNum =>
      cases e1 : parseNum m.inp with
      | none => trivial
      | some p =>
        cases e2 : parseNum m'.inp with
        | none => trivial
        | some p' =>
          obtain ⟨v, r⟩ := p; obtain ⟨v', r'⟩ := p'
          have ⟨h1, h2⟩ := hok.num rfl _ _ _ _ _ _ h.inp e1 e2
          simp only [← h.sel]
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := {m with inp := r}) (m' := ⟨m.sel, m'.sto, m'.last, r'⟩)
            ⟨rfl, h.sto, h.last, h2⟩ _ h1⟩
    case readChr =>
      have ⟨h1, h2, h3, h4⟩ := hok.rch rfl
      have hi := h.inp
      rw [← h.sel]
      cases e1 : m.inp with
      | nil =>
        cases e2 : m'.inp with
        | nil => exact ⟨rfl, Nat.zero_le _, h.push _ h1⟩
        | cons c' r' =>
          rw [e1, e2] at hi
          have ⟨a, b⟩ := h3 _ _ hi
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := m) (m' := ⟨m.sel, m'.sto, m'.last, r'⟩)
            ⟨rfl, h.sto, h.last, by rw [e1]; exact b⟩ _ a⟩
      | cons c r =>
        cases e2 : m'.inp with
        | nil =>
          rw [e1, e2] at hi
          have ⟨a, b⟩ := h2 _ _ hi
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := {m with inp := r}) (m' := m')
            ⟨h.sel, h.sto, h.last, by rw [e2]; exact b⟩ _ a⟩
        | cons c' r' =>
          rw [e1, e2] at hi
          have ⟨a, b⟩ := h4 _ _ _ _ hi
          exact ⟨rfl, Nat.zero_le _, Pair.push (m := {m with inp := r}) (m' := ⟨m.sel, m'.sto, m'.last, r'⟩)
            ⟨rfl, h.sto, h.last, b⟩ _ a⟩
    all_goals
      rw [← h.sel]
      generalize he1 : m.sto m.sel = L at hs
      generalize he2 : m'.sto m.sel = L' at hs
      cases hs with
      | nil => exact ⟨rfl, Nat.zero_le _, h⟩
      | cons h1 t1 => ?_
    case br.cons =>
      refine ⟨?_, Nat.zero_le _, h.set _ t1⟩
      have := hok.br rfl _ _ h1
      simp [this]
    case pop.cons => exact ⟨rfl, Nat.zero_le _, h.set _ t1⟩
    case printNum.cons => exact ⟨rfl, by rw [nl_showInt]; exact Nat.zero_le _, h.set _ t1⟩
    case printChr.cons => exact ⟨rfl, nl_le _, h.set _ t1⟩
    case dup.cons =>
      refine ⟨rfl, Nat.zero_le _, h.set _ (.cons ?_ (.cons h1 t1))⟩
      split
      · exact h.last
      · exact h1
    case swap.cons =>
      cases t1 with
      | nil => exact ⟨rfl, Nat.zero_le _, h⟩
      | cons h2 t2 => exact ⟨rfl, Nat.zero_le _, h.set _ (.cons h2 (.cons h1 t2))⟩
    case mov.cons i _ _ _ _ => exact ⟨rfl, Nat.zero_le _, (h.set _ t1).push _ h1⟩

theorem eval_pair {w g V J} (hok : ∀ k, OK2 w V J (fetch g k)) :
    ∀ n n' k m m' out out', Pair V J m m' → eval w g n k m = some out →
      eval w g n' k m' = some out' → nl out' ≤ out.length := by
  intro n
  induction n with
  | zero => intro n' k m m' out out' _ h; simp [eval] at h
  | succ n ih =>
    intro n' k m m' out out' hp h h'
    cases n' with
    | zero => simp [eval] at h'
    | succ n' =>
      have hc := exec_pair (hok k) hp
      simp only [eval] at h h'
      cases e1 : exec w (fetch g k) m with
      | halt =>
        cases e2 : exec w (fetch g k) m' with
        | halt => rw [e1] at h; rw [e2] at h'; cases h; cases h'; exact Nat.zero_le _
        | stuck => rw [e2] at h'; cases h'
        | ok => rw [e1, e2] at hc; exact hc.elim
      | stuck => rw [e1] at h; cases h
      | ok f o m1 =>
        cases e2 : exec w (fetch g k) m' with
        | halt => rw [e1, e2] at hc; exact hc.elim
        | stuck => rw [e2] at h'; cases h'
        | ok f' o' m1' =>
          rw [e1, e2] at hc
          obtain ⟨hf, ho, hr⟩ := hc
          subst hf
          rw [e1] at h; rw [e2] at h'
          simp only at h h'
          cases h3 : eval w g n (next g k f) m1 with
          | none => rw [h3] at h; cases h
          | some x =>
            cases h4 : eval w g n' (next g k f) m1' with
            | none => rw [h4] at h'; cases h'
            | some x' =>
              rw [h3] at h; rw [h4] at h'; cases h; cases h'
              have := ih _ _ _ _ _ _ hr h3 h4
              rw [nl_append, List.length_append]; omega

end Aheui


/- ════════ 2-2. 하한: ㅃ(중복)이 필요하다 ════════ -/

/-!
  ㅃ(복제) 없이는 정렬할 수 없다.
  y ∈ {1,3,4} 만 다른 세 입력 "2 2 y" 를 나란히 실행한다. 복제가 없으면 y 에 의존하는 값은
  언제나 한 자리에만 있고, 그 값은 (가) 한 번 출력되거나 (나) ㅊ 으로 한 번 검사되고 사라진다.
-/
namespace Aheui

abbrev K := Fin 3

/-! ### last(통로의 마지막 값)만 다른 두 상태는 같은 출력을 낸다 -/

structure Same (m m' : Mem) : Prop where
  sel : m.sel = m'.sel
  inp : m.inp = m'.inp
  sto : ∀ i, m.sto i = m'.sto i

def EffSame : Eff → Eff → Prop
  | .halt, .halt => True
  | .stuck, .stuck => True
  | .ok f o m, .ok f' o' m' => f = f' ∧ o = o' ∧ Same m m'
  | _, _ => False

theorem Same.set {m m'} (h : Same m m') (i l) : Same (m.set i l) (m'.set i l) :=
  ⟨h.sel, h.inp, fun j => by simp only [Mem.set]; split; rfl; exact h.sto j⟩

theorem Same.push {m m'} (h : Same m m') (i v) : Same (m.push i v) (m'.push i v) := by
  have h1 := h.set i (ins i v (m.sto i))
  refine ⟨h1.sel, h1.inp, ?_⟩
  intro j; have := h1.sto j
  simp only [Mem.push, Mem.set, h.sto i] at this ⊢; exact this

theorem exec_same {w o m m'} (hd : o ≠ .dup) (h : Same m m') :
    EffSame (exec w o m) (exec w o m') := by
  have hs := h.sto m.sel
  cases hb : binFun w o with
  | some g =>
    rw [exec_bin hb, exec_bin hb]
    unfold bin
    rw [← h.sel, ← hs]
    split
    · split
      · trivial
      · exact ⟨rfl, rfl, h.set _ _⟩
    · exact ⟨rfl, rfl, h⟩
  | none =>
    cases o <;> simp [binFun] at hb <;> simp only [exec]
    case dup => exact absurd rfl hd
    case nop => exact ⟨rfl, rfl, h⟩
    case halt => trivial
    case push n => rw [← h.sel]; exact ⟨rfl, rfl, h.push _ _⟩
    case sel i => exact ⟨rfl, rfl, rfl, h.inp, h.sto⟩
    case readNum =>
      rw [← h.inp]
      cases parseNum m.inp with
      | none => trivial
      | some p =>
        rw [← h.sel]
        exact ⟨rfl, rfl, Same.push (m := {m with inp := p.2}) (m' := ⟨m.sel, m'.sto, m'.last, p.2⟩)
          ⟨rfl, rfl, h.sto⟩ _ _⟩
    case readChr =>
      rw [← h.inp, ← h.sel]
      cases m.inp with
      | nil => exact ⟨rfl, rfl, h.push _ _⟩
      | cons c r =>
        exact ⟨rfl, rfl, Same.push (m := {m with inp := r}) (m' := ⟨m.sel, m'.sto, m'.last, r⟩)
          ⟨rfl, rfl, h.sto⟩ _ _⟩
    all_goals
      rw [← h.sel, ← hs]
      cases m.sto m.sel with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons a l => ?_
    case swap.cons =>
      cases l with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons b l => exact ⟨rfl, rfl, h.set _ _⟩
    case mov.cons => exact ⟨rfl, rfl, (h.set _ _).push _ _⟩
    all_goals exact ⟨rfl, rfl, h.set _ _⟩

theorem eval_same {w g} (hd : ∀ k, fetch g k ≠ .dup) : ∀ n n' k m m' out out', Same m m' →
    eval w g n k m = some out → eval w g n' k m' = some out' → out = out' := by
  intro n
  induction n with
  | zero => intro n' k m m' out out' _ h; simp [eval] at h
  | succ n ih =>
    intro n' k m m' out out' hp h h'
    cases n' with
    | zero => simp [eval] at h'
    | succ n' =>
      have hc := exec_same (w := w) (hd k) hp
      simp only [eval] at h h'
      cases e1 : exec w (fetch g k) m with
      | halt =>
        cases e2 : exec w (fetch g k) m' <;> rw [e1, e2] at hc <;> try exact hc.elim
        rw [e1] at h; rw [e2] at h'; cases h; cases h'; rfl
      | stuck => rw [e1] at h; cases h
      | ok f o m1 =>
        cases e2 : exec w (fetch g k) m' with
        | halt => rw [e1, e2] at hc; exact hc.elim
        | stuck => rw [e2] at h'; cases h'
        | ok f' o' m1' =>
          rw [e1, e2] at hc
          obtain ⟨hf, ho, hr⟩ := hc
          subst hf; subst ho
          rw [e1] at h; rw [e2] at h'
          simp only at h h'
          cases h3 : eval w g n (next g k f) m1 with
          | none => rw [h3] at h; cases h
          | some x =>
            cases h4 : eval w g n' (next g k f) m1' with
            | none => rw [h4] at h'; cases h'
            | some x' =>
              rw [h3] at h; rw [h4] at h'; cases h; cases h'
              rw [ih _ _ _ _ _ _ hr h3 h4]

/-! ### 세 실행의 묶음 -/

/-- i 번 저장 공간만 빼고 모두 같다 -/
structure Off (i : Nat) (ms : K → Mem) : Prop where
  sel : ∀ a b, (ms a).sel = (ms b).sel
  inp : ∀ a b, (ms a).inp = (ms b).inp
  sto : ∀ j, j ≠ i → ∀ a b, (ms a).sto j = (ms b).sto j

/-- 딱 한 자리만 다른 리스트의 묶음 -/
def HList (F : K → List Int) : Prop :=
  ∃ (pre post : List Int) (v : K → Int), ∀ k, F k = pre ++ v k :: post

def Hole (ms : K → Mem) : Prop := ∃ i, Off i ms ∧ HList (fun k => (ms k).sto i)

def AllSame (ms : K → Mem) : Prop := ∀ a b, Same (ms a) (ms b)

/-- y 만 다른 세 입력 -/
def I : K → List Char
  | 0 => ['2','\n','2','\n','1','\n']
  | 1 => ['2','\n','2','\n','3','\n']
  | 2 => ['2','\n','2','\n','4','\n']

/-- y 를 아직 읽지 않은 상태 -/
def Unread (ms : K → Mem) : Prop :=
  (∀ a b, (ms a).sel = (ms b).sel) ∧ (∀ j a b, (ms a).sto j = (ms b).sto j) ∧
  ∃ p, p < 5 ∧ ∀ k, (ms k).inp = (I k).drop p

theorem AllSame.off {ms} (h : AllSame ms) (i : Nat) : Off i ms :=
  ⟨fun a b => (h a b).sel, fun a b => (h a b).inp, fun j _ a b => (h a b).sto j⟩

theorem Off.set {i ms} (h : Off i ms) (l : List Int) : AllSame (fun k => (ms k).set i l) := by
  intro a b
  refine ⟨h.sel a b, h.inp a b, ?_⟩
  intro j; simp only [Mem.set]; split
  · rfl
  · rename_i hj; exact h.sto j hj a b

theorem Off.setH {i ms} (h : Off i ms) {F} (hF : HList F) : Hole (fun k => (ms k).set i (F k)) := by
  refine ⟨i, ⟨h.sel, h.inp, ?_⟩, ?_⟩
  · intro j hj a b; simp only [Mem.set, if_neg hj]; exact h.sto j hj a b
  · obtain ⟨p, q, v, hv⟩ := hF
    exact ⟨p, q, v, fun k => by simp only [Mem.set, if_pos]; exact hv k⟩

theorem HList.ins {F} (h : HList F) (i : Nat) (a : Int) : HList (fun k => Aheui.ins i a (F k)) := by
  obtain ⟨p, q, v, hv⟩ := h
  by_cases hi : i = 21
  · exact ⟨p, q ++ [a], v, fun k => by simp [Aheui.ins, hi, hv k]⟩
  · exact ⟨a :: p, q, v, fun k => by simp [Aheui.ins, hi, hv k]⟩

theorem hlist_ins (i : Nat) (v : K → Int) (l : List Int) : HList (fun k => Aheui.ins i (v k) l) := by
  by_cases hi : i = 21
  · exact ⟨l, [], v, fun k => by simp [Aheui.ins, hi]⟩
  · exact ⟨[], l, v, fun k => by simp [Aheui.ins, hi]⟩

/-- 공통 저장 공간 s 를 공통 값으로 바꿔도 구멍은 그대로 -/
theorem Hole.set_ne {i ms} (h : Off i ms) (hF : HList (fun k => (ms k).sto i)) {s} (hs : s ≠ i)
    (l : List Int) : Off i (fun k => (ms k).set s l) ∧ HList (fun k => ((ms k).set s l).sto i) := by
  refine ⟨⟨h.sel, h.inp, ?_⟩, ?_⟩
  · intro j hj a b; simp only [Mem.set]; split
    · rfl
    · exact h.sto j hj a b
  · have : i ≠ s := fun e => hs e.symm
    simpa only [Mem.set, if_neg this] using hF

theorem Hole.congr {ms ms' : K → Mem} (h : Hole ms) (h1 : ∀ k, (ms' k).sel = (ms k).sel)
    (h2 : ∀ k, (ms' k).inp = (ms k).inp) (h3 : ∀ k j, (ms' k).sto j = (ms k).sto j) : Hole ms' := by
  obtain ⟨i, ho, p, q, v, hv⟩ := h
  exact ⟨i, ⟨fun a b => by rw [h1, h1]; exact ho.sel a b, fun a b => by rw [h2, h2]; exact ho.inp a b,
    fun j hj a b => by rw [h3, h3]; exact ho.sto j hj a b⟩, p, q, v, fun k => by simp only [h3]; exact hv k⟩

/-- 구멍 상태에 공통 값을 넣기 -/
theorem Hole.push {ms} (h : Hole ms) (t : Nat) (a : Int) : Hole (fun k => (ms k).push t a) := by
  obtain ⟨i, ho, hF⟩ := h
  by_cases ht : t = i
  · subst ht
    exact (ho.setH (hF.ins t a)).congr (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · have h1 := Hole.set_ne ho hF ht (ins t a ((ms 0).sto t))
    exact Hole.congr ⟨i, h1.1, h1.2⟩ (fun _ => rfl) (fun _ => rfl)
      (fun k j => by simp only [Mem.push, Mem.set]; rw [ho.sto t ht k 0])

/-- 구멍 없는 상태에 실행마다 다른 값을 넣으면 구멍 상태 -/
theorem AllSame.pushH {ms} (h : AllSame ms) (t : Nat) (v : K → Int) :
    Hole (fun k => (ms k).push t (v k)) := by
  have h1 := (h.off t).setH (hlist_ins t v ((ms 0).sto t))
  exact h1.congr (fun _ => rfl) (fun _ => rfl)
    (fun k j => by simp only [Mem.push, Mem.set]; rw [(h k 0).sto t])

/-! ### 한 걸음 -/

/-- 출력 조각: 모두 줄바꿈이 없거나, 모두 한 글자 -/
def Piece (D : K → List Char) : Prop := (∀ k, nl (D k) = 0) ∨ (∀ k, (D k).length = 1)

def Rel (ms : K → Mem) : Prop := Hole ms ∨ Unread ms

/-- 세 실행의 한 걸음에서 가능한 일 -/
inductive Step3 (e : K → Eff) : Prop
  | stuck (k) (h : e k = .stuck)
  | halt (h : ∀ k, e k = .halt)
  | common (f o) (ms : K → Mem) (h : ∀ k, e k = .ok f o (ms k)) (hr : Rel ms)
  | test (f : K → Bool) (ms : K → Mem) (h : ∀ k, e k = .ok (f k) [] (ms k)) (hr : AllSame ms)
  | print (D : K → List Char) (ms : K → Mem) (h : ∀ k, e k = .ok true (D k) (ms k))
      (hD : Piece D) (hr : AllSame ms)

/-- 다루는 저장 공간이 세 실행에서 같을 때 쓰는 변환 -/
structure Good (s : Nat) (T : Mem → Mem) : Prop where
  hole : ∀ ms : K → Mem, ∀ i, i ≠ s → Off i ms → HList (fun k => (ms k).sto i) → Hole (fun k => T (ms k))
  unread : ∀ ms : K → Mem, Unread ms → Unread (fun k => T (ms k))

theorem good_id (s) : Good s id :=
  ⟨fun _ i _ h1 h2 => ⟨i, h1, h2⟩, fun _ h => h⟩

theorem good_sel (s j) : Good s (fun m => { m with sel := j }) :=
  ⟨fun _ i _ h1 h2 => ⟨i, ⟨fun _ _ => rfl, h1.inp, h1.sto⟩, h2⟩, fun _ h => ⟨fun _ _ => rfl, h.2.1, h.2.2⟩⟩

theorem unread_set {ms} (h : Unread ms) (s l) : Unread (fun k => (ms k).set s l) := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro j a b; simp only [Mem.set]; split
  · rfl
  · exact h.2.1 j a b

theorem unread_push {ms} (h : Unread ms) (t a) : Unread (fun k => (ms k).push t a) := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro j x y; simp only [Mem.push, Mem.set]; split
  · rw [h.2.1 t x y]
  · exact h.2.1 j x y

theorem good_set (s l) : Good s (fun m => m.set s l) :=
  ⟨fun _ i hi h1 h2 => ⟨i, Hole.set_ne h1 h2 (fun e => hi e.symm) l⟩, fun _ h => unread_set h s l⟩

theorem good_push (s t a) : Good s (fun m => m.push t a) :=
  ⟨fun _ i _ h1 h2 => Hole.push ⟨i, h1, h2⟩ t a, fun _ h => unread_push h t a⟩

theorem good_setpush (s l t a) : Good s (fun m => (m.set s l).push t a) :=
  ⟨fun _ i hi h1 h2 => Hole.push ⟨i, Hole.set_ne h1 h2 (fun e => hi e.symm) l⟩ t a,
   fun _ h => unread_push (unread_set h s l) t a⟩

/-- 다루는 저장 공간의 내용이 세 실행에서 같은 경우 -/
theorem common_step {w o} (hd : o ≠ .dup) (h1 : o ≠ .readNum) (h2 : o ≠ .readChr) (s L) :
    (∀ m : Mem, m.sel = s → m.sto s = L → exec w o m = .stuck) ∨
    (∀ m : Mem, m.sel = s → m.sto s = L → exec w o m = .halt) ∨
    ∃ f out T, Good s T ∧ ∀ m : Mem, m.sel = s → m.sto s = L → exec w o m = .ok f out (T m) := by
  cases hb : binFun w o with
  | some g =>
    match L with
    | [] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by
        rw [exec_bin hb]; unfold bin; rw [e1, e2]; rfl⟩)
    | [x] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by
        rw [exec_bin hb]; unfold bin; rw [e1, e2]; rfl⟩)
    | a :: b :: l =>
      cases hv : g b a with
      | none => exact .inl fun m e1 e2 => by rw [exec_bin hb]; unfold bin; rw [e1, e2]; simp only [hv]
      | some v => exact .inr (.inr ⟨true, [], _, good_set s (ins s v l), fun m e1 e2 => by
          rw [exec_bin hb]; unfold bin; rw [e1, e2]; simp only [hv]⟩)
  | none =>
    cases o <;> simp [binFun] at hb
    case dup => exact absurd rfl hd
    case readNum => exact absurd rfl h1
    case readChr => exact absurd rfl h2
    case nop => exact .inr (.inr ⟨true, [], _, good_id s, fun m _ _ => rfl⟩)
    case halt => exact .inr (.inl fun _ _ _ => rfl)
    case push n => exact .inr (.inr ⟨true, [], _, good_push s s n, fun m e1 _ => by simp only [exec, e1]⟩)
    case sel i => exact .inr (.inr ⟨true, [], _, good_sel s i, fun m _ _ => rfl⟩)
    all_goals
      match L with
      | [] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by simp only [exec, e1, e2]; rfl⟩)
      | a :: l => ?_
    case br => exact .inr (.inr ⟨decide (a ≠ 0), [], _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case pop => exact .inr (.inr ⟨true, [], _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case printNum => exact .inr (.inr ⟨true, showInt a, _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case printChr => exact .inr (.inr ⟨true, [chr a], _, good_set s l, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case mov i => exact .inr (.inr ⟨true, [], _, good_setpush s l i a, fun m e1 e2 => by simp only [exec, e1, e2]⟩)
    case swap =>
      match l with
      | [] => exact .inr (.inr ⟨false, [], _, good_id s, fun m e1 e2 => by simp only [exec, e1, e2]; rfl⟩)
      | b :: l => exact .inr (.inr ⟨true, [], _, good_set s (b :: a :: l), fun m e1 e2 => by simp only [exec, e1, e2]⟩)

/-- 구멍이 있는 저장 공간을 다루는 경우 -/
theorem hole_step {w o} (hd : o ≠ .dup) (h1 : o ≠ .readNum) (h2 : o ≠ .readChr) {ms : K → Mem} {s}
    (ho : Off s ms) (hsel : ∀ k, (ms k).sel = s) (hF : HList (fun k => (ms k).sto s)) :
    Step3 (fun k => exec w o (ms k)) := by
  obtain ⟨pre, post, v, hv⟩ := hF
  replace hv : ∀ k, (ms k).sto s = pre ++ v k :: post := hv
  have hh : Hole ms := ⟨s, ho, pre, post, v, hv⟩
  cases hb : binFun w o with
  | some g =>
    have key : ∀ k, exec w o (ms k) = match pre ++ v k :: post with
        | a :: b :: l => (match g b a with
          | none => .stuck
          | some x => .ok true [] ((ms k).set s (ins s x l)))
        | _ => .ok false [] (ms k) := by
      intro k; rw [exec_bin hb]; unfold bin; rw [hsel k, hv k]
      try (rcases pre ++ v k :: post with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl)
    match pre with
    | a :: b :: p =>
      cases hg : g b a with
      | none => exact .stuck 0 (by simp only [key, List.cons_append, hg])
      | some x =>
        refine .common true [] (fun k => (ms k).set s (ins s x (p ++ v k :: post)))
          (fun k => by simp only [key, List.cons_append, hg]) (.inl (ho.setH ?_))
        exact HList.ins ⟨p, post, v, fun _ => rfl⟩ s x
    | [a] =>
      by_cases hs : ∃ k, g (v k) a = none
      · obtain ⟨k, hk⟩ := hs
        exact .stuck k (by simp only [key, List.cons_append, List.nil_append, hk])
      · have : ∀ k, ∃ x, g (v k) a = some x := fun k => by
          cases hg : g (v k) a with
          | none => exact absurd ⟨k, hg⟩ hs
          | some x => exact ⟨x, rfl⟩
        obtain ⟨x, hx⟩ := Classical.axiomOfChoice this
        exact .common true [] (fun k => (ms k).set s (ins s (x k) post))
          (fun k => by simp only [key, List.cons_append, List.nil_append, hx]) (.inl (ho.setH (hlist_ins s x post)))
    | [] =>
      match post with
      | [] => exact .common false [] ms (fun k => by simp only [key, List.nil_append]) (.inl hh)
      | b :: l =>
        by_cases hs : ∃ k, g b (v k) = none
        · obtain ⟨k, hk⟩ := hs
          exact .stuck k (by simp only [key, List.nil_append, hk])
        · have : ∀ k, ∃ x, g b (v k) = some x := fun k => by
            cases hg : g b (v k) with
            | none => exact absurd ⟨k, hg⟩ hs
            | some x => exact ⟨x, rfl⟩
          obtain ⟨x, hx⟩ := Classical.axiomOfChoice this
          exact .common true [] (fun k => (ms k).set s (ins s (x k) l))
            (fun k => by simp only [key, List.nil_append, hx]) (.inl (ho.setH (hlist_ins s x l)))
  | none =>
    cases o <;> simp [binFun] at hb
    case dup => exact absurd rfl hd
    case readNum => exact absurd rfl h1
    case readChr => exact absurd rfl h2
    case nop => exact .common true [] ms (fun _ => rfl) (.inl hh)
    case halt => exact .halt fun _ => rfl
    case push n =>
      exact .common true [] _ (fun k => by simp only [exec, hsel k]) (.inl (hh.push s n))
    case sel i =>
      exact .common true [] _ (fun k => rfl)
        (.inl ⟨s, ⟨fun _ _ => rfl, ho.inp, ho.sto⟩, pre, post, v, hv⟩)
    case swap =>
      match pre with
      | a :: b :: p =>
        exact .common true [] (fun k => (ms k).set s (b :: a :: (p ++ v k :: post)))
          (fun k => by simp only [exec, hsel k, hv k, List.cons_append])
          (.inl (ho.setH ⟨b :: a :: p, post, v, fun _ => rfl⟩))
      | [a] =>
        exact .common true [] (fun k => (ms k).set s (v k :: a :: post))
          (fun k => by simp only [exec, hsel k, hv k, List.cons_append, List.nil_append])
          (.inl (ho.setH ⟨[], a :: post, v, fun _ => rfl⟩))
      | [] =>
        match post with
        | [] => exact .common false [] ms (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inl hh)
        | b :: l =>
          exact .common true [] (fun k => (ms k).set s (b :: v k :: l))
            (fun k => by simp only [exec, hsel k, hv k, List.nil_append])
            (.inl (ho.setH ⟨[b], l, v, fun _ => rfl⟩))
    all_goals
      match pre with
      | [] => ?_
      | a :: p => ?_
    case br.refine_1 =>
      exact .test (fun k => decide (v k ≠ 0)) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (ho.set post)
    case br.refine_2 =>
      exact .common (decide (a ≠ 0)) [] (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case pop.refine_1 =>
      exact .test (fun _ => true) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (ho.set post)
    case pop.refine_2 =>
      exact .common true [] (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case printNum.refine_1 =>
      exact .print (fun k => showInt (v k)) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inl fun k => nl_showInt _) (ho.set post)
    case printNum.refine_2 =>
      exact .common true (showInt a) (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case printChr.refine_1 =>
      exact .print (fun k => [chr (v k)]) (fun k => (ms k).set s post)
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inr fun k => rfl) (ho.set post)
    case printChr.refine_2 =>
      exact .common true [chr a] (fun k => (ms k).set s (p ++ v k :: post))
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append]) (.inl (ho.setH ⟨p, post, v, fun _ => rfl⟩))
    case mov.refine_1 i =>
      exact .common true [] (fun k => ((ms k).set s post).push i (v k))
        (fun k => by simp only [exec, hsel k, hv k, List.nil_append]) (.inl ((ho.set post).pushH i v))
    case mov.refine_2 i =>
      exact .common true [] (fun k => ((ms k).set s (p ++ v k :: post)).push i a)
        (fun k => by simp only [exec, hsel k, hv k, List.cons_append])
        (.inl (Hole.push (ho.setH ⟨p, post, v, fun _ => rfl⟩) i a))

theorem step3_common {w o} (hd : o ≠ .dup) (h1 : o ≠ .readNum) (h2 : o ≠ .readChr) {ms : K → Mem} {s L}
    (hsel : ∀ k, (ms k).sel = s) (hL : ∀ k, (ms k).sto s = L)
    (hT : ∀ T, Good s T → Rel (fun k => T (ms k))) : Step3 (fun k => exec w o (ms k)) := by
  rcases common_step (w := w) hd h1 h2 s L with h | h | ⟨f, out, T, hg, h⟩
  · exact .stuck 0 (h _ (hsel 0) (hL 0))
  · exact .halt fun k => h _ (hsel k) (hL k)
  · exact .common f out _ (fun k => h _ (hsel k) (hL k)) (hT T hg)

/-- 구멍 상태에서 읽기: 세 실행의 남은 입력이 같다 -/
theorem read_hole {ms : K → Mem} (hh : Hole ms) (r : List Char) (v : Int) :
    Hole (fun k => ({ ms k with inp := r } : Mem).push (ms k).sel v) := by
  obtain ⟨i, ho, hF⟩ := hh
  have : Hole (fun k => ({ ms k with inp := r } : Mem)) := ⟨i, ⟨ho.sel, fun _ _ => rfl, ho.sto⟩, hF⟩
  exact (this.push (ms 0).sel v).congr (fun _ => rfl) (fun _ => rfl)
    (fun k j => by simp only [Mem.push, Mem.set, ho.sel k 0])

theorem num0 : ∀ k : K, parseNum ((I k).drop 0) = some (2, (I k).drop 2) := by decide
theorem num1 : parseNum ((I 0).drop 1) = none := by decide
theorem num2 : ∀ k : K, parseNum ((I k).drop 2) = some (2, (I k).drop 4) := by decide
theorem num3 : parseNum ((I 0).drop 3) = none := by decide
def yv : K → Int | 0 => 1 | 1 => 3 | 2 => 4
def yc : K → Char | 0 => '1' | 1 => '3' | 2 => '4'
theorem num4 : ∀ k : K, parseNum ((I k).drop 4) = some (yv k, []) := by decide
theorem chr0 : ∀ k : K, (I k).drop 0 = '2' :: (I k).drop 1 := by decide
theorem chr1 : ∀ k : K, (I k).drop 1 = '\n' :: (I k).drop 2 := by decide
theorem chr2 : ∀ k : K, (I k).drop 2 = '2' :: (I k).drop 3 := by decide
theorem chr3 : ∀ k : K, (I k).drop 3 = '\n' :: (I k).drop 4 := by decide
theorem chr4 : ∀ k : K, (I k).drop 4 = yc k :: ['\n'] := by decide

theorem step3 {w o} (hd : o ≠ .dup) {ms : K → Mem} (h : Rel ms) : Step3 (fun k => exec w o (ms k)) := by
  rcases h with hh | hu
  · obtain ⟨i, ho, hF⟩ := hh
    have hh : Hole ms := ⟨i, ho, hF⟩
    by_cases h1 : o = .readNum
    · subst h1
      cases hp : parseNum (ms 0).inp with
      | none => exact .stuck 0 (by simp only [exec, hp])
      | some p =>
        exact .common true [] _ (fun k => by simp only [exec, ho.inp k 0, hp]) (.inl (read_hole hh p.2 p.1))
    · by_cases h2 : o = .readChr
      · subst h2
        cases hp : (ms 0).inp with
        | nil =>
          refine .common true [] (fun k => (ms k).push (ms k).sel (-1))
            (fun k => by simp only [exec, ho.inp k 0, hp]) (.inl ?_)
          exact (hh.push (ms 0).sel (-1)).congr (fun _ => rfl) (fun _ => rfl)
            (fun k j => by simp only [Mem.push, Mem.set, ho.sel k 0])
        | cons c r =>
          exact .common true [] _ (fun k => by simp only [exec, ho.inp k 0, hp]) (.inl (read_hole hh r c.toNat))
      · by_cases hs : i = (ms 0).sel
        · exact hole_step hd h1 h2 (hs ▸ ho) (fun k => ho.sel k 0) (hs ▸ hF)
        · exact step3_common hd h1 h2 (fun k => ho.sel k 0)
            (fun k => ho.sto _ (fun e => hs e.symm) k 0) (fun T hg => .inl (hg.hole ms i hs ho hF))
  · have hu' := hu
    obtain ⟨hs, hst, p, hp, hi⟩ := hu
    have same : ∀ r : List Char, AllSame (fun k => ({ ms k with inp := r } : Mem)) :=
      fun r a b => ⟨hs a b, rfl, fun j => hst j a b⟩
    have hpush : ∀ (F : K → List Char) (v : K → Int) (r : List Char), (∀ k, F k = r) →
        Hole (fun k => ({ ms k with inp := F k } : Mem).push (ms k).sel (v k)) := by
      intro F v r hr
      exact ((same r).pushH (ms 0).sel v).congr (fun _ => rfl) (fun k => hr k)
        (fun k j => by simp only [Mem.push, Mem.set, hs k 0])
    have hnext : ∀ (q : Nat) (v : Int), q < 5 →
        Unread (fun k => ({ ms k with inp := (I k).drop q } : Mem).push (ms k).sel v) := by
      intro q v hq
      refine ⟨hs, ?_, q, hq, fun k => rfl⟩
      intro j a b; simp only [Mem.push, Mem.set, hs a b]; split
      · rw [hst _ a b]
      · exact hst j a b
    by_cases h1 : o = .readNum
    · subst h1
      match p, hp with
      | 0, _ => exact .common true [] _ (fun k => by simp only [exec, hi, num0 k]) (.inr (hnext 2 2 (by decide)))
      | 1, _ => exact .stuck 0 (by simp only [exec, hi, num1])
      | 2, _ => exact .common true [] _ (fun k => by simp only [exec, hi, num2 k]) (.inr (hnext 4 2 (by decide)))
      | 3, _ => exact .stuck 0 (by simp only [exec, hi, num3])
      | 4, _ =>
        exact .common true [] _ (fun k => by simp only [exec, hi, num4 k])
          (.inl (hpush (fun _ => []) yv [] fun _ => rfl))
    · by_cases h2 : o = .readChr
      · subst h2
        match p, hp with
        | 0, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr0 k]) (.inr (hnext 1 (('2'.toNat : Nat) : Int) (by decide)))
        | 1, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr1 k]) (.inr (hnext 2 (('\n'.toNat : Nat) : Int) (by decide)))
        | 2, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr2 k]) (.inr (hnext 3 (('2'.toNat : Nat) : Int) (by decide)))
        | 3, _ => exact .common true [] _ (fun k => by simp only [exec, hi, chr3 k]) (.inr (hnext 4 (('\n'.toNat : Nat) : Int) (by decide)))
        | 4, _ =>
          exact .common true [] _ (fun k => by simp only [exec, hi, chr4 k])
            (.inl (hpush (fun _ => ['\n']) (fun k => ((yc k).toNat : Int)) ['\n'] fun _ => rfl))
      · exact step3_common hd h1 h2 (fun k => hs k 0) (fun k => hst _ k 0) (fun T hg => .inr (hg.unread ms hu'))

/-! ### 결론: 두 실행의 출력이 같거나, 한 조각만 다르다 -/

def Concl (outs : K → List Char) : Prop :=
  (∃ a b, a ≠ b ∧ outs a = outs b) ∨
  ∃ A B D, (∀ k, outs k = A ++ D k ++ B) ∧ Piece D

theorem Concl.prefix {outs : K → List Char} (o : List Char) (h : Concl outs) :
    Concl (fun k => o ++ outs k) := by
  rcases h with ⟨a, b, h1, h2⟩ | ⟨A, B, D, h1, h2⟩
  · exact .inl ⟨a, b, h1, by simp only [h2]⟩
  · exact .inr ⟨o ++ A, B, D, fun k => by simp only [h1 k, List.append_assoc], h2⟩

theorem dup_free {w g} (hd : ∀ k, fetch g k ≠ .dup) : ∀ N (ns : K → Nat) k ms outs, ns 0 ≤ N → Rel ms →
    (∀ i, eval w g (ns i) k (ms i) = some (outs i)) → Concl outs := by
  intro N
  induction N with
  | zero =>
    intro ns k ms outs h0 _ h
    have := h 0; rw [Nat.le_zero.1 h0] at this; simp [eval] at this
  | succ N ih =>
    intro ns k ms outs h0 hr h
    have hpos : ∀ i, ∃ n', ns i = n' + 1 := by
      intro i
      cases e : ns i with
      | zero => have := h i; rw [e] at this; simp [eval] at this
      | succ n' => exact ⟨n', rfl⟩
    obtain ⟨ns', hns⟩ := Classical.axiomOfChoice hpos
    have h' : ∀ i, (match exec w (fetch g k) (ms i) with
      | .halt => some []
      | .stuck => none
      | .ok fwd out m' => (eval w g (ns' i) (next g k fwd) m').map (out ++ ·)) = some (outs i) := by
      intro i; have := h i; rw [hns i] at this; exact this
    cases step3 (w := w) (hd k) hr with
    | stuck i hi => have := h' i; simp only at hi; rw [hi] at this; cases this
    | halt hi =>
      left; refine ⟨0, 1, by decide, ?_⟩
      have a0 := h' 0; have a1 := h' 1
      simp only at hi; rw [hi] at a0 a1; rw [← Option.some.inj a0, ← Option.some.inj a1]
    | common f o ms' he hr' =>
      have : ∀ i, ∃ x, eval w g (ns' i) (next g k f) (ms' i) = some x ∧ outs i = o ++ x := by
        intro i; have a := h' i; simp only at he; rw [he i] at a; simp only at a
        cases e : eval w g (ns' i) (next g k f) (ms' i) with
        | none => rw [e] at a; cases a
        | some x => rw [e] at a; exact ⟨x, rfl, (Option.some.inj a).symm⟩
      obtain ⟨xs, hx⟩ := Classical.axiomOfChoice this
      have hc := ih ns' _ ms' xs (by have := hns 0; omega) hr' (fun i => (hx i).1)
      have : outs = fun i => o ++ xs i := funext fun i => (hx i).2
      rw [this]; exact hc.prefix o
    | test f ms' he hr' =>
      have : ∀ i, eval w g (ns' i) (next g k (f i)) (ms' i) = some (outs i) := by
        intro i; have a := h' i; simp only at he; rw [he i] at a; simp only at a
        cases e : eval w g (ns' i) (next g k (f i)) (ms' i) with
        | none => rw [e] at a; cases a
        | some x => rw [e] at a; simpa using a
      have two : ∀ a b, f a = f b → outs a = outs b := by
        intro a b hab
        have e1 := this a; rw [hab] at e1
        exact eval_same hd _ _ _ _ _ _ _ (hr' a b) e1 (this b)
      left
      by_cases h01 : f 0 = f 1
      · exact ⟨0, 1, by decide, two _ _ h01⟩
      · by_cases h02 : f 0 = f 2
        · exact ⟨0, 2, by decide, two _ _ h02⟩
        · refine ⟨1, 2, by decide, two _ _ ?_⟩
          cases h3 : f 0 <;> cases h4 : f 1 <;> cases h5 : f 2 <;> simp_all
    | print D ms' he hD hr' =>
      have : ∀ i, ∃ x, eval w g (ns' i) (next g k true) (ms' i) = some x ∧ outs i = D i ++ x := by
        intro i; have a := h' i; simp only at he; rw [he i] at a; simp only at a
        cases e : eval w g (ns' i) (next g k true) (ms' i) with
        | none => rw [e] at a; cases a
        | some x => rw [e] at a; exact ⟨x, rfl, (Option.some.inj a).symm⟩
      obtain ⟨xs, hx⟩ := Classical.axiomOfChoice this
      right
      refine ⟨[], xs 0, D, fun i => ?_, hD⟩
      rw [(hx i).2, eval_same hd _ _ _ _ _ _ _ (hr' i 0) (hx i).1 (hx 0).1]; rfl

end Aheui


/- ════════ 2-3. 하한: 6자, 7자, 8자 ════════ -/

/-! # BOJ 2750 을 푸는 아희 코드의 길이 하한 -/
namespace Aheui

/-! ### 구체적인 입력들 -/

theorem valid5 : Valid [5] := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x hx; simp at hx; subst hx; decide

theorem valid1234 : Valid [1,2,3,4] := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x hx; simp at hx; rcases hx with h | h | h | h <;> subst h <;> decide

theorem valid3s : Valid [9,27,81] := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro x hx; simp at hx; rcases hx with h | h | h <;> subst h <;> decide

theorem validI : ∀ k : K, Valid [2, yv k] := by
  intro k
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro x hx; simp at hx
    match k with
    | 0 => rcases hx with h | h <;> subst h <;> decide
    | 1 => rcases hx with h | h <;> subst h <;> decide
    | 2 => rcases hx with h | h <;> subst h <;> decide
  · match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide

theorem nl_accept {xs : List Int} {out} (h : Accept xs out) : nl (text (sort xs)) ≤ nl out + 1 := by
  rcases h with h | h
  · rw [h]; omega
  · rw [← h, nl_append]; exact Nat.le_refl _

theorem len_accept {xs : List Int} {out} (h : Accept xs out) : out.length ≤ (text (sort xs)).length := by
  rcases h with h | h
  · rw [h]; exact Nat.le_refl _
  · rw [← h, List.length_append]; omega

variable {w : Int → Int} {src : List Char}

/-- 쓰이지 않은 명령은 실행되지도 않는다. -/
theorem fetch_ne {o : Op} (ho : o ≠ .nop) (hu : ¬ Uses src o) (k : Ctl) : fetch (rows src) k ≠ o := by
  intro h
  rcases fetch_uses src k with e | e
  · exact ho (h ▸ e)
  · exact hu (h ▸ e)

/-! ### 필요한 명령 1: ㅎ(끝냄) -/

theorem need_halt (h : Solves w src) : Uses src .halt := by
  apply Classical.byContradiction
  intro hu
  obtain ⟨n, out, he, _⟩ := h _ valid5
  have : ∀ n k m, eval w (rows src) n k m = none := by
    intro n
    induction n with
    | zero => intro k m; rfl
    | succ n ih =>
      intro k m
      simp only [eval]
      split
      · rename_i e
        exfalso
        have hne := fetch_ne (by decide) hu k
        generalize fetch (rows src) k = o at e hne
        cases hb : binFun w o with
        | some g => rw [exec_bin hb] at e; unfold bin at e; split at e <;> try split at e
                    all_goals cases e
        | none =>
          cases o <;> simp [binFun] at hb <;> simp only [exec] at e
          case halt => exact hne rfl
          all_goals (try split at e) <;> cases e
      · rfl
      · rw [ih]; rfl
  rw [this] at he; cases he

/-! ### 필요한 명령 2: 맣(글자 출력) -/

theorem need_printChr (h : Solves w src) : Uses src .printChr := by
  apply Classical.byContradiction
  intro hu
  obtain ⟨n, out, he, ha⟩ := h _ valid1234
  have h0 : nl out = 0 := by
    refine eval_inv (P := fun _ => True) (J := fun _ => True) (fun k => ?_) n _ _ _ ?_ he
    · exact ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => ⟨trivial, trivial⟩,
        fun _ => ⟨trivial, fun _ _ _ => ⟨trivial, trivial⟩⟩, fun e => absurd e (fetch_ne (by decide) hu k)⟩
    · exact ⟨fun _ _ _ => trivial, trivial, trivial⟩
  have := nl_accept ha
  have h2 : nl (text (sort [1,2,3,4])) = 4 := by decide
  omega

/-! ### N=1 과 N=4 를 나란히 실행했을 때의 모순 -/

theorem pair_absurd {V J} (h : Solves w src) (hok : ∀ k, OK2 w V J (fetch (rows src) k))
    (h0 : V 0 0) (hJ : J (inputText [5]) (inputText [1,2,3,4])) : False := by
  obtain ⟨n, out, he, ha⟩ := h _ valid5
  obtain ⟨n', out', he', ha'⟩ := h _ valid1234
  have h1 := eval_pair hok n n' start (mem0 [5]) (mem0 [1,2,3,4]) out out' ⟨rfl, fun _ => .nil, h0, hJ⟩ he he'
  have h2 := nl_accept ha'
  have h3 := len_accept ha
  have h4 : nl (text (sort [1,2,3,4])) = 4 := by decide
  have h5 : (text (sort [5])).length = 2 := by decide
  omega

/-! ### 필요한 명령 3: 입력 (방 또는 밯) -/

theorem need_read (h : Solves w src) : Uses src .readNum ∨ Uses src .readChr := by
  apply Classical.byContradiction
  intro hu
  have hu1 : ¬ Uses src .readNum := fun e => hu (.inl e)
  have hu2 : ¬ Uses src .readChr := fun e => hu (.inr e)
  refine pair_absurd (V := Eq) (J := fun _ _ => True) h (fun k => ?_) rfl trivial
  refine ⟨?_, ?_, fun _ _ => rfl, fun e => absurd e (fetch_ne (by decide) hu1 k),
    fun e => absurd e (fetch_ne (by decide) hu2 k)⟩
  · intro f _ b a b' a' v v' h1 h2 h3 h4; subst h1; subst h2; rw [h3] at h4; exact Option.some.inj h4
  · intro _ a a' e; rw [e]

/-! ### 필요한 명령 4: ㅊ(조건) -/

theorem need_br (h : Solves w src) : Uses src .br := by
  apply Classical.byContradiction
  intro hu
  refine pair_absurd (V := fun _ _ => True) (J := fun _ _ => True) h (fun k => ?_) trivial trivial
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun e => absurd e (fetch_ne (by decide) hu k),
    fun _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩,
    fun _ => ⟨trivial, fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩,
      fun _ _ _ _ _ => ⟨trivial, trivial⟩⟩⟩

/-! ### 필요한 명령 5: 산술/비교 연산 (다 따 타 나 라 자 중 하나) -/

def arith : List Op := [.add, .mul, .sub, .div, .mod, .cmp]

theorem binFun_arith {o f} (h : binFun w o = some f) : o ∈ arith := by
  cases o <;> simp [binFun] at h <;> simp [arith]

def tails : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => (c :: cs) :: tails cs

/-- 이 입력의 어느 지점에서 읽어도 값은 0 이 아니고, 남은 입력은 다시 이 입력의 꼬리이다. -/
def NZ (i : List Char) : Prop :=
  (∀ t ∈ tails i, match parseNum t with | none => True | some (v, r) => v ≠ 0 ∧ r ∈ tails i) ∧
  (∀ t ∈ tails i, match t with | [] => True | c :: r => (c.toNat : Int) ≠ 0 ∧ r ∈ tails i)

instance (i) : Decidable (NZ i) := by
  unfold NZ
  have d1 : DecidablePred fun t => (match parseNum t with | none => True | some (v, r) => v ≠ 0 ∧ r ∈ tails i) := by
    intro t; simp only; split <;> infer_instance
  have d2 : DecidablePred fun t : List Char => (match t with | [] => True | c :: r => (c.toNat : Int) ≠ 0 ∧ r ∈ tails i) := by
    intro t; simp only; split <;> infer_instance
  infer_instance

theorem need_arith (h : Solves w src) : ∃ o ∈ arith, Uses src o := by
  apply Classical.byContradiction
  intro hu
  have hn : ∀ o ∈ arith, ¬ Uses src o := fun o ho e => hu ⟨o, ho, e⟩
  have nz1 : NZ (inputText [5]) := by decide
  have nz4 : NZ (inputText [1,2,3,4]) := by decide
  refine pair_absurd (V := fun a b => (a = 0 ↔ b = 0))
    (J := fun i j => i ∈ tails (inputText [5]) ∧ j ∈ tails (inputText [1,2,3,4])) h (fun k => ?_)
    Iff.rfl ⟨by decide, by decide⟩
  refine ⟨?_, fun _ _ _ e => e, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro f hf
    exact absurd rfl (fetch_ne (by have := binFun_arith hf; intro e; rw [e] at this; revert this; decide)
      (hn _ (binFun_arith hf)) k)
  · intro _ i i' v v' r r' hj h1 h2
    have a := nz1.1 _ hj.1; have b := nz4.1 _ hj.2
    rw [h1] at a; rw [h2] at b
    exact ⟨⟨fun e => absurd e a.1, fun e => absurd e b.1⟩, a.2, b.2⟩
  · intro _
    refine ⟨Iff.rfl, ?_, ?_, ?_⟩
    · intro c r hj; have a := nz1.2 _ hj.1
      exact ⟨⟨fun e => absurd e a.1, fun e => absurd e (by decide)⟩, a.2, hj.2⟩
    · intro c r hj; have b := nz4.2 _ hj.2
      exact ⟨⟨fun e => absurd e (by decide), fun e => absurd e b.1⟩, hj.1, b.2⟩
    · intro c r c' r' hj; have a := nz1.2 _ hj.1; have b := nz4.2 _ hj.2
      exact ⟨⟨fun e => absurd e a.1, fun e => absurd e b.1⟩, a.2, b.2⟩

/-! ### 필요한 명령 6: ㅃ(복제) -/

theorem need_dup (h : Solves w src) : Uses src .dup := by
  apply Classical.byContradiction
  intro hu
  have : ∀ k : K, ∃ n out, eval w (rows src) n start (mem0 [2, yv k]) = some out ∧ Accept [2, yv k] out :=
    fun k => h _ (validI k)
  obtain ⟨ns, hns⟩ := Classical.axiomOfChoice this
  obtain ⟨outs, ho⟩ := Classical.axiomOfChoice hns
  have hinp : ∀ k : K, inputText [2, yv k] = (I k).drop 0 := by decide
  have hc := dup_free (w := w) (fetch_ne (by decide) hu) (ns 0) ns start (fun k => mem0 [2, yv k]) outs
    (Nat.le_refl _) (.inr ⟨fun _ _ => rfl, fun _ _ _ => rfl, 0, by decide, hinp⟩) (fun k => (ho k).1)
  have t0 : text (sort [2, yv 0]) = ['1','\n','2','\n'] := by decide
  have t1 : text (sort [2, yv 1]) = ['2','\n','3','\n'] := by decide
  have t2 : text (sort [2, yv 2]) = ['2','\n','4','\n'] := by decide
  have strip : ∀ {l : List Char} {a b c : Char}, l ++ ['\n'] = [a, b, c, '\n'] → l = [a, b, c] := by
    intro l a b c e
    have : l ++ ['\n'] = [a, b, c] ++ ['\n'] := e
    exact List.append_cancel_right this
  have a0 := (ho 0).2; have a1 := (ho 1).2; have a2 := (ho 2).2
  unfold Accept at a0 a1 a2
  rw [t0] at a0; rw [t1] at a1; rw [t2] at a2
  replace a0 : outs 0 = ['1','\n','2','\n'] ∨ outs 0 = ['1','\n','2'] := a0.imp id strip
  replace a1 : outs 1 = ['2','\n','3','\n'] ∨ outs 1 = ['2','\n','3'] := a1.imp id strip
  replace a2 : outs 2 = ['2','\n','4','\n'] ∨ outs 2 = ['2','\n','4'] := a2.imp id strip
  rcases hc with ⟨a, b, hne, he⟩ | ⟨A, B, D, hD, hP⟩
  · have key : outs 0 ≠ outs 1 ∧ outs 0 ≠ outs 2 ∧ outs 1 ≠ outs 2 := by
      refine ⟨?_, ?_, ?_⟩
      · rcases a0 with e | e <;> rcases a1 with e' | e' <;> rw [e, e'] <;> decide
      · rcases a0 with e | e <;> rcases a2 with e' | e' <;> rw [e, e'] <;> decide
      · rcases a1 with e | e <;> rcases a2 with e' | e' <;> rw [e, e'] <;> decide
    match a, b with
    | 0, 0 => exact hne rfl
    | 1, 1 => exact hne rfl
    | 2, 2 => exact hne rfl
    | 0, 1 => exact key.1 he
    | 1, 0 => exact key.1 he.symm
    | 0, 2 => exact key.2.1 he
    | 2, 0 => exact key.2.1 he.symm
    | 1, 2 => exact key.2.2 he
    | 2, 1 => exact key.2.2 he.symm
  · -- 첫 글자가 '1' 과 '2' 로 다르므로 A = []
    have h0 := hD 0; have h1 := hD 1
    have hA : A = [] := by
      cases A with
      | nil => rfl
      | cons x A' =>
        exfalso
        have e0 : (outs 0).head? = some x := by rw [h0]; rfl
        have e1 : (outs 1).head? = some x := by rw [h1]; rfl
        have f0 : (outs 0).head? = some '1' := by rcases a0 with e | e <;> rw [e] <;> rfl
        have f1 : (outs 1).head? = some '2' := by rcases a1 with e | e <;> rw [e] <;> rfl
        rw [f0] at e0; rw [f1] at e1
        exact absurd ((Option.some.inj e0).trans (Option.some.inj e1).symm) (by decide)
    subst hA
    rw [List.nil_append] at h0 h1
    -- 뒤집어서 B 의 길이가 1 이하임을 보인다
    have hB : B.length ≤ 1 := by
      have r0 : (outs 0).reverse = B.reverse ++ (D 0).reverse := by rw [h0, List.reverse_append]
      have r1 : (outs 1).reverse = B.reverse ++ (D 1).reverse := by rw [h1, List.reverse_append]
      rw [← List.length_reverse]
      generalize B.reverse = C at r0 r1
      match C with
      | [] => exact Nat.zero_le _
      | [x] => exact Nat.le_refl _
      | x :: y :: C =>
        exfalso
        rcases a0 with e | e <;> rcases a1 with e' | e' <;> rw [e] at r0 <;> rw [e'] at r1
        · have q0 := List.cons.inj (show '\n' :: '2' :: ['\n','1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '\n' :: '3' :: ['\n','2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd ((List.cons.inj q0.2).1.trans (List.cons.inj q1.2).1.symm) (by decide)
        · have q0 := List.cons.inj (show '\n' :: '2' :: ['\n','1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '3' :: '\n' :: ['2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd (q0.1.trans q1.1.symm) (by decide)
        · have q0 := List.cons.inj (show '2' :: '\n' :: ['1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '\n' :: '3' :: ['\n','2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd (q0.1.trans q1.1.symm) (by decide)
        · have q0 := List.cons.inj (show '2' :: '\n' :: ['1'] = x :: y :: (C ++ (D 0).reverse) from r0)
          have q1 := List.cons.inj (show '3' :: '\n' :: ['2'] = x :: y :: (C ++ (D 1).reverse) from r1)
          exact absurd (q0.1.trans q1.1.symm) (by decide)
    rcases hP with hP | hP
    · -- 줄바꿈이 없는 조각이라면
      have n0 : nl (outs 0) = nl (D 0) + nl B := by rw [h0, nl_append]
      have l0 : (outs 0).length = (D 0).length + B.length := by rw [h0, List.length_append]
      rw [hP 0] at n0
      have hnb := nl_le B
      rcases a0 with e | e
      · have : nl (outs 0) = 2 := by rw [e]; decide
        omega
      · -- outs 0 = "1\n2": B 는 마지막 글자 '2' 또는 빈 줄
        have : nl (outs 0) = 1 := by rw [e]; decide
        have hb1 : B.length = 1 := by omega
        have hb2 : nl B = 1 := by omega
        match B, hb1 with
        | [x], _ =>
          rw [e] at h0
          have : ['1','\n'] ++ ['2'] = D 0 ++ [x] := h0
          have := (List.append_inj' this rfl).2
          injection this with hx; subst hx
          revert hb2; decide
    · have l0 : (outs 0).length = (D 0).length + B.length := by rw [h0, List.length_append]
      rw [hP 0] at l0
      rcases a0 with e | e <;> rw [e] at l0 <;> simp at l0 <;> omega

/-! ## 정리 1: 어떤 코드든 한글 6자 이상 -/

theorem arith_ne {o : Op} (h : o ∈ arith) :
    o ≠ .nop ∧ o ≠ .halt ∧ o ≠ .printChr ∧ o ≠ .readNum ∧ o ≠ .readChr ∧ o ≠ .br ∧ o ≠ .dup ∧ o ≠ .printNum := by
  simp [arith] at h
  rcases h with e | e | e | e | e | e <;> subst e <;> decide

/-- **정리 1.** 산술의 정밀도(`w`)가 무엇이든, BOJ 2750 을 푸는 아희 코드에는 한글이 6자 이상 있다. -/
theorem lower6 (h : Solves w src) : 6 ≤ hangulCount src := by
  obtain ⟨o, ho, hu⟩ := need_arith h
  have n := arith_ne ho
  have mk : ∀ r : Op, (r = .readNum ∨ r = .readChr) → Uses src r → 6 ≤ hangulCount src := by
    intro r hr hru
    refine count_ops src [r, o, .halt, .printChr, .br, .dup] ?_ ?_
    · have : r ≠ o := by rcases hr with e | e <;> subst e <;> intro e' <;> simp_all
      rcases hr with e | e <;> subst e <;> simp_all
    · intro x hx
      simp at hx
      rcases hx with e | e | e | e | e | e <;> subst e
      · exact ⟨by rcases hr with e | e <;> subst e <;> decide, hru⟩
      · exact ⟨n.1, hu⟩
      · exact ⟨by decide, need_halt h⟩
      · exact ⟨by decide, need_printChr h⟩
      · exact ⟨by decide, need_br h⟩
      · exact ⟨by decide, need_dup h⟩
  rcases need_read h with e | e
  · exact mk _ (.inl rfl) e
  · exact mk _ (.inr rfl) e

/-! ## 정리 2: 입력을 `방`(수 읽기)으로만 받으면 7자 이상
  숫자 10 을 만들려면 {상수 넣기, 다 따 타 나 라 자} 중 서로 다른 두 가지가 필요하다. -/

def Maker (o : Op) : Prop := o ∈ arith ∨ ∃ n, o = .push n

def Pow3 (v : Int) : Prop := v = 0 ∨ ∃ k : Nat, v = 3 ^ k

theorem toNat_ofNat {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat; rw [dif_pos h]; rfl

theorem chr_nl {v : Int} (h : v ≠ 10) : chr v ≠ '\n' := by
  unfold chr
  split
  · rename_i hv
    intro e
    apply h
    have e2 : (Char.ofNat v.toNat).toNat = 10 := by rw [e]; rfl
    rw [toNat_ofNat hv.2] at e2
    omega
  · decide

/-- 입력 "3 9 27 81" 의 (방으로 읽을 때) 도달 가능한 나머지들 -/
def Rests : List (List Char) :=
  [inputText [9,27,81], text [9,27,81], text [27,81], text [81], []]

theorem rests_ok (P : Int → Prop) (p3 : P 3) (p9 : P 9) (p27 : P 27) (p81 : P 81) :
    ∀ i v r, i ∈ Rests → parseNum i = some (v, r) → P v ∧ r ∈ Rests := by
  intro i v r hi hp
  have e0 : parseNum (inputText [9,27,81]) = some (3, text [9,27,81]) := by decide
  have e1 : parseNum (text [9,27,81]) = some (9, text [27,81]) := by decide
  have e2 : parseNum (text [27,81]) = some (27, text [81]) := by decide
  have e3 : parseNum (text [81]) = some (81, []) := by decide
  have e4 : parseNum [] = none := by decide
  simp only [Rests, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with e | e | e | e | e <;> subst e
  · rw [e0] at hp; cases hp; exact ⟨p3, by simp [Rests]⟩
  · rw [e1] at hp; cases hp; exact ⟨p9, by simp [Rests]⟩
  · rw [e2] at hp; cases hp; exact ⟨p27, by simp [Rests]⟩
  · rw [e3] at hp; cases hp; exact ⟨p81, by simp [Rests]⟩
  · rw [e4] at hp; cases hp

/-- 값의 집합 P 가 (0, 입력들, 쓰인 명령들에 대해) 닫혀 있고 10 을 포함하지 않으면 모순 -/
theorem closed_absurd (h : Solves id src) (hr : ¬ Uses src .readChr) (P : Int → Prop)
    (p0 : P 0) (p3 : P 3) (p9 : P 9) (p27 : P 27) (p81 : P 81) (p10 : ¬ P 10)
    (hbin : ∀ o f, Uses src o → binFun id o = some f → ∀ b a v, P b → P a → f b a = some v → P v)
    (hpush : ∀ n, Uses src (.push n) → P (n : Int)) : False := by
  obtain ⟨n, out, he, ha⟩ := h _ valid3s
  have h0 : nl out = 0 := by
    refine eval_inv (P := P) (J := fun i => i ∈ Rests) (fun k => ?_) n _ _ _ ?_ he
    · have hu := fetch_uses src k
      refine ⟨?_, ?_, fun _ => rests_ok P p3 p9 p27 p81, fun e => absurd e (fetch_ne (by decide) hr k), ?_⟩
      · intro f hf
        rcases hu with e | e
        · rw [e] at hf; cases hf
        · exact hbin _ f e hf
      · intro n e
        rcases hu with e' | e'
        · rw [e'] at e; cases e
        · exact hpush n (e ▸ e')
      · intro _ v hv
        exact chr_nl fun e => p10 (e ▸ hv)
    · exact ⟨fun _ _ hv => (by cases hv), p0, (by simp [Rests, mem0])⟩
  have := nl_accept ha
  have h2 : nl (text (sort [9,27,81])) = 3 := by decide
  omega

theorem pow3_div {b a : Int} (hb : Pow3 b) (ha : Pow3 a) (h0 : a ≠ 0) : Pow3 (b.fdiv a) := by
  rcases ha with e | ⟨j, e⟩
  · exact absurd e h0
  · subst e
    rcases hb with e | ⟨i, e⟩
    · subst e; left; simp
    · subst e
      by_cases hij : j ≤ i
      · right; refine ⟨i - j, ?_⟩
        have : (3 : Int) ^ i = 3 ^ (i - j) * 3 ^ j := by rw [← Int.pow_add]; congr 1; omega
        rw [this]; exact Int.mul_fdiv_cancel _ h0
      · left
        have hlt : (3 : Int) ^ i < 3 ^ j := by
          have : (3 : Nat) ^ i < 3 ^ j := Nat.pow_lt_pow_right (by decide) (by omega)
          exact_mod_cast this
        have hnn : (0 : Int) ≤ 3 ^ i := Int.le_of_lt (Int.pow_pos (by decide))
        rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_trans hnn (Int.le_of_lt hlt))]
        exact Int.ediv_eq_zero_of_lt hnn hlt

theorem not_pow3_10 : ¬ Pow3 10 := by
  rintro (h | ⟨k, h⟩)
  · exact absurd h (by decide)
  · match k with
    | 0 => exact absurd h (by decide)
    | 1 => exact absurd h (by decide)
    | 2 => exact absurd h (by decide)
    | k + 3 =>
      have h1 : (3 : Int) ^ (k+3) = 3 ^ k * 27 := by rw [Int.pow_add]; rfl
      have h2 : (0 : Int) < 3 ^ k := Int.pow_pos (by decide)
      rw [h1] at h
      omega

theorem need_two_makers (h : Solves id src) (hr : ¬ Uses src .readChr) :
    ∃ a b, a ≠ b ∧ Maker a ∧ Maker b ∧ Uses src a ∧ Uses src b := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨o, ho, hu⟩ := need_arith h
  have only : ∀ x, Maker x → Uses src x → x = o := by
    intro x hx hxu
    apply Classical.byContradiction
    intro hne
    exact hn ⟨x, o, hne, hx, .inl ho, hxu, hu⟩
  have nopush : ∀ n, ¬ Uses src (.push n) := by
    intro n e
    have := only _ (.inr ⟨n, rfl⟩) e
    rw [← this] at ho; simp [arith] at ho
  have onlyb : ∀ x f, Uses src x → binFun id x = some f → x = o :=
    fun x f hx hf => only x (.inl (binFun_arith hf)) hx
  have dvd (hf3 : ∀ f, binFun id o = some f → ∀ b a v : Int, 3 ∣ b → 3 ∣ a → f b a = some v → 3 ∣ v) : False := by
    refine closed_absurd h hr (fun v => 3 ∣ v) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf; exact hf3 f (onlyb x f hx hf ▸ hf)
  simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with e | e | e | e | e | e <;> subst e
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact Int.dvd_add h1 h2
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact Int.dvd_mul_of_dvd_left h1
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf; cases h3; exact Int.dvd_sub h1 h2
  · refine closed_absurd h hr Pow3 (.inl rfl) (.inr ⟨1, by decide⟩) (.inr ⟨2, by decide⟩) (.inr ⟨3, by decide⟩)
      (.inr ⟨4, by decide⟩) not_pow3_10 ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf
    have := onlyb x f hx hf; subst this
    intro b a v h1 h2 h3; cases hf
    simp only at h3
    split at h3
    · cases h3
    · rename_i h0; cases h3; exact pow3_div h1 h2 h0
  · refine dvd ?_
    intro f hf b a v h1 h2 h3; cases hf
    simp only at h3
    split at h3
    · cases h3
    · cases h3
      show (3 : Int) ∣ b.fmod a
      rw [Int.fmod_def]
      exact Int.dvd_sub h1 (Int.dvd_mul_of_dvd_left h2)
  · refine closed_absurd h hr (fun v => v ≠ 10) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) ?_ (fun n e => absurd e (nopush n))
    intro x f hx hf
    have := onlyb x f hx hf; subst this
    intro b a v h1 h2 h3; cases hf
    simp only at h3
    cases h3; split <;> decide

theorem maker_ne {o : Op} (h : Maker o) :
    o ≠ .nop ∧ o ≠ .halt ∧ o ≠ .printChr ∧ o ≠ .readNum ∧ o ≠ .readChr ∧ o ≠ .br ∧ o ≠ .dup ∧ o ≠ .printNum := by
  rcases h with h | ⟨n, e⟩
  · exact arith_ne h
  · subst e; simp

/-- **정리 2.** 문자 입력(밯)을 쓰지 않는 풀이에는 한글이 7자 이상 있다. (무한 정밀도 정수) -/
theorem lower7 (h : Solves id src) (hr : ¬ Uses src .readChr) : 7 ≤ hangulCount src := by
  obtain ⟨a, b, hab, ha, hb, ua, ub⟩ := need_two_makers h hr
  have na := maker_ne ha; have nb := maker_ne hb
  have hread : Uses src .readNum := (need_read h).resolve_right hr
  refine count_ops src [a, b, .readNum, .halt, .printChr, .br, .dup] ?_ ?_
  · simp_all
  · intro x hx
    simp at hx
    rcases hx with e | e | e | e | e | e | e <;> subst e
    · exact ⟨na.1, ua⟩
    · exact ⟨nb.1, ub⟩
    · exact ⟨by decide, hread⟩
    · exact ⟨by decide, need_halt h⟩
    · exact ⟨by decide, need_printChr h⟩
    · exact ⟨by decide, need_br h⟩
    · exact ⟨by decide, need_dup h⟩

/-- **정리 3.** 입력은 방, 출력에 망을 쓰는 보통의 풀이에는 한글이 8자 이상 있다. -/
theorem lower8 (h : Solves id src) (hr : ¬ Uses src .readChr) (hp : Uses src .printNum) :
    8 ≤ hangulCount src := by
  obtain ⟨a, b, hab, ha, hb, ua, ub⟩ := need_two_makers h hr
  have na := maker_ne ha; have nb := maker_ne hb
  have hread : Uses src .readNum := (need_read h).resolve_right hr
  refine count_ops src [a, b, .readNum, .halt, .printChr, .br, .dup, .printNum] ?_ ?_
  · simp_all
  · intro x hx
    simp at hx
    rcases hx with e | e | e | e | e | e | e | e <;> subst e
    · exact ⟨na.1, ua⟩
    · exact ⟨nb.1, ub⟩
    · exact ⟨by decide, hread⟩
    · exact ⟨by decide, need_halt h⟩
    · exact ⟨by decide, need_printChr h⟩
    · exact ⟨by decide, need_br h⟩
    · exact ⟨by decide, need_dup h⟩
    · exact ⟨by decide, hp⟩


end Aheui


/- ════════ 3-1. 실례: 격자에서 흐름도로 ════════ -/

/-!
  # 실례의 정당성 (1) — 격자에서 제어 흐름 그래프로
-/
namespace Aheui

/-- 빠붕뮿더벌쌴수순 / 처써샤하쑿방뿌 / 투싸섷뭉파뿌쎤쟈 : 한글 23자 + 줄바꿈 2개 -/
def code23 : List Char :=
  ['빠','붕','뮿','더','벌','쌴','수','순','\n',
   '처','써','샤','하','쑿','방','뿌','\n',
   '투','싸','섷','뭉','파','뿌','쎤','쟈']

inductive Nd where
  | n0 | n1 | n2 | n3 | n4 | n5 | n6 | n7 | n8 | n9 | n10 | n11 | n12 | n13 | n14 | n15 | n16 | n17
  | n18 | n19 | n20 | n21 | n22
  deriving DecidableEq, Repr
open Nd

def Nd.all : List Nd :=
  [n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,n22]

theorem Nd.mem_all (p : Nd) : p ∈ Nd.all := by cases p <;> decide

def ops : Nd → Op
  | n0 => .dup | n1 => .readNum | n2 => .sel 4 | n3 => .mov 0 | n4 => .cmp | n5 => .br | n6 => .sel 0
  | n7 => .sub | n8 => .dup | n9 => .dup | n10 => .mov 27 | n11 => .mov 4 | n12 => .readNum | n13 => .mov 4
  | n14 => .sel 0 | n15 => .swap | n16 => .push 5 | n17 => .add | n18 => .printNum | n19 => .printChr
  | n20 => .halt | n21 => .sel 27 | n22 => .mov 0

def nxt : Nd → Bool → Nd
  | n0, true => n1 | n0, false => n2
  | n1, true => n3 | n1, false => n22
  | n2, true => n4 | n2, false => n4
  | n3, true => n5 | n3, false => n6
  | n4, true => n7 | n4, false => n8
  | n5, true => n9 | n5, false => n3
  | n6, true => n10 | n6, false => n5
  | n7, true => n0 | n7, false => n5
  | n8, true => n11 | n8, false => n12
  | n9, true => n13 | n9, false => n14
  | n10, true => n15 | n10, false => n16
  | n11, true => n2 | n11, false => n17
  | n12, true => n9 | n12, false => n10
  | n13, true => n15 | n13, false => n7
  | n14, true => n9 | n14, false => n13
  | n15, true => n8 | n15, false => n18
  | n16, true => n17 | n16, false => n11
  | n17, true => n19 | n17, false => n16
  | n18, true => n17 | n18, false => n20
  | n19, true => n21 | n19, false => n21
  | n20, true => n10 | n20, false => n6
  | n21, true => n22 | n21, false => n18
  | n22, true => n21 | n22, false => n7

def pos : Nd → Nat × Nat
  | n0 => (0, 0) | n1 => (0, 1) | n2 => (0, 7) | n3 => (1, 1) | n4 => (2, 7) | n5 => (1, 0) | n6 => (1, 2)
  | n7 => (2, 0) | n8 => (2, 5) | n9 => (1, 6) | n10 => (1, 4) | n11 => (0, 5) | n12 => (1, 5) | n13 => (2, 6)
  | n14 => (0, 6) | n15 => (2, 4) | n16 => (0, 4) | n17 => (0, 3) | n18 => (2, 3) | n19 => (0, 2)
  | n20 => (1, 3) | n21 => (2, 2) | n22 => (2, 1)

/-- 방향을 새로 정하는 모음(ㅏㅑㅓㅕㅗㅛㅜㅠ)이면 그 방향과 걸음 -/
def setV (v : Nat) : Option (Dir × Nat) :=
    match v with
    | 0 => some (.right, 1) | 2 => some (.right, 2)
    | 4 => some (.left, 1)  | 6 => some (.left, 2)
    | 8 => some (.up, 1)    | 12 => some (.up, 2)
    | 13 => some (.down, 1) | 17 => some (.down, 2)
    | _ => none

theorem turnV_of_set {v : Nat} {x : Dir × Nat} (h : setV v = some x) (d : Dir) (s : Nat) :
    turnV v d s = x := by
  unfold setV at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · exact absurd h (by simp)

def setTurn (ch : Char) : Option (Dir × Nat) :=
  if isHangul ch then setV ((ch.toNat - 0xAC00) / 28 % 21) else none

theorem turn_of_set {ch : Char} {x : Dir × Nat} (h : setTurn ch = some x) (d : Dir) (s : Nat) :
    turn ch d s = x := by
  unfold setTurn at h
  unfold turn
  by_cases hh : isHangul ch = true
  · rw [if_pos hh] at h ⊢; exact turnV_of_set h d s
  · rw [if_neg hh] at h; exact absurd h (by simp)

/-- 빈칸을 건너뛰어 다음 글자에 닿는다. -/
def hop (g : List (List Char)) (d : Dir) (s : Nat) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _ => none
  | f+1, q =>
    match cellAt g q.1 q.2 with
    | some _ => some q
    | none => hop g d s f (advance g q.1 q.2 d s)

theorem hop_eval {g d s q'} : ∀ {f q}, hop g d s f q = some q' →
    ∃ n, ∀ w k m, eval w g (n + k) ⟨q.1, q.2, d, s⟩ m = eval w g k ⟨q'.1, q'.2, d, s⟩ m := by
  intro f
  induction f with
  | zero => intro q h; cases h
  | succ f ih =>
    intro q h
    unfold hop at h
    split at h
    · injection h with h; subst h; exact ⟨0, fun w k m => by rw [Nat.zero_add]⟩
    · rename_i hc
      obtain ⟨n, hn⟩ := ih h
      refine ⟨n + 1, fun w k m => ?_⟩
      have e : n + 1 + k = (n + k) + 1 := by omega
      rw [e, ← hn w k m]
      have hf : fetch g ⟨q.1, q.2, d, s⟩ = .nop := by simp only [fetch, hc]
      have hx : next g ⟨q.1, q.2, d, s⟩ true
          = ⟨(advance g q.1 q.2 d s).1, (advance g q.1 q.2 d s).2, d, s⟩ := by
        simp only [next, hc]; rfl
      simp only [eval, hf, exec, hx]
      cases eval w g (n + k) ⟨(advance g q.1 q.2 d s).1, (advance g q.1 q.2 d s).2, d, s⟩ m <;> simp

/-- 노드 하나에 대한 유한 검사 -/
def nodeOK (g : List (List Char)) (p : Nd) : Bool :=
  match cellAt g (pos p).1 (pos p).2 with
  | none => false
  | some ch =>
    decide (opOf ch = ops p) &&
    match setTurn ch with
    | none => false
    | some (d, s) =>
      decide (hop g d s 9 (advance g (pos p).1 (pos p).2 d s) = some (pos (nxt p true))) &&
      decide (hop g d.rev s 9 (advance g (pos p).1 (pos p).2 d.rev s) = some (pos (nxt p false)))

theorem all_ok : Nd.all.all (nodeOK (rows code23)) = true := by decide +kernel

theorem node_ok (p : Nd) : nodeOK (rows code23) p = true :=
  List.all_eq_true.1 all_ok p (Nd.mem_all p)

theorem grid_fetch (p : Nd) (d : Dir) (s : Nat) :
    fetch (rows code23) ⟨(pos p).1, (pos p).2, d, s⟩ = ops p := by
  have h := node_ok p
  unfold nodeOK at h
  unfold fetch
  split at h
  · cases h
  · rename_i ch hc
    simp only [hc]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- 노드 p 를 마치면 (빈칸 n 개를 지나) 노드 `nxt p f` 에 닿는다. -/
theorem grid_next (p : Nd) (f : Bool) (d : Dir) (s : Nat) : ∃ d' s' n, ∀ w k m,
    eval w (rows code23) (n + k) (next (rows code23) ⟨(pos p).1, (pos p).2, d, s⟩ f) m
      = eval w (rows code23) k ⟨(pos (nxt p f)).1, (pos (nxt p f)).2, d', s'⟩ m := by
  have h := node_ok p
  unfold nodeOK at h
  split at h
  · cases h
  · rename_i ch hc
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    split at h2
    · cases h2
    · rename_i d0 s0 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      unfold next
      simp only [hc, turn_of_set ht]
      cases f with
      | true => obtain ⟨n, hn⟩ := hop_eval h2.1; exact ⟨d0, s0, n, hn⟩
      | false => obtain ⟨n, hn⟩ := hop_eval h2.2; exact ⟨d0.rev, s0, n, hn⟩

theorem start_pos : start = ⟨(pos n0).1, (pos n0).2, .down, 1⟩ := rfl

end Aheui


/- ════════ 3-2. 실례: 추상 기계 ════════ -/

/-!
  # 실례의 정당성 (2) — 추상 기계
  프로그램이 쓰는 저장 공간은 기본 스택 A, ㄴ 스택 S, 통로 P 셋뿐이다.
-/
namespace Aheui
open Nd

inductive Reg where | A | S | P
  deriving DecidableEq

def Reg.ix : Reg → Nat | .A => 0 | .S => 4 | .P => 27

/-- 추상 상태 -/
structure St where
  r : Reg
  a : List Int
  s : List Int
  p : List Int
  inp : List Char

def St.get (t : St) : Reg → List Int | .A => t.a | .S => t.s | .P => t.p
def St.put (t : St) (r : Reg) (l : List Int) : St :=
  match r with
  | .A => { t with a := l } | .S => { t with s := l } | .P => { t with p := l }

/-- 추상 상태가 나타내는 실제 메모리. `last` 는 통로의 마지막 값(이 프로그램은 쓰지 않는다). -/
def conc (t : St) (last : Int) : Mem :=
  ⟨t.r.ix, fun i => if i = 0 then t.a else if i = 4 then t.s else if i = 27 then t.p else [], last, t.inp⟩

/-- 추상 명령 -/
inductive AOp where
  | dup | read | sel (r : Reg) | mov (r : Reg) | cmp | br | sub | swap | push5 | add | pnum | pchr | halt

def AOp.op : AOp → Op
  | .dup => .dup | .read => .readNum | .sel r => .sel r.ix | .mov r => .mov r.ix | .cmp => .cmp | .br => .br
  | .sub => .sub | .swap => .swap | .push5 => .push 5 | .add => .add | .pnum => .printNum | .pchr => .printChr
  | .halt => .halt

/-- 추상 명령의 실행: (성공 여부, 출력, 다음 상태). `none` 은 다루지 않는 경우. -/
def AOp.run (w : Int → Int) (o : AOp) (t : St) : Option (Bool × List Char × St) :=
  match o with
  | .dup => match t.r, t.get t.r with
    | .P, _ => none
    | _, [] => some (false, [], t)
    | r, x :: l => some (true, [], t.put r (x :: x :: l))
  | .read => match parseNum t.inp with
    | none => none
    | some (v, rest) => some (true, [], { t with inp := rest }.put t.r (v :: t.get t.r))
  | .sel r => some (true, [], { t with r := r })
  | .mov r => match t.get t.r with
    | [] => some (false, [], t)
    | x :: l => let t' := t.put t.r l; some (true, [], t'.put r (x :: t'.get r))
  | .cmp => match t.get t.r with
    | x :: y :: l => some (true, [], t.put t.r ((if x ≤ y then 1 else 0) :: l))
    | _ => some (false, [], t)
  | .br => match t.get t.r with
    | [] => some (false, [], t)
    | x :: l => some (decide (x ≠ 0), [], t.put t.r l)
  | .sub => match t.get t.r with
    | x :: y :: l => some (true, [], t.put t.r (w (y - x) :: l))
    | _ => some (false, [], t)
  | .add => match t.get t.r with
    | x :: y :: l => some (true, [], t.put t.r (w (y + x) :: l))
    | _ => some (false, [], t)
  | .swap => match t.get t.r with
    | x :: y :: l => some (true, [], t.put t.r (y :: x :: l))
    | _ => some (false, [], t)
  | .push5 => some (true, [], t.put t.r (5 :: t.get t.r))
  | .pnum => match t.get t.r with
    | [] => some (false, [], t)
    | x :: l => some (true, showInt x, t.put t.r l)
  | .pchr => match t.get t.r with
    | [] => some (false, [], t)
    | x :: l => some (true, [chr x], t.put t.r l)
  | .halt => none

theorem conc_sel (t : St) (last) : (conc t last).sel = t.r.ix := rfl
theorem conc_sto (t : St) (last) (r : Reg) : (conc t last).sto r.ix = t.get r := by
  cases r <;> rfl

theorem conc_set (t : St) (last) (r : Reg) (l : List Int) :
    (conc t last).set r.ix l = conc (t.put r l) last := by
  unfold conc Mem.set
  cases r <;> simp only [St.put, Reg.ix, Mem.mk.injEq, true_and, and_true] <;> funext i <;>
    by_cases h0 : i = 0 <;> by_cases h4 : i = 4 <;> by_cases h27 : i = 27 <;> simp_all

theorem ins_ix (r : Reg) (v : Int) (l : List Int) : ins r.ix v l = v :: l := by
  cases r <;> rfl

theorem conc_push (t : St) (last) (r : Reg) (v : Int) :
    ∃ last', (conc t last).push r.ix v = conc (t.put r (v :: t.get r)) last' := by
  refine ⟨if r.ix = 27 then v else last, ?_⟩
  unfold Mem.push
  rw [ins_ix, conc_sto, conc_set]
  rfl

theorem put_r (t : St) (r : Reg) (l) : (t.put r l).r = t.r := by cases r <;> rfl
theorem put_inp (t : St) (r : Reg) (l) : (t.put r l).inp = t.inp := by cases r <;> rfl

theorem run_sound {w o t f out t'} (h : AOp.run w o t = some (f, out, t')) (last : Int) :
    ∃ last', exec w o.op (conc t last) = .ok f out (conc t' last') := by
  cases o with
  | halt => cases h
  | sel r => 
    simp only [AOp.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨last, rfl⟩
  | read =>
    simp only [AOp.run] at h
    split at h
    · cases h
    · rename_i v rest hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨l', hl⟩ := conc_push { t with inp := rest } last t.r v
      refine ⟨l', ?_⟩
      have : (conc t last).inp = t.inp := rfl
      simp only [AOp.op, exec, this, hp]
      have e : ({ conc t last with inp := rest } : Mem) = conc { t with inp := rest } last := rfl
      rw [e]
      show Eff.ok true [] ((conc { t with inp := rest } last).push t.r.ix v) = _
      rw [hl]
      cases t.r <;> rfl
  | push5 =>
    simp only [AOp.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨l', hl⟩ := conc_push t last t.r 5
    exact ⟨l', by simp only [AOp.op, exec, conc_sel]; exact congrArg _ hl⟩
  | dup =>
    simp only [AOp.run] at h
    simp only [AOp.op, exec, conc_sel, conc_sto]
    split at h
    · cases h
    · rename_i hg hP
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg]⟩
    · rename_i hg hP
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨last, ?_⟩
      simp only [hg]
      have : t.r.ix ≠ 27 := by
        cases hr : t.r with
        | A => decide
        | S => decide
        | P => exact absurd hr (by simpa using hP)
      rw [if_neg this, conc_set]
  | mov r =>
    simp only [AOp.run] at h
    simp only [AOp.op, exec, conc_sel, conc_sto]
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg]⟩
    · rename_i x l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [hg, conc_set]
      obtain ⟨l', hl⟩ := conc_push (t.put t.r l) last r x
      exact ⟨l', congrArg _ hl⟩
  | cmp => 
    simp only [AOp.run] at h
    simp only [AOp.op, exec, bin, conc_sel, conc_sto]
    split at h
    · rename_i x y l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg, ins_ix, conc_set]⟩
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨last, ?_⟩
      first
        | rfl
        | (split
           · rename_i a b l e; exact absurd e (hg a b l)
           · rfl)
  | sub => 
    simp only [AOp.run] at h
    simp only [AOp.op, exec, bin, conc_sel, conc_sto]
    split at h
    · rename_i x y l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg, ins_ix, conc_set]⟩
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨last, ?_⟩
      first
        | rfl
        | (split
           · rename_i a b l e; exact absurd e (hg a b l)
           · rfl)
  | add => 
    simp only [AOp.run] at h
    simp only [AOp.op, exec, bin, conc_sel, conc_sto]
    split at h
    · rename_i x y l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg, ins_ix, conc_set]⟩
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨last, ?_⟩
      first
        | rfl
        | (split
           · rename_i a b l e; exact absurd e (hg a b l)
           · rfl)
  | swap => 
    simp only [AOp.run] at h
    simp only [AOp.op, exec, conc_sel, conc_sto]
    split at h
    · rename_i x y l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg, conc_set]⟩
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨last, ?_⟩
      first
        | rfl
        | (split
           · rename_i a b l e; exact absurd e (hg a b l)
           · rfl)
  | br => 
    simp only [AOp.run] at h
    simp only [AOp.op, exec, conc_sel, conc_sto]
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg]⟩
    · rename_i x l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg, conc_set]⟩
  | pnum => 
    simp only [AOp.run] at h
    simp only [AOp.op, exec, conc_sel, conc_sto]
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg]⟩
    · rename_i x l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg, conc_set]⟩
  | pchr => 
    simp only [AOp.run] at h
    simp only [AOp.op, exec, conc_sel, conc_sto]
    split at h
    · rename_i hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg]⟩
    · rename_i x l hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨last, by simp only [hg, conc_set]⟩

def aop : Nd → AOp
  | n0 => .dup | n1 => .read | n2 => .sel .S | n3 => .mov .A | n4 => .cmp | n5 => .br | n6 => .sel .A
  | n7 => .sub | n8 => .dup | n9 => .dup | n10 => .mov .P | n11 => .mov .S | n12 => .read | n13 => .mov .S
  | n14 => .sel .A | n15 => .swap | n16 => .push5 | n17 => .add | n18 => .pnum | n19 => .pchr
  | n20 => .halt | n21 => .sel .P | n22 => .mov .A

theorem aop_op (p : Nd) : (aop p).op = ops p := by cases p <;> rfl

/-- 실제 실행에서 쓰이는 갈래. 나머지는 유효한 입력에서 한 번도 쓰이지 않는다. -/
def live : Nd → Bool → Bool
  | n0, _ | n3, _ | n4, _ | n5, _ | n7, _ | n8, _ | n9, _ | n15, _ | n17, _ | n18, _ | n22, _ => true
  | n20, _ => false
  | _, f => f

/-- 노드 p, 상태 t 에서 시작해 `out` 을 출력하고 ㅎ 에서 현재 스택이 빈 채로(= 종료 코드 0) 끝난다.
  쓰인 갈래는 모두 `live` 이다. -/
inductive Run (w : Int → Int) : Nd → St → List Char → Prop
  | halt {t} : t.get t.r = [] → Run w n20 t []
  | tau {p t f t' out} : live p f = true → (aop p).run w t = some (f, [], t') → Run w (nxt p f) t' out → Run w p t out
  | emit {p t f o t' out} : live p f = true → (aop p).run w t = some (f, o, t') → Run w (nxt p f) t' out →
      Run w p t (o ++ out)

theorem run_eval {w p t out} (h : Run w p t out) : ∀ d s last,
    ∃ n, eval w (rows code23) n ⟨(pos p).1, (pos p).2, d, s⟩ (conc t last) = some out := by
  have key : ∀ {p t f o t' out}, (aop p).run w t = some (f, o, t') →
      (∀ d s last, ∃ n, eval w (rows code23) n ⟨(pos (nxt p f)).1, (pos (nxt p f)).2, d, s⟩ (conc t' last) = some out) →
      ∀ d s last, ∃ n, eval w (rows code23) n ⟨(pos p).1, (pos p).2, d, s⟩ (conc t last) = some (o ++ out) := by
    intro p t f o t' out h1 ih d s last
    obtain ⟨last', h2⟩ := run_sound h1 last
    obtain ⟨d', s', n, hn⟩ := grid_next p f d s
    obtain ⟨k, hk⟩ := ih d' s' last'
    refine ⟨n + k + 1, ?_⟩
    simp only [eval, grid_fetch]
    rw [aop_op] at h2
    rw [h2]
    simp only [hn, hk, Option.map]
  induction h with
  | halt _ => intro d s last; exact ⟨1, by simp only [eval, grid_fetch]; rfl⟩
  | tau _ h1 _ ih => intro d s last; exact key h1 ih d s last
  | emit _ h1 _ ih => intro d s last; exact key h1 ih d s last

end Aheui


/- ════════ 3-3. 실례: 입력 해석과 정렬 ════════ -/

/-!
  # 실례의 정당성 (3) — 입력 해석과 정렬에 관한 보조정리
-/
namespace Aheui

/-! ## 십진 표기의 왕복 -/

theorem digit_spec : ∀ k, k < 10 → (digit k).isDigit = true ∧ (digit k).toNat - 48 = k := by
  intro k hk
  match k, hk with
  | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
  | 5, _ => decide | 6, _ => decide | 7, _ => decide | 8, _ => decide | 9, _ => decide
  | n+10, h => exact absurd h (by omega)

theorem digitsVal_snoc (l : List Char) (c : Char) : digitsVal (l ++ [c]) = 10 * digitsVal l + (c.toNat - 48) := by
  simp [digitsVal, List.foldl_append]

theorem showNatAux_spec : ∀ f n, n ≤ f →
    (∀ c ∈ showNatAux f n, c.isDigit = true) ∧ digitsVal (showNatAux f n) = n ∧ showNatAux f n ≠ [] := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    refine ⟨?_, ?_, ?_⟩ <;> decide
  | succ f ih =>
    intro n hn
    unfold showNatAux
    split
    · rename_i h
      have := digit_spec n h
      refine ⟨?_, ?_, by simp⟩
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact this.1
      · simp only [digitsVal, List.foldl]; omega
    · rename_i h
      have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨h1, h2, _⟩ := ih (n / 10) (by omega)
      have hd := digit_spec (n % 10) (Nat.mod_lt _ (by omega))
      refine ⟨?_, ?_, by simp⟩
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h1 c hc
        · simp only [List.mem_singleton] at hc; subst hc; exact hd.1
      · rw [digitsVal_snoc, h2, hd.2]; omega

theorem takeDigits_app (ds : List Char) (h : ∀ c ∈ ds, c.isDigit = true) (rest : List Char) :
    takeDigits (ds ++ '\n' :: rest) = (ds, '\n' :: rest) := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
    have h1 := h c List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, takeDigits, h1, if_true, h2]

theorem parse_digits (n : Nat) (rest : List Char) :
    takeDigits (showNat n ++ '\n' :: rest) = (showNat n, '\n' :: rest) ∧ showNat n ≠ [] ∧ digitsVal (showNat n) = n := by
  obtain ⟨h1, h2, h3⟩ := showNatAux_spec n n (Nat.le_refl _)
  exact ⟨takeDigits_app _ h1 rest, h3, h2⟩

theorem parseNum_show (v : Int) (rest : List Char) :
    parseNum (showInt v ++ '\n' :: rest) = some (v, rest) := by
  cases v with
  | ofNat n =>
    obtain ⟨h1, h2, h3⟩ := parse_digits n rest
    have hne : ∀ r, showNat n ++ '\n' :: rest ≠ '-' :: r := by
      intro r e
      have hd := (showNatAux_spec n n (Nat.le_refl _)).1
      cases hs : showNat n with
      | nil => exact h2 hs
      | cons c cs =>
        rw [hs] at e
        simp only [List.cons_append, List.cons.injEq] at e
        have := hd c (by show c ∈ showNat n; rw [hs]; exact List.mem_cons_self)
        rw [e.1] at this
        exact absurd this (by decide)
    show parseNum (showNat n ++ '\n' :: rest) = _
    unfold parseNum
    split
    rename_i neg r heq
    split at heq
    · rename_i r' he; exact absurd he (hne r')
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp [h1, h2, h3, skipWs]
  | negSucc n =>
    obtain ⟨h1, h2, h3⟩ := parse_digits (n+1) rest
    show parseNum ('-' :: (showNat (n+1) ++ '\n' :: rest)) = _
    unfold parseNum
    simp only [h1, h2, h3, skipWs]
    simp
    omega

theorem text_cons (y : Int) (ys : List Int) : text (y :: ys) = showInt y ++ '\n' :: text ys := by
  simp [text]

/-! ## 삽입 정렬 함수의 성질 -/

theorem ins_comm (x y : Int) (l : List Int) :
    insertSorted x (insertSorted y l) = insertSorted y (insertSorted x l) := by
  induction l with
  | nil =>
    simp only [insertSorted]
    by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x <;> simp [h1, h2]
    · omega
    · omega
  | cons z l ih =>
    simp only [insertSorted]
    by_cases h1 : y ≤ z <;> by_cases h2 : x ≤ z <;> by_cases h3 : x ≤ y <;> by_cases h4 : y ≤ x <;>
      simp [insertSorted, h1, h2, h3, h4, ih] <;> omega

theorem sort_perm {l l' : List Int} (h : l.Perm l') : sort l = sort l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sort, ih]
  | swap x y l => simp only [sort]; exact ins_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem mem_insertSorted {x y : Int} {l : List Int} : x ∈ insertSorted y l → x = y ∨ x ∈ l := by
  induction l with
  | nil => intro h; simpa [insertSorted] using h
  | cons z l ih =>
    intro h
    unfold insertSorted at h
    split at h
    · simpa using h
    · rcases List.mem_cons.1 h with h | h
      · right; simp [h]
      · rcases ih h with h | h
        · left; exact h
        · right; simp [h]

theorem mem_sort {x : Int} {l : List Int} (h : x ∈ sort l) : x ∈ l := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    rcases mem_insertSorted h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

theorem insertSorted_min {m : Int} {l : List Int} (h : ∀ x ∈ l, m ≤ x) : insertSorted m l = m :: l := by
  cases l with
  | nil => rfl
  | cons y l => simp only [insertSorted, if_pos (h y List.mem_cons_self)]

/-- 최솟값 m 을 뽑아낸 나머지 Q 를 정렬하면 전체를 정렬한 것과 같다. -/
theorem sort_min {m : Int} {Q l : List Int} (hp : (m :: Q).Perm l) (hm : ∀ x ∈ l, m ≤ x) :
    sort l = m :: sort Q.reverse := by
  rw [← sort_perm hp, sort_perm (List.reverse_perm Q)]
  show insertSorted m (sort Q) = _
  exact insertSorted_min (fun x hx => hm x (hp.mem_iff.1 (List.mem_cons_of_mem _ (mem_sort hx))))

end Aheui


/- ════════ 3-4. 실례: 본 증명 ════════ -/

/-!
  # 실례의 정당성 (4) — 본 증명
-/
namespace Aheui
open Nd

/-- 산술 결과의 정규화 w 가 작은 수를 바꾸지 않는다 (무한 정밀도, 64비트 모두 해당) -/
def Small (w : Int → Int) : Prop := ∀ v : Int, 0 ≤ v → v ≤ 1000 → w v = v

variable {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine Run.tau rfl rfl ?_)

theorem br_run {v : Int} {a l p : List Int} {i : List Char} :
    AOp.br.run w ⟨.S, a, v :: l, p, i⟩ = some (decide (v ≠ 0), [], ⟨.S, a, l, p, i⟩) := rfl

/-! ## 1단계: 읽기 -/

theorem phase_n {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest))
    (h : Run w n9 ⟨.S, [], [N], [], rest⟩ out) : Run w n0 ⟨.A, [], [], [], inp⟩ out := by
  tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.S, [], [N], [], rest⟩) rfl ?_ h
  show AOp.read.run w ⟨.S, [], [], [], inp⟩ = _
  simp only [AOp.run, hp]; rfl

/-- 카운터가 c (≥ 1) 일 때 수 하나를 읽고 5번 노드(ㅊ)에 닿는다. -/
theorem read_one (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : Run w n5 ⟨.S, y :: acc, [(c - 1 : Nat), (c - 1 : Nat)], [], text ys⟩ out) :
    Run w n9 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ out := by
  tau; tau; tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩) rfl ?_ ?_
  · show AOp.cmp.run w ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ = _
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  refine Run.tau (f := true) (t' := ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩) rfl ?_ ?_
  · show AOp.sub.run w ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ = _
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  tau
  refine Run.tau (f := true) (t' := ⟨.S, acc, [y, ((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩) rfl ?_ ?_
  · show AOp.read.run w ⟨.S, acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ = _
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  tau
  exact h

theorem phase_read (hw : Small w) : ∀ (ys : List Int) (acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    Run w n10 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ out →
    Run w n9 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_one hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine Run.tau (f := false) (t' := ⟨.S, y :: acc, [0], [], []⟩) rfl ?_ ?_
      · exact br_run
      tau; tau; tau; tau
      exact h
    | cons z zs =>
      refine Run.tau (f := true) (t' := ⟨.S, y :: acc, [((z :: zs).length : Int)], [], text (z :: zs)⟩) rfl ?_ ?_
      · refine br_run.trans ?_
        have : ((z :: zs).length : Int) ≠ 0 := by simp only [List.length_cons]; omega
        simp only [this, ne_eq, not_false_eq_true, decide_true]
      refine ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) ?_
      simpa using h

/-! ## 2단계: 최솟값 고르기 -/

/-- 맨 위의 두 수를 S 에 옮겨 비교하고 5번 노드에 닿는다. -/
theorem compare {a b : Int} {r P : List Int} {i : List Char}
    (h : Run w n5 ⟨.S, a :: b :: r, [if a ≤ b then 1 else 0], P, i⟩ out) :
    Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out := by
  tau; tau; tau; tau; tau
  exact h

/-- 15번 노드에서 한 번 뒤집어 비교를 준비한다. -/
theorem prep {a b : Int} {r P : List Int} {i : List Char}
    (h : Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out) :
    Run w n15 ⟨.A, a :: b :: r, [], P, i⟩ out := by
  tau; tau; tau; tau; tau; tau; tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.S, b :: a :: r, [], P, i⟩) rfl ?_ ?_
  · show AOp.br.run w ⟨.S, b :: a :: r, [if b ≤ b then 1 else 0], P, i⟩ = _
    rw [br_run, if_pos (Int.le_refl _)]; rfl
  tau; tau; tau; tau; tau
  exact h

/-- 큰 쪽이 맨 위에 있으면 통로로 보낸다. -/
theorem drop_big {a b : Int} (hab : ¬ a ≤ b) {r P : List Int} {i : List Char}
    (h : Run w n15 ⟨.A, b :: r, [], a :: P, i⟩ out) :
    Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out := by
  refine compare ?_
  refine Run.tau (f := false) (t' := ⟨.S, a :: b :: r, [], P, i⟩) rfl ?_ ?_
  · rw [if_neg hab]; exact br_run
  tau; tau; tau
  exact h

/-- 작은 쪽이 맨 위에 있으면 뒤집어서 다시 비교한다. -/
theorem flip {a b : Int} (hab : a < b) {r P : List Int} {i : List Char}
    (h : Run w n15 ⟨.A, a :: r, [], b :: P, i⟩ out) :
    Run w n8 ⟨.A, a :: b :: r, [b], P, i⟩ out := by
  refine compare ?_
  refine Run.tau (f := true) (t' := ⟨.S, a :: b :: r, [], P, i⟩) rfl ?_ ?_
  · rw [if_pos (by omega)]; exact br_run
  tau; tau; tau; tau; tau
  exact drop_big (by omega) h

theorem phase_select : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, Run w n18 ⟨.A, [m], [], Q ++ P, i⟩ out → Run w n15 ⟨.A, a :: r, [], P, i⟩ out := by
  intro r
  induction r with
  | nil =>
    intro a P _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    tau
    exact h
  | cons b r ih =>
    intro a P hn
    have hn1 := List.nodup_cons.1 hn
    have hn2 := List.nodup_cons.1 hn1.2
    have hne : a ≠ b := fun e => hn1.1 (by simp [e])
    by_cases hab : a ≤ b
    · have hlt : a < b := by omega
      obtain ⟨m, Q, hp, hm, hr⟩ := ih a (b :: P)
        (List.nodup_cons.2 ⟨fun h => hn1.1 (List.mem_cons_of_mem _ h), hn2.2⟩)
      refine ⟨m, Q ++ [b], ?_, ?_, ?_⟩
      · have h1 : (m :: (Q ++ [b])).Perm (b :: (m :: Q)) := by
          have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [b])
          simpa using this
        exact h1.trans ((List.Perm.cons b hp).trans (List.Perm.swap a b r))
      · intro x hx
        have ha := hm a List.mem_cons_self
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact hm x (List.mem_cons_of_mem _ hx)
      · intro i out h
        exact prep (flip hlt (hr i out (by simpa using h)))
    · obtain ⟨m, Q, hp, hm, hr⟩ := ih b (a :: P) hn1.2
      refine ⟨m, Q ++ [a], ?_, ?_, ?_⟩
      · have h1 : (m :: (Q ++ [a])).Perm (a :: (m :: Q)) := by
          have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [a])
          simpa using this
        exact h1.trans (List.Perm.cons a hp)
      · intro x hx
        have hb := hm b List.mem_cons_self
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hm x hx
      · intro i out h
        exact prep (drop_big hab (hr i out (by simpa using h)))

/-! ## 3단계: 출력과 되돌리기 -/

theorem phase_back : ∀ (R A : List Int) (i : List Char),
    Run w n10 ⟨.A, R.reverse ++ A, [], [], i⟩ out → Run w n22 ⟨.P, A, [], R, i⟩ out := by
  intro R
  induction R with
  | nil => intro A i h; tau; tau; tau; tau; tau; exact h
  | cons x R ih =>
    intro A i h
    tau; tau
    exact ih (x :: A) i (by simpa using h)

theorem phase_print (hw : Small w) {m : Int} {R : List Int} {i : List Char}
    (h : Run w n10 ⟨.A, R.reverse, [], [], i⟩ out) :
    Run w n18 ⟨.A, [m], [], R, i⟩ (showInt m ++ '\n' :: out) := by
  refine Run.emit (f := true) (t' := ⟨.A, [], [], R, i⟩) rfl rfl ?_
  tau; tau; tau; tau
  refine Run.tau (f := true) (t' := ⟨.A, [10], [], R, i⟩) rfl ?_ ?_
  · show AOp.add.run w ⟨.A, [5, 5], [], R, i⟩ = _
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  show Run w n19 _ (['\n'] ++ out)
  refine Run.emit (f := true) (t' := ⟨.A, [], [], R, i⟩) rfl rfl ?_
  tau
  exact phase_back R [] i (by simpa using h)

/-! ## 전체 -/

theorem main_loop (hw : Small w) : ∀ (n : Nat) (l : List Int), l.length = n → l.Nodup → ∀ i,
    Run w n10 ⟨.A, 0 :: l, [], [], i⟩ (text (sort l)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _ i
    have : l = [] := List.length_eq_zero_iff.1 hl
    subst this
    tau; tau; tau
    exact Run.halt rfl
  | succ n ih =>
    intro l hl hn i
    cases l with
    | nil => cases hl
    | cons a r =>
      tau
      obtain ⟨m, Q, hp, hm, hr⟩ := phase_select (w := w) r a [0] hn
      refine hr i _ ?_
      rw [sort_min hp hm, text_cons]
      refine phase_print hw ?_
      have e : (Q ++ [0]).reverse = 0 :: Q.reverse := by simp
      rw [e]
      have hlen : Q.length = n := by
        have := hp.length_eq
        simp only [List.length_cons] at this hl; omega
      refine ih Q.reverse (by simpa using hlen) ?_ i
      have := (hp.nodup_iff.2 hn)
      exact (List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 this).2

/-- 서로 다른 정수 N 개(1 ≤ N ≤ 1000)에 대해, 정답을 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code23_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    Run w n0 ⟨.A, [], [], [], inputText xs⟩ (text (sort xs)) := by
  refine phase_n (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) ?_
  refine phase_read hw xs [] h1 h2 ?_
  have := main_loop hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

theorem mem0_conc (xs : List Int) : mem0 xs = conc ⟨.A, [], [], [], inputText xs⟩ 0 := by
  unfold mem0 conc
  simp only [Mem.mk.injEq, and_true, true_and]
  refine ⟨rfl, ?_⟩
  funext i
  by_cases h0 : i = 0
  · simp [h0]
  · by_cases h4 : i = 4
    · simp [h4]
    · by_cases h27 : i = 27 <;> simp [h0, h4]

/-- **상한 (실례)**: 23자 + 줄바꿈 2개짜리 코드가 BOJ 2750 을 푼다. -/
theorem code23_solves (hw : Small w) : Solves w code23 := by
  intro xs hv
  obtain ⟨h1, h2, _, hn⟩ := hv
  obtain ⟨n, h⟩ := run_eval (code23_run hw xs h1 h2 hn) .down 1 0
  exact ⟨n, _, by rw [mem0_conc]; exact h, Or.inl rfl⟩

theorem code23_hangul : hangulCount code23 = 23 := by decide +kernel
theorem code23_newlines : code23.count '\n' = 2 := by decide +kernel
theorem code23_length : code23.length = 25 := rfl
theorem small_id : Small id := fun _ _ _ => rfl

end Aheui


/- ════════ 4-1. 같은 흐름도를 구현하는 코드들 ════════ -/

/-!
  # 같은 흐름도를 구현하는 코드들
  `code23` 의 흐름도(노드 23개, 실제로 쓰이는 갈래 33개)를 구현하는 모든 원시 코드의 모임을 정의한다.
  격자 모양, 글자 배치, 방향, 복제, 길 안내용 ㅇ 은 자유다.
-/
namespace Aheui
open Nd

/-- k 에서 출발해 아무 일도 하지 않는 칸(ㅇ, 한글이 아닌 글자, 빈칸)만 지나 k' 의 명령에 닿는다. -/
inductive Lands (g : List (List Char)) : Ctl → Ctl → Prop
  | here {k} : fetch g k ≠ .nop → Lands g k k
  | pass {k k'} : fetch g k = .nop → Lands g (next g k true) k' → Lands g k k'

/-- `src` 가 흐름도를 구현한다. `R k p` : 제어 상태 k (위치, 방향, 걸음) 가 노드 p 의 역할을 한다. -/
def Implements (src : List Char) (R : Ctl → Nd → Prop) : Prop :=
  (∃ k, Lands (rows src) start k ∧ R k n0) ∧
  ∀ k p, R k p → fetch (rows src) k = ops p ∧
    ∀ f, live p f = true → ∃ k', Lands (rows src) (next (rows src) k f) k' ∧ R k' (nxt p f)

/-- 한 글자가 서로 다른 두 노드의 역할을 겸하지 않는다. -/
def NoShare (R : Ctl → Nd → Prop) : Prop :=
  ∀ k k' p p', R k p → R k' p' → k.r = k'.r → k.c = k'.c → p = p'

theorem lands_eval {g k k'} (h : Lands g k k') : ∃ n, ∀ w j m, eval w g (n + j) k m = eval w g j k' m := by
  induction h with
  | here _ => exact ⟨0, fun w j m => by rw [Nat.zero_add]⟩
  | pass hf _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun w j m => ?_⟩
    rw [show n + 1 + j = (n + j) + 1 from by omega]
    simp only [eval, hf, exec, hn]
    cases eval w g j _ m <;> simp

theorem impl_eval {src R w} (h : Implements src R) {p t out} (hr : Run w p t out) : ∀ k last, R k p →
    ∃ n, eval w (rows src) n k (conc t last) = some out := by
  have key : ∀ {p t f o t' out}, live p f = true → (aop p).run w t = some (f, o, t') →
      (∀ k last, R k (nxt p f) → ∃ n, eval w (rows src) n k (conc t' last) = some out) →
      ∀ k last, R k p → ∃ n, eval w (rows src) n k (conc t last) = some (o ++ out) := by
    intro p t f o t' out hl h1 ih k last hk
    obtain ⟨last', h2⟩ := run_sound h1 last
    obtain ⟨hf, hx⟩ := h.2 k p hk
    obtain ⟨k', hk1, hk2⟩ := hx f hl
    obtain ⟨n, hn⟩ := lands_eval hk1
    obtain ⟨j, hj⟩ := ih k' last' hk2
    refine ⟨n + j + 1, ?_⟩
    rw [aop_op] at h2
    simp only [eval, hf, h2, hn, hj, Option.map]
  induction hr with
  | halt _ =>
    intro k last hk
    refine ⟨1, ?_⟩
    simp only [eval, (h.2 k _ hk).1]; rfl
  | tau hl h1 _ ih => exact key hl h1 ih
  | emit hl h1 _ ih => exact key hl h1 ih

/-- 흐름도를 구현하는 코드는 모두 BOJ 2750 을 푼다. -/
theorem implements_solves {src R w} (hw : Small w) (h : Implements src R) : Solves w src := by
  intro xs hv
  obtain ⟨h1, h2, _, hn⟩ := hv
  obtain ⟨k, hk1, hk2⟩ := h.1
  obtain ⟨n, hn1⟩ := lands_eval hk1
  obtain ⟨j, hj⟩ := impl_eval h (code23_run hw xs h1 h2 hn) k 0 hk2
  exact ⟨n + j, _, by rw [hn1, mem0_conc]; exact hj, Or.inl rfl⟩

/-! ## 실례는 이 모임에 속한다 -/

theorem hop_lands {g d s q'} : ∀ {f q}, hop g d s f q = some q' → fetch g ⟨q'.1, q'.2, d, s⟩ ≠ .nop →
    Lands g ⟨q.1, q.2, d, s⟩ ⟨q'.1, q'.2, d, s⟩ := by
  intro f
  induction f with
  | zero => intro q h; cases h
  | succ f ih =>
    intro q h hq
    unfold hop at h
    split at h
    · injection h with h; subst h; exact .here hq
    · rename_i hc
      have hf : fetch g ⟨q.1, q.2, d, s⟩ = .nop := by simp only [fetch, hc]
      have hx : next g ⟨q.1, q.2, d, s⟩ true
          = ⟨(advance g q.1 q.2 d s).1, (advance g q.1 q.2 d s).2, d, s⟩ := by
        simp only [next, hc]; rfl
      exact .pass hf (by rw [hx]; exact ih h hq)

theorem ops_ne_nop (p : Nd) : ops p ≠ .nop := by cases p <;> decide

theorem grid_lands (p : Nd) (f : Bool) (d : Dir) (s : Nat) : ∃ d' s',
    Lands (rows code23) (next (rows code23) ⟨(pos p).1, (pos p).2, d, s⟩ f)
      ⟨(pos (nxt p f)).1, (pos (nxt p f)).2, d', s'⟩ := by
  have h := node_ok p
  unfold nodeOK at h
  split at h
  · cases h
  · rename_i ch hc
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    split at h2
    · cases h2
    · rename_i d0 s0 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have ne : ∀ q d s, fetch (rows code23) ⟨(pos q).1, (pos q).2, d, s⟩ ≠ .nop := by
        intro q d s; rw [grid_fetch]; exact ops_ne_nop q
      unfold next
      simp only [hc, turn_of_set ht]
      cases f with
      | true => exact ⟨d0, s0, hop_lands h2.1 (ne _ _ _)⟩
      | false => exact ⟨d0.rev, s0, hop_lands h2.2 (ne _ _ _)⟩

def unpos : Nat × Nat → Nd
  | (0, 0) => n0 | (0, 1) => n1 | (0, 2) => n19 | (0, 3) => n17 | (0, 4) => n16 | (0, 5) => n11 | (0, 6) => n14 | (0, 7) => n2
  | (1, 0) => n5 | (1, 1) => n3 | (1, 2) => n6 | (1, 3) => n20 | (1, 4) => n10 | (1, 5) => n12 | (1, 6) => n9
  | (2, 0) => n7 | (2, 1) => n22 | (2, 2) => n21 | (2, 3) => n18 | (2, 4) => n15 | (2, 5) => n8 | (2, 6) => n13 | (2, 7) => n4
  | _ => n0
theorem unpos_pos (p : Nd) : unpos (pos p) = p := by cases p <;> rfl

def role23 (k : Ctl) (p : Nd) : Prop := (k.r, k.c) = pos p

theorem code23_implements : Implements code23 role23 := by
  refine ⟨⟨start, .here ?_, rfl⟩, ?_⟩
  · rw [start_pos, grid_fetch]; exact ops_ne_nop _
  · intro k p hk
    obtain ⟨r, c, d, s⟩ := k
    have hr : r = (pos p).1 := congrArg Prod.fst hk
    have hc : c = (pos p).2 := congrArg Prod.snd hk
    subst hr; subst hc
    refine ⟨grid_fetch p d s, fun f _ => ?_⟩
    obtain ⟨d', s', h⟩ := grid_lands p f d s
    exact ⟨_, h, rfl⟩

theorem code23_noshare : NoShare role23 := by
  intro k k' p p' h h' e1 e2
  unfold role23 at h h'
  rw [e1, e2, h'] at h
  have := congrArg unpos h
  rw [unpos_pos, unpos_pos] at this
  exact this.symm

/-! ## 종료 코드 0
  rpaheui 의 종료 코드는 끝날 때 현재 저장 공간의 맨 위 값(비었으면 0)이다. -/

/-- 끝났을 때의 출력과 메모리 -/
def evalM (w : Int → Int) (g : List (List Char)) : Nat → Ctl → Mem → Option (List Char × Mem)
  | 0, _, _ => none
  | n+1, k, m =>
    match exec w (fetch g k) m with
    | .halt => some ([], m)
    | .stuck => none
    | .ok fwd out m' => (evalM w g n (next g k fwd) m').map (fun x => (out ++ x.1, x.2))

theorem lands_evalM {g k k'} (h : Lands g k k') : ∃ n, ∀ w j m, evalM w g (n + j) k m = evalM w g j k' m := by
  induction h with
  | here _ => exact ⟨0, fun w j m => by rw [Nat.zero_add]⟩
  | pass hf _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun w j m => ?_⟩
    rw [show n + 1 + j = (n + j) + 1 from by omega]
    simp only [evalM, hf, exec, hn]
    cases evalM w g j _ m <;> simp

theorem impl_exit {src R w} (h : Implements src R) {p t out} (hr : Run w p t out) : ∀ k last, R k p →
    ∃ n m', evalM w (rows src) n k (conc t last) = some (out, m') ∧ m'.sto m'.sel = [] := by
  have key : ∀ {p t f o t' out}, live p f = true → (aop p).run w t = some (f, o, t') →
      (∀ k last, R k (nxt p f) → ∃ n m', evalM w (rows src) n k (conc t' last) = some (out, m') ∧ m'.sto m'.sel = []) →
      ∀ k last, R k p → ∃ n m', evalM w (rows src) n k (conc t last) = some (o ++ out, m') ∧ m'.sto m'.sel = [] := by
    intro p t f o t' out hl h1 ih k last hk
    obtain ⟨last', h2⟩ := run_sound h1 last
    obtain ⟨hf, hx⟩ := h.2 k p hk
    obtain ⟨k', hk1, hk2⟩ := hx f hl
    obtain ⟨n, hn⟩ := lands_evalM hk1
    obtain ⟨j, m', hj, he⟩ := ih k' last' hk2
    refine ⟨n + j + 1, m', ?_, he⟩
    rw [aop_op] at h2
    simp only [evalM, hf, h2, hn, hj, Option.map]
  induction hr with
  | @halt t0 he =>
    intro k last hk
    refine ⟨1, conc t0 last, ?_, ?_⟩
    · simp only [evalM, (h.2 k _ hk).1]; rfl
    · rw [conc_sel, conc_sto]; exact he
  | tau hl h1 _ ih => exact key hl h1 ih
  | emit hl h1 _ ih => exact key hl h1 ih

/-- 23자 코드는 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code23_exit {w} (hw : Small w) {xs : List Int} (hv : Valid xs) :
    ∃ n m', evalM w (rows code23) n start (mem0 xs) = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_exit code23_implements (code23_run hw xs h1 h2 hn) start 0 rfl

end Aheui


/- ════════ 4-2. 유한 탐색과 그 완전성 ════════ -/

/-!
  # 같은 흐름도를 구현하는 코드의 길이 하한 (1) — 유한 탐색
  커널이 직접 계산할 수 있도록 상태를 자연수 하나에 담는다.
-/
namespace Aheui

/-- A 를 b 진법으로 쓸 때 p 번째 자리 -/
def dig (b A p : Nat) : Nat := Nat.mod (Nat.div A (Nat.pow b p)) b

theorem dig_eq (b A p : Nat) : dig b A p = A / b ^ p % b := rfl

/-- 비어 있는(0) 자리에 v 를 쓰면 그 자리만 바뀐다. -/
theorem dig_add {b A p v : Nat} (hb : 0 < b) (h0 : dig b A p = 0) (hv : v < b) (q : Nat) :
    dig b (A + v * b ^ p) q = if q = p then v else dig b A q := by
  simp only [dig_eq] at *
  have hp : 0 < b ^ p := Nat.pow_pos hb
  have hq : 0 < b ^ q := Nat.pow_pos hb
  rcases Nat.lt_trichotomy q p with h | h | h
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, p = q + 1 + k := ⟨p - q - 1, by omega⟩
    have e : v * b ^ (q + 1 + k) = b ^ q * (b * (v * b ^ k)) := by
      rw [Nat.pow_add, Nat.pow_succ]
      ac_rfl
    rw [e, Nat.add_mul_div_left _ _ hq, Nat.add_mul_mod_self_left]
  · subst h
    rw [if_pos rfl, Nat.add_mul_div_right _ _ hq, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv]
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, q = p + 1 + k := ⟨q - p - 1, by omega⟩
    have e : b ^ (p + 1 + k) = b ^ p * b * b ^ k := by rw [Nat.pow_add, Nat.pow_succ]
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ hp]
    have hm : A / b ^ p = b * (A / b ^ p / b) := by
      have := Nat.div_add_mod (A / b ^ p) b; omega
    have : (A / b ^ p + v) / b = A / b ^ p / b := by
      rw [hm, Nat.mul_add_div hb, Nat.div_eq_of_lt hv, Nat.add_zero, Nat.mul_div_cancel_left _ hb]
    rw [this]

def anyN : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => match f n with | true => true | false => anyN n f

theorem anyN_true {f : Nat → Bool} : ∀ {n k}, k < n → f k = true → anyN n f = true := by
  intro n
  induction n with
  | zero => intro k h; exact absurd h (by omega)
  | succ n ih =>
    intro k h hk
    unfold anyN
    split
    · rfl
    · rename_i hf
      by_cases e : k = n
      · subst e; rw [hk] at hf; cases hf
      · exact ih (by omega) hk

/-- 노드 p 를 z 번 글자에 놓는다. A 의 p 번째 자리(32진)는 (놓인 자리)+1, U 는 쓰인 자리 표시. -/
def putK (A U p z : Nat) (k : Nat → Nat → Bool) : Bool :=
  match dig 32 A p with
  | 0 => match dig 2 U z with
    | 0 => k (Nat.add A (Nat.mul (Nat.succ z) (Nat.pow 32 p))) (Nat.add U (Nat.mul 1 (Nat.pow 2 z)))
    | _+1 => false
  | v+1 => match Nat.beq v z with
    | true => k A U
    | false => false

/-- z 번 글자에서 방향 k 로 나가면 닿는 글자 (31 = 모름) -/
def look (T z k : Nat) : Nat := dig 32 T (Nat.add (Nat.mul 8 z) k)

/-- s = 0 이면 쓰이지 않는 갈래, 아니면 다음 노드 s - 1. E = 남는 글자(없으면 30). -/
def edgeK (T E A U z k s : Nat) (cont : Nat → Nat → Bool) : Bool :=
  match s with
  | 0 => cont A U
  | s+1 =>
    match Nat.beq (look T z k) E with
    | true => cont A U
    | false => match Nat.beq (look T z k) 31 with
      | true => cont A U
      | false => putK A U s (look T z k) cont

def flip4 (k : Nat) : Nat := Nat.mod (Nat.add k 4) 8

def goN (T E n : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (p, s1, s2) :: o, A, U =>
    match dig 32 A p with
    | 0 => anyN n (fun z => putK A U p z (fun A0 U0 =>
        anyN 8 (fun k => edgeK T E A0 U0 z k s1 (fun A1 U1 =>
          edgeK T E A1 U1 z (flip4 k) s2 (fun A2 U2 => goN T E n o A2 U2)))))
    | z+1 =>
        anyN 8 (fun k => edgeK T E A U z k s1 (fun A1 U1 =>
          edgeK T E A1 U1 z (flip4 k) s2 (fun A2 U2 => goN T E n o A2 U2)))

/-! ## 탐색의 완전성: 배치가 있으면 반드시 찾는다 -/

structure SolN (T E n : Nat) (P D : Nat → Nat) (o : List (Nat × Nat × Nat)) : Prop where
  pos : ∀ p, p < 23 → P p < n
  inj : ∀ p q, p < 23 → q < 23 → P p = P q → p = q
  dir : ∀ p, p < 23 → D p < 8
  rng : ∀ x ∈ o, x.1 < 23 ∧ x.2.1 ≤ 23 ∧ x.2.2 ≤ 23
  fwd : ∀ x ∈ o, ∀ s, x.2.1 = s + 1 → look T (P x.1) (D x.1) = E ∨ look T (P x.1) (D x.1) = 31 ∨ look T (P x.1) (D x.1) = P s
  bwd : ∀ x ∈ o, ∀ s, x.2.2 = s + 1 → look T (P x.1) (flip4 (D x.1)) = E ∨ look T (P x.1) (flip4 (D x.1)) = 31 ∨
    look T (P x.1) (flip4 (D x.1)) = P s

structure AgreeN (P : Nat → Nat) (E A U : Nat) : Prop where
  val : ∀ p, p < 23 → dig 32 A p = 0 ∨ dig 32 A p = P p + 1
  use : ∀ z, dig 2 U z = 0 ∨ z = E ∨ ∃ p, p < 23 ∧ P p = z ∧ dig 32 A p = P p + 1

theorem putK_ok {P : Nat → Nat} {n E} (hn : n ≤ 30) (hpos : ∀ p, p < 23 → P p < n) (hE : ∀ p, p < 23 → P p ≠ E)
    (hinj : ∀ p q, p < 23 → q < 23 → P p = P q → p = q) {A U p : Nat} (hp : p < 23) (h : AgreeN P E A U)
    {k : Nat → Nat → Bool} (hk : ∀ A' U', AgreeN P E A' U' → dig 32 A' p = P p + 1 → k A' U' = true) :
    putK A U p (P p) k = true := by
  have hP := hpos p hp
  unfold putK
  split
  · rename_i h0
    split
    · rename_i hu
      have key : ∀ q, dig 32 (A + (P p + 1) * 32 ^ p) q = if q = p then P p + 1 else dig 32 A q :=
        dig_add (by omega) h0 (by omega)
      have keyU : ∀ z, dig 2 (U + 1 * 2 ^ (P p)) z = if z = P p then 1 else dig 2 U z :=
        dig_add (by omega) hu (by omega)
      refine hk (A + (P p + 1) * 32 ^ p) (U + 1 * 2 ^ (P p)) ⟨?_, ?_⟩ ?_
      · intro q hq
        rw [key]
        by_cases e : q = p
        · subst e; rw [if_pos rfl]; exact .inr rfl
        · rw [if_neg e]; exact h.val q hq
      · intro z
        rw [keyU]
        by_cases e : z = P p
        · right; right; exact ⟨p, hp, e.symm, by rw [key, if_pos rfl]⟩
        · rw [if_neg e]
          rcases h.use z with h1 | h1 | ⟨q, h1, h2, h3⟩
          · exact .inl h1
          · exact .inr (.inl h1)
          · right; right
            refine ⟨q, h1, h2, ?_⟩
            have : q ≠ p := by intro e'; subst e'; exact e h2.symm
            rw [key, if_neg this]; exact h3
      · rw [key, if_pos rfl]
    · rename_i hu
      rcases h.use (P p) with h1 | h1 | ⟨q, h1, h2, h3⟩
      · rw [h1] at hu; cases hu
      · exact absurd h1 (hE p hp)
      · have := hinj q p h1 hp h2; subst this; rw [h0] at h3; cases h3
  · rename_i v hv
    have h1 : v = P p := by rcases h.val p hp with e | e <;> rw [hv] at e <;> omega
    have h2 : Nat.beq v (P p) = true := by rw [h1]; exact Nat.beq_refl _
    rw [h2]
    exact hk A U h (by rw [hv, h1])

theorem edgeK_ok {T E n : Nat} {P : Nat → Nat} (hn : n ≤ 30) (hpos : ∀ p, p < 23 → P p < n) (hE : ∀ p, p < 23 → P p ≠ E)
    (hinj : ∀ p q, p < 23 → q < 23 → P p = P q → p = q) {A U z k s : Nat} (hs : s ≤ 23) (h : AgreeN P E A U)
    (hl : ∀ s', s = s' + 1 → look T z k = E ∨ look T z k = 31 ∨ look T z k = P s')
    {cont : Nat → Nat → Bool} (hk : ∀ A' U', AgreeN P E A' U' → cont A' U' = true) :
    edgeK T E A U z k s cont = true := by
  unfold edgeK
  split
  · exact hk A U h
  · rename_i s'
    split
    · exact hk A U h
    · rename_i h1
      split
      · exact hk A U h
      · rename_i h2
        have e1 := Nat.ne_of_beq_eq_false h1
        have e2 := Nat.ne_of_beq_eq_false h2
        have e3 := ((hl s' rfl).resolve_left e1).resolve_left e2
        rw [e3]
        exact putK_ok hn hpos hE hinj (by omega) h (fun A' U' h' _ => hk A' U' h')

theorem goN_ok {T E n : Nat} {P D : Nat → Nat} (hn : n ≤ 30) (hE : ∀ p, p < 23 → P p ≠ E) :
    ∀ (o : List (Nat × Nat × Nat)), SolN T E n P D o →
    ∀ A U, AgreeN P E A U → goN T E n o A U = true := by
  intro o
  induction o with
  | nil => intro _ A U _; rfl
  | cons x o ih =>
    intro hS A U hA
    obtain ⟨p, s1, s2⟩ := x
    obtain ⟨hp, hs1, hs2⟩ := hS.rng _ List.mem_cons_self
    have hS' : SolN T E n P D o := ⟨hS.pos, hS.inj, hS.dir, fun x hx => hS.rng x (List.mem_cons_of_mem _ hx),
      fun x hx => hS.fwd x (List.mem_cons_of_mem _ hx), fun x hx => hS.bwd x (List.mem_cons_of_mem _ hx)⟩
    have body : ∀ A' U', AgreeN P E A' U' →
        anyN 8 (fun k => edgeK T E A' U' (P p) k s1 (fun A1 U1 =>
          edgeK T E A1 U1 (P p) (flip4 k) s2 (fun A2 U2 => goN T E n o A2 U2))) = true := by
      intro A' U' h'
      refine anyN_true (hS.dir p hp) ?_
      refine edgeK_ok hn hS.pos hE hS.inj hs1 h' (hS.fwd _ List.mem_cons_self) ?_
      intro A1 U1 h1
      refine edgeK_ok hn hS.pos hE hS.inj hs2 h1 (hS.bwd _ List.mem_cons_self) ?_
      intro A2 U2 h2
      exact ih hS' A2 U2 h2
    unfold goN
    split
    · refine anyN_true (hS.pos p hp) ?_
      exact putK_ok hn hS.pos hE hS.inj hp hA (fun A' U' h' _ => body A' U' h')
    · rename_i z hz
      have : z = P p := by rcases hA.val p hp with e | e <;> rw [hz] at e <;> omega
      subst this
      exact body A U hA

/-- 시작: n0 이 v 번 글자, 남는 글자 E 는 이미 쓰인 것으로 표시 -/
theorem agree_start {P : Nat → Nat} {E : Nat} (h31 : P 0 < 31) (hE : P 0 ≠ E) :
    AgreeN P E ((P 0 + 1) * 32 ^ 0) (2 ^ P 0 + 2 ^ E) := by
  have key : ∀ q, dig 32 (0 + (P 0 + 1) * 32 ^ 0) q = if q = 0 then P 0 + 1 else dig 32 0 q :=
    dig_add (by omega) (by simp [dig_eq]) (by omega)
  have k1 : ∀ z, dig 2 (0 + 1 * 2 ^ P 0) z = if z = P 0 then 1 else dig 2 0 z :=
    dig_add (by omega) (by simp [dig_eq]) (by omega)
  have k2 : ∀ z, dig 2 ((0 + 1 * 2 ^ P 0) + 1 * 2 ^ E) z = if z = E then 1 else dig 2 (0 + 1 * 2 ^ P 0) z :=
    dig_add (by omega) (by rw [k1, if_neg (fun e => hE e.symm)]; simp [dig_eq]) (by omega)
  have z0 : ∀ b q, dig b 0 q = 0 := by intro b q; simp [dig_eq]
  simp only [Nat.zero_add, Nat.one_mul] at key k1 k2
  refine ⟨?_, ?_⟩
  · intro p _
    rw [key]
    by_cases e : p = 0
    · subst e; rw [if_pos rfl]; exact .inr rfl
    · rw [if_neg e]; exact .inl (z0 _ _)
  · intro z
    rw [k2]
    by_cases e : z = E
    · exact .inr (.inl e)
    · rw [if_neg e, k1]
      by_cases e' : z = P 0
      · right; right; exact ⟨0, by omega, e'.symm, by rw [key, if_pos rfl]⟩
      · rw [if_neg e']; exact .inl (z0 _ _)

end Aheui


/- ════════ 4-3. 이동표와 커널 계산 ════════ -/

/-!
  # 같은 흐름도를 구현하는 코드의 길이 하한 (2) — 이동표와 커널 계산
-/
namespace Aheui
open Nd


/-- 두 줄 (a, 23-a) 격자의 이동표 (32진) -/
def tab2 : List Nat := [
  0xb5a95b5800ad674ad416a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca41080110883086c008462002d600041,
  0xb5a95b5821ad674ad436a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca410ac110883082d6000620840000400,
  0xb5a95b5842ad674ad456a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c5186c2084a4102d60008318c2008c001082100801,
  0xb5a95b5863ad674ad476a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190728864108e6206c3084c5182d6000a42940111400210400900218c4200c41,
  0xb5a95b5884ad674ad496a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214938ca618d283088510907286c4084e6202d6000c539c2219c00318011180329460094622106301041,
  0xb5a95b58a5ad674ad4b6a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b490e82116a40cc718d49388a610928306c508507282d6000e64a44322400420221a00439c0111c8331880098622948401441,
  0xb5a95b58c6ad674ad4d6a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5952a295ac511092118b48ce818d6a408c710949386c608528302d6001075ac642ac0052843228054a4221a4a4420011208339ca009c62318a501841,
  0xb5a95b58e7ad674ad4f6a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6996c319ee6154b295cd5912a211ac50d0918d8b488e81096a406c708549382d6001286b48533400630642b0065ac4322cc5528221a8a44a40112483420c00a06239cc601c41,
  0xb5a95b5908ad674ad516a5253a52d59ce329ceb494a1194a938c5f08c672841cf8425179dae39e307198d31a0f6956c295ee6114b211cd58d2a18dac509091098b486c80856a402d6001497bca63bc0073885338076b4642b4e663043230c55ac221aca452801128834a4e00a462420e702041,
  0xb5a95b5929ad674ad536a5253a52d59ce329ceb494a1194a938a1f04227281dcf39e51799ae31a307158d2960f6916c211ee60d4b18dcd5892a109ac506c90858b482d60016a8c4c744400840a63c0087bc8533d07738642b8e66b443234c5630221b0a45ac0112c83529000a8624a50802441,
  0xb5a95b594aad674ad556a5253a52d59a6324a6b4922114229389df039e72819cf31a51795ae296307118d2120f68d6c18dee6094b109cd586ca085ac502d60018b9cce84cc00948c7448098c4a63c52884085341077bc642bce673843238c56b4221b4a463001130835ad200ac625292902841,
  0xb5a95b596baaa7452976a26534a6d59a232422b491e1139e93899f031a72815cf29651791ae2123070d8d18e0f6896c109ee606cb085cd582d6001acad50955400a50e84d00a9ccc744d49948a63c9288c48534507840642c0e67bc4323cc5738221b8a46b40113483631400b0625ad4a02c41,
  0xb2a955298caa6744a596a2253422d599e3239eb491a1131a93895f029672811cf2125178dae18e307098d10a0f686cc085ee602d6001cd5ad2a5ac00b59095580bad4e84d56aa50c7451499cca63cd2894885349078c4642c4e684043240c57bc221bca473801138836b5600b4626316b03041,
  0xb26954a5adaa274421b6a1e5339ed599a3231ab49161129693891f02127280dcf18e51789ae10a30706cd0860f682d6001ee6314b630005ad2a5ac0c529095298bb58e84d96aad4c745549a50a63d1289cc8534d07948642c8e68c443244c5840221c0a47bc0113c83739800b8626b58c03441,
  0xb2295421cea9e7439dd6a1a5331ad599632296b4912112129388df018e72809cf10a51786ce08630702d60020f6b56c6b4006314b6300d5ad2a5adac529095298b4a4e84a56ab58c745949ad4a63d528a5085351079cc642cce694843248c58c4221c4a484001140837bda00bc62739ad03841,
  0xb1e9539defa9a74319f6a1653296d599232212b490e1118e93889f010a72806cf08651782d6002307398d738006b56c6b40e6314b631cd5ad2a5adac529095298b4a4e84a56a420c742149b58a63d928ad48535507a50642d0e69cc4324cc5948221c8a48c40114483841c00c0627bdce03c41,
  0xb1a9531a10a967429616a1253212d598e3218eb490a1110a93886d008672802d6002517bdae7bc007398d7380f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28b588535907ad4642d4e6a5043250c59cc221cca494801148838c5e00c462841ef04041,
  0xb169529631a927421236a0e5318ed598a3210ab4906d108693882d600272841cf840007bdae7bc107398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d283188531907b58642d8e6ad443254c5a50221d0a49cc0114c8394a000c8628c61004441,
  0xb129521252a8e7418e56a0a5310ad5986d2086b4902d6002938c5f08c400841cf840117bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e6b5843258c5ad4221d4a4a5001150839ce200cc6294a3104841,
  0xb0e9518e73a8a7410a76a06d3086d5982d6002b494a11948008c5f08c412841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c5b58221d8a4ad40115483a52400d0629ce5204c41,
  0xb0a9510a94a86d408696a02d6002d59ce329cc0094a11948138c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca4b580115883ad6600d462a527305041,
  0xb06d5086b5a82d6002b6a5253a50009ce329cc1494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca41080110883b5a800d862ad69405441,
  0xb02d6002d6ad674ad400a5253a50159ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca41080110883086a008462b5ab505841,
  0xb5a95b5800ad674ad416a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca41080110883086c008462002d600041]

def tab23 : Nat := 0xb5a95b5800ad674ad416a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca41080110883086c008462002d600041
def tab24 : Nat := 0xbdeb6bdc00b5a95b5817ad674ad6f6a5253a52d59ce329ceb494a1194a938c5f08c672841cf842517bdae7be307398d73a0f6b56c6b5ee6314b631cd5ad2a5adac529095298b4a4e84a56a420c74214939ca639d28318853190729464294e621043210c518c2218ca41080110883086e008462002f700041

/-- (노드, 성공 다음 노드 + 1, 실패 다음 노드 + 1), 0 = 쓰이지 않는 갈래 -/
def ordN : List (Nat × Nat × Nat) := [
  (7, 1, 6), (0, 2, 3), (2, 5, 0), (4, 8, 9), (1, 4, 0), (3, 6, 7), (5, 10, 4), (8, 12, 13), (9, 14, 15), (6, 11, 0), (11, 3, 0), (17, 20, 17), (15, 9, 19), (10, 16, 0), (13, 16, 0), (18, 18, 21), (20, 0, 0), (19, 22, 0), (14, 10, 0), (12, 10, 0), (16, 18, 0), (21, 23, 0), (22, 22, 8)]



/-! ## 줄 길이만으로 본 이동 -/

def advL (ls : List Nat) (r c : Nat) (d : Dir) (s : Nat) : Nat × Nat :=
  match d with
  | .right => (r, if ls.foldl max 0 < c + s then 0 else c + s)
  | .left  => (r, if c < s then ls.getD r 0 - 1 else c - s)
  | .down  => (if ls.length ≤ r + s then ls.findIdx (fun l => decide (c < l)) else r + s, c)
  | .up    => (if r < s then ls.length - 1 - ls.reverse.findIdx (fun l => decide (c < l)) else r - s, c)

/-- (r, c) 에서 시작해 빈 자리를 건너뛰어 처음 닿는 글자의 자리 -/
def landL (ls : List Nat) (d : Dir) (s : Nat) : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, _ => none
  | f+1, q => if q.2 < ls.getD q.1 0 then some q else landL ls d s f (advL ls q.1 q.2 d s)

/-- 방향 번호 -/
def dirOf : Nat → Dir × Nat
  | 0 => (.right, 1) | 1 => (.right, 2) | 2 => (.down, 1) | 3 => (.down, 2)
  | 4 => (.left, 1) | 5 => (.left, 2) | 6 => (.up, 1) | _ => (.up, 2)
def codeOf (d : Dir) (s : Nat) : Nat :=
  match d with | .right => s - 1 | .down => 2 + (s - 1) | .left => 4 + (s - 1) | .up => 6 + (s - 1)

/-- 첫 줄이 a 글자인 (한 줄 또는 두 줄) 격자에서 글자의 번호와 자리 -/
def cellOf (a z : Nat) : Nat × Nat := if z < a then (0, z) else (1, z - a)
def ixOf (a : Nat) (q : Nat × Nat) : Nat := if q.1 = 0 then q.2 else a + q.2

def allN : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => match f n with | true => allN n f | false => false

theorem allN_true {f : Nat → Bool} : ∀ {n}, allN n f = true → ∀ k, k < n → f k = true := by
  intro n
  induction n with
  | zero => intro _ k h; exact absurd h (by omega)
  | succ n ih =>
    intro h k hk
    unfold allN at h
    split at h
    · rename_i hf
      by_cases e : k = n
      · subst e; exact hf
      · exact ih h k (by omega)
    · cases h

/-- 이동표 T 가 격자 ls 의 이동과 일치하는지 -/
def specT (ls : List Nat) (a n T : Nat) : Bool :=
  allN n (fun z => allN 8 (fun k =>
    match landL ls (dirOf k).1 (dirOf k).2 40 (advL ls (cellOf a z).1 (cellOf a z).2 (dirOf k).1 (dirOf k).2) with
    | some q => Nat.beq (look T z k) (ixOf a q)
    | none => Nat.beq (look T z k) 31))

/-! ## 커널 계산 -/

theorem spec2 : allN 24 (fun a => specT [a, 23 - a] a 23 (tab2.getD a 0)) = true := by decide +kernel
theorem spec23 : specT [23] 23 23 tab23 = true := by decide +kernel
theorem spec24 : specT [24] 24 24 tab24 = true := by decide +kernel

/-- 두 줄 23글자(첫 줄 a 글자): 배치 없음 -/
theorem none2 : allN 24 (fun a => !(goN (tab2.getD a 0) 30 23 ordN 1 1073741825)) = true := by decide +kernel
/-- 한 줄 23글자: 배치 없음 -/
theorem none23 : goN tab23 30 23 ordN 1 1073741825 = false := by decide +kernel
/-- 한 줄 24글자, 남는 글자가 없다고 해도 배치 없음 -/
theorem none24n : goN tab24 30 24 ordN 1 1073741825 = false := by decide +kernel
/-- 한 줄 24글자, 남는 글자가 e+1 번째: 배치 없음 -/
theorem none24 : allN 23 (fun e => !(goN tab24 (e+1) 24 ordN 1 (Nat.add 1 (Nat.pow 2 (e+1))))) = true := by decide +kernel
/-- 한 줄 24글자, 첫 글자가 길 안내용 ㅇ 일 때 n0 이 1, 2, 23 번째인 경우: 배치 없음 -/
theorem none24s1 : goN tab24 0 24 ordN 2 3 = false := by decide +kernel
theorem none24s2 : goN tab24 0 24 ordN 3 5 = false := by decide +kernel
theorem none24s3 : goN tab24 0 24 ordN 24 8388609 = false := by decide +kernel

/-! ## 노드 번호 -/

def Nd.ix : Nd → Nat
  | n0 => 0 | n1 => 1 | n2 => 2 | n3 => 3 | n4 => 4 | n5 => 5 | n6 => 6 | n7 => 7 | n8 => 8 | n9 => 9 | n10 => 10
  | n11 => 11 | n12 => 12 | n13 => 13 | n14 => 14 | n15 => 15 | n16 => 16 | n17 => 17 | n18 => 18 | n19 => 19
  | n20 => 20 | n21 => 21 | n22 => 22
def Nd.of : Nat → Nd
  | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | 7 => n7 | 8 => n8 | 9 => n9 | 10 => n10
  | 11 => n11 | 12 => n12 | 13 => n13 | 14 => n14 | 15 => n15 | 16 => n16 | 17 => n17 | 18 => n18 | 19 => n19
  | 20 => n20 | 21 => n21 | _ => n22
theorem of_ix (p : Nd) : Nd.of p.ix = p := by cases p <;> rfl
theorem ix_lt (p : Nd) : p.ix < 23 := by cases p <;> decide
theorem ix_of : ∀ i, i < 23 → (Nd.of i).ix = i := by decide

/-- `ordN` 은 흐름도의 갈래를 그대로 적은 것이다. -/
theorem ordN_ok : ∀ x ∈ ordN, (x.1 < 23 ∧ x.2.1 ≤ 23 ∧ x.2.2 ≤ 23) ∧
    (x.2.1 = 0 ∨ (live (Nd.of x.1) true = true ∧ (nxt (Nd.of x.1) true).ix + 1 = x.2.1)) ∧
    (x.2.2 = 0 ∨ (live (Nd.of x.1) false = true ∧ (nxt (Nd.of x.1) false).ix + 1 = x.2.2)) := by decide

end Aheui


/- ════════ 4-4. 원시 코드에서 유한 탐색으로 ════════ -/

/-!
  # 같은 흐름도를 구현하는 코드의 길이 하한 (3) — 원시 코드에서 유한 탐색으로
-/
namespace Aheui
open Nd

/-! ## 걸음은 언제나 1 또는 2 -/

def Ok2 (s : Nat) : Prop := s = 1 ∨ s = 2

theorem turnV_ok2 (v : Nat) (d : Dir) {s : Nat} (h : Ok2 s) : Ok2 (turnV v d s).2 := by
  unfold turnV; split <;> first | exact .inl rfl | exact .inr rfl | exact h

theorem turn_ok2 (ch : Char) (d : Dir) {s : Nat} (h : Ok2 s) : Ok2 (turn ch d s).2 := by
  unfold turn; split
  · exact turnV_ok2 _ d h
  · exact h

/-- 제어 상태 k 에서 성공했을 때의 방향과 걸음 -/
def outDir (g : List (List Char)) (k : Ctl) : Dir × Nat :=
  match cellAt g k.r k.c with
  | none => (k.d, k.s)
  | some ch => turn ch k.d k.s

theorem outDir_ok2 (g k) (h : Ok2 k.s) : Ok2 (outDir g k).2 := by
  unfold outDir; split
  · exact h
  · exact turn_ok2 _ _ h

theorem next_eq (g : List (List Char)) (k : Ctl) (f : Bool) :
    next g k f = ⟨(advance g k.r k.c (if f then (outDir g k).1 else (outDir g k).1.rev) (outDir g k).2).1,
      (advance g k.r k.c (if f then (outDir g k).1 else (outDir g k).1.rev) (outDir g k).2).2,
      if f then (outDir g k).1 else (outDir g k).1.rev, (outDir g k).2⟩ := by
  unfold next outDir
  cases cellAt g k.r k.c <;> rfl

theorem lands_ok2 {g k k'} (h : Lands g k k') : Ok2 k.s → Ok2 k'.s := by
  induction h with
  | here _ => exact id
  | pass _ _ ih => intro h; exact ih (by rw [next_eq]; exact outDir_ok2 _ _ h)

/-! ## 줄 길이로 본 이동과의 일치 -/

theorem findIdx_len (g : List (List Char)) (c : Nat) :
    (g.map List.length).findIdx (fun l => decide (c < l)) = g.findIdx (fun l => decide (c < l.length)) := by
  induction g with
  | nil => rfl
  | cons l g ih => simp only [List.map_cons, List.findIdx_cons, ih]

theorem getD_len (g : List (List Char)) (r : Nat) : (g.map List.length).getD r 0 = (g.getD r []).length := by
  induction g generalizing r with
  | nil => simp
  | cons l g ih => cases r with
    | zero => rfl
    | succ r => simpa using ih r

theorem adv_len (g : List (List Char)) (r c : Nat) (d : Dir) (s : Nat) :
    advance g r c d s = advL (g.map List.length) r c d s := by
  cases d with
  | right => simp only [advance, advL, List.foldl_map]
  | left => simp only [advance, advL, getD_len]
  | down => simp only [advance, advL, List.length_map, findIdx_len]
  | up => simp only [advance, advL, List.length_map, ← List.map_reverse, findIdx_len]

theorem cell_none {g : List (List Char)} {r c : Nat} (h : cellAt g r c = none) : ¬ c < (g.map List.length).getD r 0 := by
  rw [getD_len]
  unfold cellAt at h
  cases hg : g[r]? with
  | none => simp [List.getD, hg]
  | some l => rw [hg] at h; have h' : l[c]? = none := h; simpa [List.getD, hg] using h'

theorem cell_some {g : List (List Char)} {r c : Nat} {ch} (h : cellAt g r c = some ch) : c < (g.map List.length).getD r 0 := by
  rw [getD_len]
  unfold cellAt at h
  cases hg : g[r]? with
  | none => rw [hg] at h; cases h
  | some l =>
    rw [hg] at h
    have h' : l[c]? = some ch := h
    simpa [List.getD, hg] using (List.getElem?_eq_some_iff.1 h').1

/-- 빈 자리만 지나면 이동표대로, ㅇ 을 지나면 그 자리는 `E` 이다. -/
theorem lands_landL {g : List (List Char)} {E : Option (Nat × Nat)}
    (hE : ∀ r c ch, cellAt g r c = some ch → opOf ch = .nop → E = some (r, c)) {k k'} (h : Lands g k k') :
    ∀ F q, landL (g.map List.length) k.d k.s F (k.r, k.c) = some q → E = some q ∨ q = (k'.r, k'.c) := by
  induction h with
  | @here k hf =>
    intro F q hq
    cases F with
    | zero => cases hq
    | succ F =>
      unfold landL at hq
      split at hq
      · injection hq with hq; exact .inr hq.symm
      · rename_i hc
        exfalso; apply hf
        unfold fetch
        cases hx : cellAt g k.r k.c with
        | none => rfl
        | some ch => exact absurd (cell_some hx) hc
  | @pass k k' hf _ ih =>
    intro F q hq
    cases F with
    | zero => cases hq
    | succ F =>
      unfold landL at hq
      split at hq
      · rename_i hc
        injection hq with hq
        cases hx : cellAt g k.r k.c with
        | none => exact absurd hc (cell_none hx)
        | some ch =>
          left; rw [← hq]
          exact hE _ _ ch hx (by simpa only [fetch, hx] using hf)
      · rename_i hc
        have hx : cellAt g k.r k.c = none := by
          cases hx : cellAt g k.r k.c with
          | none => rfl
          | some ch => exact absurd (cell_some hx) hc
        have e : outDir g k = (k.d, k.s) := by simp only [outDir, hx]
        rw [next_eq, e] at ih
        refine ih F q ?_
        simp only [if_true, adv_len]
        exact hq

theorem mem_dirs (d : Dir) {s : Nat} (h : Ok2 s) : codeOf d s < 8 ∧ dirOf (codeOf d s) = (d, s) := by
  rcases h with e | e <;> subst e <;> cases d <;> decide

theorem flip_code (d : Dir) {s : Nat} (h : Ok2 s) : flip4 (codeOf d s) = codeOf d.rev s := by
  rcases h with e | e <;> subst e <;> cases d <;> decide

/-- 첫 글자가 ㅇ 이면, 거기서 어떤 방향으로 나가 첫 명령에 닿는다. -/
theorem start_exit {g : List (List Char)} {e : Nat × Nat}
    (hE : ∀ r c ch, cellAt g r c = some ch → opOf ch = .nop → (r, c) = e) {k k'} (h : Lands g k k') : Ok2 k.s →
    (∀ F q, landL (g.map List.length) k.d k.s F (k.r, k.c) = some q → q = (k'.r, k'.c)) ∨
    ∃ d s, Ok2 s ∧ ∀ F q, landL (g.map List.length) d s F (advL (g.map List.length) e.1 e.2 d s) = some q →
      q = (k'.r, k'.c) := by
  induction h with
  | @here k hf =>
    intro _
    left
    intro F q hq
    cases F with
    | zero => cases hq
    | succ F =>
      unfold landL at hq
      split at hq
      · injection hq with hq; exact hq.symm
      · rename_i hc
        exfalso; apply hf
        unfold fetch
        cases hx : cellAt g k.r k.c with
        | none => rfl
        | some ch => exact absurd (cell_some hx) hc
  | @pass k k' hf _ ih =>
    intro hs
    have hs' := outDir_ok2 g k hs
    rw [next_eq] at ih
    rcases ih hs' with ih | ih
    · simp only [if_true, adv_len] at ih
      cases hx : cellAt g k.r k.c with
      | none =>
        left
        intro F q hq
        cases F with
        | zero => cases hq
        | succ F =>
          unfold landL at hq
          rw [if_neg (cell_none hx)] at hq
          have e : outDir g k = (k.d, k.s) := by simp only [outDir, hx]
          rw [e] at ih
          exact ih F q hq
      | some ch =>
        right
        have he : (k.r, k.c) = e := hE _ _ ch hx (by simpa only [fetch, hx] using hf)
        refine ⟨(outDir g k).1, (outDir g k).2, hs', ?_⟩
        rw [← he]
        exact ih
    · exact .inr ih

/-! ## 모든 노드가 어딘가에 놓인다 -/

theorem hosted {src R} (h : Implements src R) {k0} (h1 : R k0 n0) (h2 : Ok2 k0.s) : ∀ p, ∃ k, R k p ∧ Ok2 k.s := by
  have step : ∀ p f, live p f = true → (∃ k, R k p ∧ Ok2 k.s) → ∃ k, R k (nxt p f) ∧ Ok2 k.s := by
    intro p f hl ⟨k, a, b⟩
    obtain ⟨k', c, d⟩ := (h.2 k p a).2 f hl
    exact ⟨k', d, lands_ok2 c (by rw [next_eq]; exact outDir_ok2 _ _ b)⟩
  have a0 : ∃ k, R k n0 ∧ Ok2 k.s := ⟨k0, h1, h2⟩
  have a1 := step n0 true rfl a0
  have a2 := step n0 false rfl a0
  have a3 := step n1 true rfl a1
  have a5 := step n3 true rfl a3
  have a6 := step n3 false rfl a3
  have a9 := step n5 true rfl a5
  have a10 := step n6 true rfl a6
  have a4 := step n2 true rfl a2
  have a7 := step n4 true rfl a4
  have a8 := step n4 false rfl a4
  have a11 := step n8 true rfl a8
  have a12 := step n8 false rfl a8
  have a13 := step n9 true rfl a9
  have a14 := step n9 false rfl a9
  have a15 := step n13 true rfl a13
  have a18 := step n15 false rfl a15
  have a17 := step n18 true rfl a18
  have a20 := step n18 false rfl a18
  have a19 := step n17 true rfl a17
  have a16 := step n17 false rfl a17
  have a21 := step n19 true rfl a19
  have a22 := step n21 true rfl a21
  intro p
  match p with
  | n0 => exact a0
  | n1 => exact a1
  | n2 => exact a2
  | n3 => exact a3
  | n4 => exact a4
  | n5 => exact a5
  | n6 => exact a6
  | n7 => exact a7
  | n8 => exact a8
  | n9 => exact a9
  | n10 => exact a10
  | n11 => exact a11
  | n12 => exact a12
  | n13 => exact a13
  | n14 => exact a14
  | n15 => exact a15
  | n16 => exact a16
  | n17 => exact a17
  | n18 => exact a18
  | n19 => exact a19
  | n20 => exact a20
  | n21 => exact a21
  | n22 => exact a22

/-! ## 배치 -/

/-- 노드마다 글자 하나를 정한 배치. `E` 는 남는 글자(있다면 하나). -/
structure Layout (g : List (List Char)) (E : Option (Nat × Nat)) (K : Nd → Ctl) : Prop where
  ok : ∀ p, Ok2 (K p).s
  inj : ∀ p q, (K p).r = (K q).r → (K p).c = (K q).c → p = q
  chr : ∀ p, ∃ ch, cellAt g (K p).r (K p).c = some ch
  nopE : ∀ r c ch, cellAt g r c = some ch → opOf ch = .nop → E = some (r, c)
  notE : ∀ p, E ≠ some ((K p).r, (K p).c)
  go : ∀ p f, live p f = true → ∃ k', Lands g (next g (K p) f) k' ∧
    (E = some (k'.r, k'.c) ∨ (k'.r, k'.c) = ((K (nxt p f)).r, (K (nxt p f)).c))
  st : Lands g start (K n0)

def eIx (a : Nat) : Option (Nat × Nat) → Nat
  | some q => ixOf a q
  | none => 30

theorem layout_sol {g E K} (L : Layout g E K) {ls : List Nat} (hls : g.map List.length = ls) {a n T : Nat}
    (hix : ∀ r c, c < ls.getD r 0 → ixOf a (r, c) < n ∧ cellOf a (ixOf a (r, c)) = (r, c))
    (hT : specT ls a n T = true) :
    SolN T (eIx a E) n (fun i => ixOf a ((K (Nd.of i)).r, (K (Nd.of i)).c))
      (fun i => codeOf (outDir g (K (Nd.of i))).1 (outDir g (K (Nd.of i))).2) ordN := by
  have hlt : ∀ p, (K p).c < ls.getD (K p).r 0 := by
    intro p; obtain ⟨ch, h⟩ := L.chr p; rw [← hls]; exact cell_some h
  have hdir : ∀ p, Ok2 (outDir g (K p)).2 := fun p => outDir_ok2 _ _ (L.ok p)
  have spec : ∀ p (d : Dir) (s : Nat), Ok2 s →
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d s) = 31 ∨
      ∃ q, landL ls d s 40 (advL ls (K p).r (K p).c d s) = some q ∧
        look T (ixOf a ((K p).r, (K p).c)) (codeOf d s) = ixOf a q := by
    intro p d s hs
    obtain ⟨h1, h2⟩ := hix _ _ (hlt p)
    obtain ⟨h3, h4⟩ := mem_dirs d hs
    have := allN_true (allN_true hT _ h1) _ h3
    rw [h2, h4] at this
    simp only at this
    split at this
    · rename_i q hq; exact .inr ⟨q, hq, Nat.eq_of_beq_eq_true this⟩
    · exact .inl (Nat.eq_of_beq_eq_true this)
  have main : ∀ p f, live p f = true →
      let d := if f then (outDir g (K p)).1 else (outDir g (K p)).1.rev
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d (outDir g (K p)).2) = eIx a E ∨
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d (outDir g (K p)).2) = 31 ∨
      look T (ixOf a ((K p).r, (K p).c)) (codeOf d (outDir g (K p)).2) = ixOf a ((K (nxt p f)).r, (K (nxt p f)).c) := by
    intro p f hl d
    rcases spec p d _ (hdir p) with h | ⟨q, h1, h2⟩
    · exact .inr (.inl h)
    · obtain ⟨k', h3, h4⟩ := L.go p f hl
      have h5 := lands_landL L.nopE h3 40 q
      rw [next_eq] at h5
      simp only [adv_len, hls] at h5
      have eE : ∀ z, E = some z → eIx a E = ixOf a z := by intro z e; rw [e]; rfl
      rcases h5 h1 with h | h
      · left; rw [h2, eE _ h]
      · rcases h4 with h4 | h4
        · left; rw [h2, eE _ h4, h]
        · right; right; rw [h2, h, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _; exact (hix _ _ (hlt _)).1
  · intro p q hp hq e
    have h1 := (hix _ _ (hlt (Nd.of p))).2
    have h2 := (hix _ _ (hlt (Nd.of q))).2
    simp only at e
    rw [e, h2] at h1
    have h3 := L.inj _ _ (congrArg Prod.fst h1).symm (congrArg Prod.snd h1).symm
    rw [← ix_of p hp, ← ix_of q hq, h3]
  · intro p _; exact (mem_dirs _ (hdir _)).1
  · intro x hx; exact (ordN_ok x hx).1
  · intro x hx s hs
    obtain ⟨_, h, _⟩ := ordN_ok x hx
    rcases h with h | ⟨h1, h2⟩
    · rw [h] at hs; cases hs
    · have h3 : Nd.of s = nxt (Nd.of x.1) true := by
        have : s = (nxt (Nd.of x.1) true).ix := by omega
        rw [this, of_ix]
      have := main (Nd.of x.1) true h1
      simp only [if_true] at this
      rw [h3]; exact this
  · intro x hx s hs
    obtain ⟨_, _, h⟩ := ordN_ok x hx
    rcases h with h | ⟨h1, h2⟩
    · rw [h] at hs; cases hs
    · have h3 : Nd.of s = nxt (Nd.of x.1) false := by
        have : s = (nxt (Nd.of x.1) false).ix := by omega
        rw [this, of_ix]
      have := main (Nd.of x.1) false h1
      simp only [Bool.false_eq_true, if_false] at this
      rw [h3, flip_code _ (hdir _)]; exact this

/-- 배치가 있으면 유한 탐색이 그것을 찾는다. -/
theorem layout_go {g E K} (L : Layout g E K) {ls : List Nat} (hls : g.map List.length = ls) {a n T : Nat} (hn : n ≤ 24)
    (hix : ∀ r c, c < ls.getD r 0 → ixOf a (r, c) < n ∧ cellOf a (ixOf a (r, c)) = (r, c))
    (hEr : ∀ e, E = some e → e.2 < ls.getD e.1 0) (hT : specT ls a n T = true) :
    goN T (eIx a E) n ordN ((ixOf a ((K n0).r, (K n0).c) + 1) * 32 ^ 0)
      (2 ^ ixOf a ((K n0).r, (K n0).c) + 2 ^ eIx a E) = true := by
  have hlt : ∀ p, (K p).c < ls.getD (K p).r 0 := by
    intro p; obtain ⟨ch, h⟩ := L.chr p; rw [← hls]; exact cell_some h
  have hS := layout_sol L hls hix hT
  have hE : ∀ p, p < 23 → (fun i => ixOf a ((K (Nd.of i)).r, (K (Nd.of i)).c)) p ≠ eIx a E := by
    intro p _ e
    have h1 := hix _ _ (hlt (Nd.of p))
    cases hx : E with
    | none => rw [hx] at e; simp only [eIx] at e; omega
    | some z =>
      rw [hx] at e; simp only [eIx] at e
      have h2 := (hix z.1 z.2 (hEr z hx)).2
      have h3 := h1.2
      rw [e] at h3
      have h4 : z = ((K (Nd.of p)).r, (K (Nd.of p)).c) := h2.symm.trans h3
      exact L.notE (Nd.of p) (by rw [hx, h4])
  exact goN_ok (by omega) hE ordN hS _ _ (agree_start (P := fun i => ixOf a ((K (Nd.of i)).r, (K (Nd.of i)).c))
    (by have := (hix _ _ (hlt n0)).1; show ixOf a ((K n0).r, (K n0).c) < 31; omega) (hE 0 (by omega)))

end Aheui


/- ════════ 4-5. 글자 수 세기와 결론 ════════ -/

/-!
  # 같은 흐름도를 구현하는 코드의 길이 하한 (4) — 글자 수 세기와 결론
-/
namespace Aheui
open Nd

/-! ## 글자 수 -/

theorem rows_len : ∀ (src : List Char), ((rows src).map List.length).sum + (rows src).length = src.length + 1 ∧ rows src ≠ [] := by
  intro src
  induction src with
  | nil => exact ⟨rfl, by simp [rows]⟩
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases hc : c = '\n'
    · have e : rows (c :: cs) = [] :: rows cs := by simp only [rows, if_pos hc]
      rw [e]
      refine ⟨?_, by simp⟩
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil]; omega
    · cases hr : rows cs with
      | nil => exact absurd hr h2
      | cons l ls =>
        have e : rows (c :: cs) = (c :: l) :: ls := by simp only [rows, if_neg hc, hr]
        rw [e]
        rw [hr] at h1
        refine ⟨?_, by simp⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢; omega

/-- 글자가 있는 자리의 목록 -/
def cellsF : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | r, l :: ls => (List.range l).map (fun c => (r, c)) ++ cellsF (r+1) ls

theorem cellsF_len : ∀ ls r, (cellsF r ls).length = ls.sum := by
  intro ls
  induction ls with
  | nil => intro r; rfl
  | cons l ls ih => intro r; simp [cellsF, ih]

theorem mem_cellsF : ∀ ls r i c, c < ls.getD i 0 → (r + i, c) ∈ cellsF r ls := by
  intro ls
  induction ls with
  | nil => intro r i c h; simp at h
  | cons l ls ih =>
    intro r i c h
    simp only [cellsF]
    cases i with
    | zero =>
      refine List.mem_append.2 (.inl (List.mem_map.2 ⟨c, List.mem_range.2 (by simpa using h), rfl⟩))
    | succ i =>
      refine List.mem_append.2 (.inr ?_)
      have := ih (r+1) i c (by simpa using h)
      rwa [show r + 1 + i = r + (i+1) from by omega] at this

/-- 서로 다른 P 개를 뺀 나머지는 많아야 |C| - |P| 개다. -/
theorem rest_count : ∀ (P C : List (Nat × Nat)), P.Nodup → (∀ x ∈ P, x ∈ C) →
    C.countP (fun z => decide (z ∉ P)) + P.length ≤ C.length := by
  intro P
  induction P with
  | nil => intro C _ _; simp
  | cons a P ih =>
    intro C hn hs
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have ha : a ∈ C := hs a List.mem_cons_self
    have h3 := ih (C.erase a) h2 (by
      intro x hx
      have : x ≠ a := fun e => h1 (e ▸ hx)
      exact (List.mem_erase_of_ne this).2 (hs x (List.mem_cons_of_mem _ hx)))
    rw [List.length_erase_of_mem ha] at h3
    have hpos : 0 < C.length := List.length_pos_of_mem ha
    have h4 : C.countP (fun z => decide (z ∉ a :: P)) = (C.erase a).countP (fun z => decide (z ∉ a :: P)) := by
      rw [(List.perm_cons_erase ha).countP_eq, List.countP_cons_of_neg (by simp)]
    have h5 : (C.erase a).countP (fun z => decide (z ∉ a :: P)) ≤ (C.erase a).countP (fun z => decide (z ∉ P)) := by
      refine List.countP_mono_left (fun x _ hx => ?_)
      have hx := of_decide_eq_true hx
      exact decide_eq_true (fun h => hx (List.mem_cons_of_mem _ h))
    simp only [List.length_cons]; omega

theorem rest_len (P C : List (Nat × Nat)) (h1 : P.Nodup) (h2 : ∀ x ∈ P, x ∈ C) :
    (C.filter (fun z => decide (z ∉ P))).length + P.length ≤ C.length := by
  rw [← List.countP_eq_length_filter]; exact rest_count P C h1 h2

theorem all_nodup : Nd.all.Nodup := by decide

/-! ## 결론 -/

/-- 흐름도를 구현하고 글자를 겸용하지 않는 코드가 24자 이하라면 배치가 나온다. -/
theorem make_layout {src R} (h : Implements src R) (hs : NoShare R) (hlen : src.length ≤ 24) :
    ∃ E K, Layout (rows src) E K ∧ (∀ e, E = some e → e.2 < ((rows src).map List.length).getD e.1 0) ∧
      23 ≤ ((rows src).map List.length).sum ∧ (((rows src).map List.length).sum = 23 → E = none) := by
  obtain ⟨k0, hk0, hr0⟩ := h.1
  have s0 : Ok2 k0.s := lands_ok2 hk0 (.inl rfl)
  have ex := hosted h hr0 s0
  -- n0 은 실제 출발점이 닿는 자리로 정한다
  have ⟨K, hK0, hK⟩ : ∃ K : Nd → Ctl, K n0 = k0 ∧ ∀ p, R (K p) p ∧ Ok2 (K p).s := by
    refine ⟨fun p => if p = n0 then k0 else Classical.choose (ex p), if_pos rfl, fun p => ?_⟩
    by_cases e : p = n0
    · subst e; simp only [if_true]; exact ⟨hr0, s0⟩
    · simp only [if_neg e]; exact Classical.choose_spec (ex p)
  have char : ∀ k p, R k p → ∃ ch, cellAt (rows src) k.r k.c = some ch ∧ opOf ch ≠ .nop := by
    intro k p hk
    have hf := (h.2 k p hk).1
    unfold fetch at hf
    cases hx : cellAt (rows src) k.r k.c with
    | none => rw [hx] at hf; exact absurd hf.symm (ops_ne_nop p)
    | some ch => rw [hx] at hf; exact ⟨ch, rfl, by rw [show opOf ch = ops p from hf]; exact ops_ne_nop p⟩
  have hinj : ∀ p q, ((K p).r, (K p).c) = ((K q).r, (K q).c) → p = q := by
    intro p q e; exact hs _ _ _ _ (hK p).1 (hK q).1 (congrArg Prod.fst e) (congrArg Prod.snd e)
  let ls := (rows src).map List.length
  let P := Nd.all.map (fun p => ((K p).r, (K p).c))
  let C := cellsF 0 ls
  have inC : ∀ r c, c < ls.getD r 0 → (r, c) ∈ C := by
    intro r c hc; have := mem_cellsF ls 0 r c hc; rwa [Nat.zero_add] at this
  have hPn : P.Nodup := List.pairwise_map.2 (all_nodup.imp (fun hne e => hne (hinj _ _ e)))
  have hPC : ∀ x ∈ P, x ∈ C := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ch, h1, _⟩ := char _ _ (hK p).1
    exact inC _ _ (cell_some h1)
  have hcount := rest_len P C hPn hPC
  have hPl : P.length = 23 := by simp only [P, List.length_map]; rfl
  have hCl : C.length = ls.sum := cellsF_len ls 0
  obtain ⟨hr1, hr2⟩ := rows_len src
  have hpos : 0 < (rows src).length := List.length_pos_iff.2 hr2
  have hsum : ls.sum + (rows src).length = src.length + 1 := hr1
  generalize hRest : C.filter (fun z => decide (z ∉ P)) = Rest at hcount
  have hone : ∀ z ∈ Rest, Rest.head? = some z := by
    intro z hz
    match Rest, hz, hcount with
    | [y], hz, _ => simp only [List.mem_singleton] at hz; subst hz; rfl
    | y :: y' :: t, _, hc => simp only [List.length_cons] at hc; omega
  have inRest : ∀ z, z ∈ C → z ∉ P → Rest.head? = some z := by
    intro z h1 h2; exact hone z (by rw [← hRest]; exact List.mem_filter.2 ⟨h1, by simpa using h2⟩)
  have ofRest : ∀ z, Rest.head? = some z → z ∈ C ∧ z ∉ P := by
    intro z hz
    have : z ∈ Rest := List.mem_of_mem_head? (by simpa using hz)
    rw [← hRest] at this
    have := List.mem_filter.1 this
    exact ⟨this.1, by simpa using this.2⟩
  have memC : ∀ (ls : List Nat) r0 z, z ∈ cellsF r0 ls → r0 ≤ z.1 ∧ z.2 < ls.getD (z.1 - r0) 0 := by
    intro ls
    induction ls with
    | nil => intro r0 z hz; cases hz
    | cons l ls ih =>
      intro r0 z hz
      simp only [cellsF] at hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
        refine ⟨Nat.le_refl _, ?_⟩
        simpa using List.mem_range.1 hc
      · obtain ⟨h1, h2⟩ := ih _ _ hz
        refine ⟨by omega, ?_⟩
        rw [show z.1 - r0 = (z.1 - (r0+1)) + 1 from by omega]
        simpa using h2
  refine ⟨Rest.head?, K, ⟨fun p => (hK p).2, fun p q h1 h2 => hinj p q (by rw [h1, h2]), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p; obtain ⟨ch, h1, _⟩ := char _ _ (hK p).1; exact ⟨ch, h1⟩
  · intro r c ch h1 h2
    refine inRest _ (inC _ _ (cell_some h1)) ?_
    intro hx
    obtain ⟨p, _, e⟩ := List.mem_map.1 hx
    obtain ⟨ch', h3, h4⟩ := char _ _ (hK p).1
    have e1 : (K p).r = r := congrArg Prod.fst e
    have e2 : (K p).c = c := congrArg Prod.snd e
    rw [e1, e2, h1] at h3
    injection h3 with h3
    exact h4 (h3 ▸ h2)
  · intro p e
    exact (ofRest _ e).2 (List.mem_map.2 ⟨p, Nd.mem_all p, rfl⟩)
  · intro p f hl
    obtain ⟨k', h1, h2⟩ := (h.2 _ p (hK p).1).2 f hl
    refine ⟨k', h1, ?_⟩
    obtain ⟨ch, h3, _⟩ := char _ _ h2
    by_cases hx : (k'.r, k'.c) ∈ P
    · right
      obtain ⟨q, _, e⟩ := List.mem_map.1 hx
      have : q = nxt p f := hs _ _ _ _ (hK q).1 h2 (congrArg Prod.fst e) (congrArg Prod.snd e)
      rw [← this]; exact e.symm
    · exact .inl (inRest _ (inC _ _ (cell_some h3)) hx)
  · rw [hK0]; exact hk0
  · intro e he
    have := (memC _ _ _ (ofRest _ he).1).2
    rwa [Nat.sub_zero] at this
  · show 23 ≤ ls.sum; omega
  · intro e
    have : Rest.length = 0 := by have : ls.sum = 23 := e; omega
    rw [List.length_eq_zero_iff.1 this]; rfl

/-! 커널이 큰 수를 하나씩 세지 않도록 인자를 미리 계산해 둔다. -/

theorem pick (T E n : Nat) {E' A A' U U' : Nat} (h1 : E = E') (h2 : A = A') (h3 : U = U') :
    goN T E n ordN A U = goN T E' n ordN A' U' := by rw [h1, h2, h3]

theorem arg23 : goN tab23 (eIx 23 none) 23 ordN ((ixOf 23 (0, 0) + 1) * 32 ^ 0) (2 ^ ixOf 23 (0, 0) + 2 ^ eIx 23 none)
    = goN tab23 30 23 ordN 1 1073741825 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24n : goN tab24 (eIx 24 none) 24 ordN ((ixOf 24 (0, 0) + 1) * 32 ^ 0) (2 ^ ixOf 24 (0, 0) + 2 ^ eIx 24 none)
    = goN tab24 30 24 ordN 1 1073741825 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24a : goN tab24 (eIx 24 (some (0, 0))) 24 ordN ((ixOf 24 (0, 1) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 1) + 2 ^ eIx 24 (some (0, 0))) = goN tab24 0 24 ordN 2 3 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24b : goN tab24 (eIx 24 (some (0, 0))) 24 ordN ((ixOf 24 (0, 2) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 2) + 2 ^ eIx 24 (some (0, 0))) = goN tab24 0 24 ordN 3 5 := pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24c : goN tab24 (eIx 24 (some (0, 0))) 24 ordN ((ixOf 24 (0, 23) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 23) + 2 ^ eIx 24 (some (0, 0))) = goN tab24 0 24 ordN 24 8388609 :=
  pick _ _ _ (by decide) (by decide) (by decide)
theorem arg24 (c : Nat) : goN tab24 (eIx 24 (some (0, c+1))) 24 ordN ((ixOf 24 (0, 0) + 1) * 32 ^ 0)
    (2 ^ ixOf 24 (0, 0) + 2 ^ eIx 24 (some (0, c+1))) = goN tab24 (c+1) 24 ordN 1 (1 + 2 ^ (c+1)) :=
  pick _ _ _ (by simp [eIx, ixOf]) (by decide) (by simp [eIx, ixOf])
theorem hole24 (c : Nat) (h : c < 23) : goN tab24 (c+1) 24 ordN 1 (1 + 2 ^ (c+1)) = false := by
  have := allN_true none24 c h
  have e : Nat.add 1 (Nat.pow 2 (c+1)) = 1 + 2 ^ (c+1) := rfl
  rw [e] at this
  simpa using this
theorem arg2 (a : Nat) : goN (tab2.getD a 0) (eIx a none) 23 ordN ((0 + 1) * 32 ^ 0) (2 ^ 0 + 2 ^ eIx a none)
    = goN (tab2.getD a 0) 30 23 ordN 1 1073741825 := pick _ _ _ rfl (by decide) (by
      have : eIx a none = 30 := rfl
      rw [this])
theorem hole2 (a : Nat) (h : a < 24) : goN (tab2.getD a 0) 30 23 ordN 1 1073741825 = false := by
  have := allN_true none2 a h
  simpa using this

/-- **정리 (길이의 하한).** `code23` 과 같은 흐름도를 구현하고 한 글자가 두 노드를 겸하지 않는 모든 원시 코드는
  줄바꿈까지 세어 25자 이상이다. 격자 모양, 방향, 복제, 길 안내용 글자는 무엇이든 좋다. -/
theorem flow_lower {src R} (h : Implements src R) (hs : NoShare R) : 25 ≤ src.length := by
  by_cases hlen : 25 ≤ src.length
  · exact hlen
  exfalso
  obtain ⟨E, K, L, hE, h23, hE0⟩ := make_layout h hs (by omega)
  obtain ⟨h1, h2⟩ := rows_len src
  generalize hls : (rows src).map List.length = ls at *
  have hll : ls.length = (rows src).length := by rw [← hls, List.length_map]
  -- 출발점이 놓이는 글자
  have hst := lands_landL L.nopE L.st
  rw [hls] at hst
  match ls, hls, hll with
  | [], _, hll => exact h2 (List.length_eq_zero_iff.1 hll.symm)
  | [n], hls, hll =>
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at *
    have hix : ∀ r c, c < [n].getD r 0 → ixOf n (r, c) < n ∧ cellOf n (ixOf n (r, c)) = (r, c) := by
      intro r c hc
      cases r with
      | zero => have : c < n := by simpa using hc
                simp [ixOf, cellOf, this]
      | succ r => simp at hc
    have hn : n = 23 ∨ n = 24 := by omega
    rcases hn with hn | hn
    · subst hn
      have e0 := hE0 (by omega)
      subst e0
      have h0 := (hst 1 (0, 0) rfl).resolve_left (by simp)
      have go := layout_go L hls (n := 23) (by omega) hix hE spec23
      have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
      rw [e1, arg23, none23] at go
      cases go
    · subst hn
      have go := layout_go L hls (n := 24) (by omega) hix hE spec24
      cases hEc : E with
      | none =>
        subst hEc
        have h0 := (hst 1 (0, 0) rfl).resolve_left (by simp)
        have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
        rw [e1, arg24n, none24n] at go
        cases go
      | some e =>
        obtain ⟨r, c⟩ := e
        have hc := hE _ hEc
        have hr : r = 0 := by
          cases r with
          | zero => rfl
          | succ r => simp at hc
        subst hr
        have hc : c < 24 := by simpa using hc
        cases c with
        | succ c =>
          have h0 := (hst 1 (0, 0) rfl).resolve_left (by rw [hEc]; simp)
          have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
          rw [e1, hEc, arg24 c, hole24 c (by omega)] at go
          cases go
        | zero =>
          -- 첫 글자가 남는 글자
          have hx := start_exit (e := (0, 0)) (fun r c ch a b => by
            have := L.nopE r c ch a b; rw [hEc] at this; injection this with this; exact this.symm) L.st (.inl rfl)
          rw [hls] at hx
          have hne : ((K n0).r, (K n0).c) ≠ (0, 0) := fun e => L.notE n0 (by rw [hEc, e])
          rcases hx with hx | ⟨d, s, hs2, hx⟩
          · exact hne (hx 1 (0, 0) rfl).symm
          · rw [hEc] at go
            have cs : (d = .right ∧ s = 1) ∨ (d = .right ∧ s = 2) ∨ d = .left ∨ d = .down ∨ d = .up := by
              rcases hs2 with e | e <;> subst e <;> cases d <;> simp
            rcases cs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl | rfl
            · have e1 : ((K n0).r, (K n0).c) = (0, 1) := (hx 40 (0, 1) (by decide)).symm
              rw [e1, arg24a, none24s1] at go; cases go
            · have e1 : ((K n0).r, (K n0).c) = (0, 2) := (hx 40 (0, 2) (by decide)).symm
              rw [e1, arg24b, none24s2] at go; cases go
            · have e1 : ((K n0).r, (K n0).c) = (0, 23) := by
                rcases hs2 with e | e <;> subst e <;> exact (hx 40 (0, 23) (by decide)).symm
              rw [e1, arg24c, none24s3] at go; cases go
            · rcases hs2 with e | e <;> subst e <;> exact hne (hx 40 (0, 0) (by decide)).symm
            · rcases hs2 with e | e <;> subst e <;> exact hne (hx 40 (0, 0) (by decide)).symm
  | [a, b], hls, hll =>
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at *
    have hb : b = 23 - a := by omega
    subst hb
    have e0 := hE0 (by omega)
    subst e0
    have hix : ∀ r c, c < [a, 23 - a].getD r 0 → ixOf a (r, c) < 23 ∧ cellOf a (ixOf a (r, c)) = (r, c) := by
      intro r c hc
      match r with
      | 0 => have : c < a := by simpa using hc
             simp only [ixOf, cellOf, if_true, if_pos this, and_true]; omega
      | 1 => have : c < 23 - a := by simpa using hc
             simp only [ixOf, cellOf]
             rw [if_neg (by omega), if_neg (by omega)]
             exact ⟨by omega, by rw [show a + c - a = c from by omega]⟩
      | r+2 => simp at hc
    have go := layout_go L hls (n := 23) (by omega) hix hE (allN_true spec2 a (by omega))
    have e1 : ixOf a ((K n0).r, (K n0).c) = 0 := by
      cases a with
      | zero =>
        have h0 := (hst 2 (1, 0) rfl).resolve_left (by simp)
        have e1 : ((K n0).r, (K n0).c) = (1, 0) := h0.symm
        rw [e1]; rfl
      | succ a =>
        have h0 := (hst 1 (0, 0) (by simp [landL, start])).resolve_left (by simp)
        have e1 : ((K n0).r, (K n0).c) = (0, 0) := h0.symm
        rw [e1]; rfl
    rw [e1, arg2 a, hole2 a (by omega)] at go
    cases go
  | a :: b :: c :: t, _, hll =>
    simp only [List.sum_cons, List.length_cons] at *; omega

/-- **정리 (하한과 실례가 만난다).** 이 모임에서 가장 짧은 코드의 길이는 정확히 25자(한글 23자 + 줄바꿈 2개)이고,
  `code23` 이 그 길이를 이룬다. 모임에 속한 코드는 모두 BOJ 2750 을 푼다. -/
theorem flow_exact {w} (hw : Small w) :
    (Solves w code23 ∧ Implements code23 role23 ∧ NoShare role23 ∧ code23.length = 25) ∧
    ∀ src R, Implements src R → NoShare R → Solves w src ∧ 25 ≤ src.length :=
  ⟨⟨code23_solves hw, code23_implements, code23_noshare, rfl⟩,
   fun _ _ h hs => ⟨implements_solves hw h, flow_lower h hs⟩⟩

end Aheui


/- ════════ 5-1. 결정 나무의 격자 배치 ════════ -/

/-!
  # 결정 나무를 아희 코드로 옮기기
  유한한 결정 나무(직선 명령 + ㅊ 분기)는 언제나 아희 격자로 배치할 수 있다.
-/
namespace Aheui

inductive Tree where
  | halt : Tree
  | op (o : Op) (t : Tree) : Tree
  | br (t1 t0 : Tree) : Tree

/-- 나무의 실행. 명령이 실패하면(원소 부족) 다루지 않는다. -/
def Tree.run (w : Int → Int) : Tree → Mem → Option (List Char)
  | .halt, _ => some []
  | .op o t, m =>
    match exec w o m with
    | .ok true out m' => (t.run w m').map (out ++ ·)
    | _ => none
  | .br t1 t0, m =>
    match exec w .br m with
    | .ok true out m' => (t1.run w m').map (out ++ ·)
    | .ok false out m' => (t0.run w m').map (out ++ ·)
    | _ => none

/-- 명령 o 를 하고 아래로 한 칸 가는 글자 -/
def chOf : Op → Char
  | .dup => '뿌' | .sub => '투' | .cmp => '주' | .readNum => '붕' | .readChr => '붛'
  | .printNum => '뭉' | .printChr => '뭏' | _ => '우'

def simpleOps : List Op := [.dup, .sub, .cmp, .readNum, .readChr, .printNum, .printChr]

theorem chOf_ok {o : Op} (h : o ∈ simpleOps) :
    opOf (chOf o) = o ∧ turn (chOf o) .down 1 = (.down, 1) := by
  simp only [simpleOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e | e | e | e | e | e | e <;> subst e <;> decide +kernel

structure Blk where
  h : Nat
  w : Nat
  e : Nat
  f : Nat → Nat → Char

/-- 나무의 배치. 위에서 e 열로 내려와 들어온다. ㅊ 의 오른쪽에 `t1`(≠0), 왼쪽에 `t0`(=0). -/
def lay : Tree → Blk
  | .halt => ⟨1, 1, 0, fun _ _ => '하'⟩
  | .op o t => ⟨(lay t).h + 1, (lay t).w, (lay t).e,
      fun r c => match r with
        | 0 => if c = (lay t).e then chOf o else ' '
        | r+1 => (lay t).f r c⟩
  | .br t1 t0 => ⟨(lay t0).h + (lay t1).h + 1, (lay t0).w + 1 + (lay t1).w, (lay t0).w,
      fun r c => match r with
        | 0 => if c = (lay t0).w then '차'
               else if c = (lay t0).e ∨ c = (lay t0).w + 1 + (lay t1).e then '우' else ' '
        | r+1 => if c < (lay t0).w then (if r < (lay t0).h then (lay t0).f r c else ' ')
                 else if c = (lay t0).w then ' '
                 else (if r < (lay t1).h then (lay t1).f r (c - ((lay t0).w + 1)) else ' ')⟩

theorem lay_e (t : Tree) : (lay t).e < (lay t).w ∧ 0 < (lay t).h := by
  induction t with
  | halt => simp [lay]
  | op o t ih => simp only [lay]; exact ⟨ih.1, by omega⟩
  | br t1 t0 h1 h0 => simp only [lay]; omega

/-- 격자 g 의 (r0, c0) 자리에 블록 b 가 놓여 있다. -/
def Emb (g : List (List Char)) (r0 c0 : Nat) (b : Blk) : Prop :=
  ∀ r c, r < b.h → c < b.w → cellAt g (r0 + r) (c0 + c) = some (b.f r c)

/-! ## 격자 위의 이동 -/

theorem cell_row {g : List (List Char)} {r c ch} (h : cellAt g r c = some ch) :
    r < g.length ∧ ∃ l, l ∈ g ∧ c < l.length := by
  unfold cellAt at h
  cases hg : g[r]? with
  | none => rw [hg] at h; cases h
  | some l =>
    rw [hg] at h
    have h' : l[c]? = some ch := h
    exact ⟨(List.getElem?_eq_some_iff.1 hg).1, l, List.mem_of_getElem? hg, (List.getElem?_eq_some_iff.1 h').1⟩

theorem foldl_max (g : List (List Char)) : ∀ a, a ≤ g.foldl (fun m l => max m l.length) a ∧
    ∀ l ∈ g, l.length ≤ g.foldl (fun m l => max m l.length) a := by
  induction g with
  | nil => intro a; exact ⟨Nat.le_refl _, fun l h => by cases h⟩
  | cons x g ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a x.length)
    simp only [List.foldl_cons]
    refine ⟨by omega, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with e | hl
    · subst e; omega
    · exact h2 l hl

theorem adv_down {g : List (List Char)} {r c ch} (h : cellAt g (r+1) c = some ch) :
    advance g r c .down 1 = (r+1, c) := by
  have := (cell_row h).1
  simp only [advance]
  rw [if_neg (by omega)]

theorem adv_right {g : List (List Char)} {r c ch} (h : cellAt g r (c+1) = some ch) :
    advance g r c .right 1 = (r, c+1) := by
  obtain ⟨_, l, hl, hc⟩ := cell_row h
  have := (foldl_max g 0).2 l hl
  simp only [advance]
  rw [if_neg (by omega)]

theorem adv_left {g : List (List Char)} {r c} : advance g r (c+1) .left 1 = (r, c) := by
  simp only [advance]
  rw [if_neg (by omega)]; rfl

theorem eval_step {w g r c ch d s f out m m' d' s' r' c'} (n : Nat)
    (h : cellAt g r c = some ch) (he : exec w (opOf ch) m = .ok f out m')
    (ht : turn ch d s = (d', s')) (ha : advance g r c (if f then d' else d'.rev) s' = (r', c')) :
    eval w g (n+1) ⟨r, c, d, s⟩ m = (eval w g n ⟨r', c', if f then d' else d'.rev, s'⟩ m').map (out ++ ·) := by
  have hf : fetch g ⟨r, c, d, s⟩ = opOf ch := by simp only [fetch, h]
  have hn : next g ⟨r, c, d, s⟩ f = ⟨r', c', if f then d' else d'.rev, s'⟩ := by
    simp only [next, h, ht, ha]
  simp only [eval, hf, he, hn]

theorem map_nil (x : Option (List Char)) : x.map (([] : List Char) ++ ·) = x := by
  cases x <;> simp

theorem eval_nop {w g r c ch d s d' s' r' c'} (n : Nat) (m : Mem)
    (h : cellAt g r c = some ch) (ho : opOf ch = .nop)
    (ht : turn ch d s = (d', s')) (ha : advance g r c d' s' = (r', c')) :
    eval w g (n+1) ⟨r, c, d, s⟩ m = eval w g n ⟨r', c', d', s'⟩ m := by
  rw [eval_step (f := true) (out := []) (m' := m) n h (by rw [ho]; rfl) ht ha, map_nil]
  rfl

theorem blank_op : opOf ' ' = .nop := by decide +kernel
theorem blank_turn (d s) : turn ' ' d s = (d, s) := by
  unfold turn; rw [if_neg (by decide +kernel)]
theorem u_op : opOf '우' = .nop := by decide +kernel
theorem u_turn (d s) : turn '우' d s = (.down, 1) := by
  unfold turn; rw [if_pos (by decide +kernel), show ('우'.toNat - 0xAC00) / 28 % 21 = 13 from by decide +kernel]; rfl
theorem h_op : opOf '하' = .halt := by decide +kernel

theorem walk_right {w g r m} : ∀ (k c : Nat) (ch : Char),
    (∀ i, i < k → cellAt g r (c + i) = some ' ') → cellAt g r (c + k) = some ch →
    ∃ n, ∀ j, eval w g (n + j) ⟨r, c, .right, 1⟩ m = eval w g j ⟨r, c + k, .right, 1⟩ m := by
  intro k
  induction k with
  | zero => intro c ch _ _; exact ⟨0, fun j => by rw [Nat.zero_add]; rfl⟩
  | succ k ih =>
    intro c ch h1 h2
    obtain ⟨n, hn⟩ := ih (c+1) ch (fun i hi => by
      have := h1 (i+1) (by omega); rwa [show c + (i+1) = c + 1 + i from by omega] at this)
      (by rwa [show c + (k+1) = c + 1 + k from by omega] at h2)
    refine ⟨n+1, fun j => ?_⟩
    have h0 : cellAt g r c = some ' ' := h1 0 (by omega)
    have hx : ∃ ch', cellAt g r (c+1) = some ch' := by
      cases k with
      | zero => exact ⟨ch, h2⟩
      | succ k => exact ⟨' ', h1 1 (by omega)⟩
    obtain ⟨ch', hx⟩ := hx
    rw [show n + 1 + j = (n + j) + 1 from by omega,
        eval_nop (n+j) m h0 blank_op (blank_turn _ _) (adv_right hx), hn j,
        show c + 1 + k = c + (k+1) from by omega]

theorem walk_left {w g r m} : ∀ (k c : Nat),
    (∀ i, i < k → cellAt g r (c + 1 + i) = some ' ') →
    ∃ n, ∀ j, eval w g (n + j) ⟨r, c + k, .left, 1⟩ m = eval w g j ⟨r, c, .left, 1⟩ m := by
  intro k
  induction k with
  | zero => intro c _; exact ⟨0, fun j => by rw [Nat.zero_add]; rfl⟩
  | succ k ih =>
    intro c h1
    obtain ⟨n, hn⟩ := ih c (fun i hi => h1 i (by omega))
    refine ⟨n+1, fun j => ?_⟩
    have h0 := h1 k (by omega)
    rw [show n + 1 + j = (n + j) + 1 from by omega, show c + (k+1) = c + 1 + k from by omega,
        eval_nop (n+j) m h0 blank_op (blank_turn _ _) (r' := r) (c' := c + k)
          (by rw [show c + 1 + k = (c + k) + 1 from by omega]; exact adv_left), hn j]

/-! ## 배치의 정당성 -/

def Tree.Simple : Tree → Prop
  | .halt => True
  | .op o t => o ∈ simpleOps ∧ t.Simple
  | .br t1 t0 => t1.Simple ∧ t0.Simple

theorem lay_run {w} : ∀ (T : Tree), T.Simple → ∀ m out, T.run w m = some out →
    ∀ g r0 c0, Emb g r0 c0 (lay T) → ∃ n, eval w g n ⟨r0, c0 + (lay T).e, .down, 1⟩ m = some out := by
  intro T
  induction T with
  | halt =>
    intro _ m out h g r0 c0 hE
    have h0 := hE 0 0 (by simp [lay]) (by simp [lay])
    simp only [Tree.run, Option.some.injEq] at h
    subst h
    refine ⟨1, ?_⟩
    have hf : fetch g ⟨r0, c0 + (lay .halt).e, .down, 1⟩ = .halt := by
      have h0' : cellAt g r0 (c0 + (lay .halt).e) = some '하' := h0
      simp only [fetch, h0', h_op]
    simp only [eval, hf, exec]
  | op o t ih =>
    intro hS m out h g r0 c0 hE
    obtain ⟨hl, hh⟩ := lay_e t
    have h0 : cellAt g r0 (c0 + (lay t).e) = some (chOf o) := by
      have := hE 0 (lay t).e (by simp only [lay]; omega) (by simp only [lay]; exact hl)
      simpa [lay] using this
    have hE' : Emb g (r0+1) c0 (lay t) := by
      intro r c hr hc
      have := hE (r+1) c (by simp only [lay]; omega) (by simp only [lay]; exact hc)
      rwa [show r0 + (r+1) = r0 + 1 + r from by omega] at this
    have h1 := hE' 0 (lay t).e hh hl
    simp only [Tree.run] at h
    split at h
    · rename_i out1 m1 he
      cases hr : t.run w m1 with
      | none => rw [hr] at h; cases h
      | some out2 =>
        rw [hr] at h
        obtain ⟨n, hn⟩ := ih hS.2 m1 out2 hr g (r0+1) c0 hE'
        refine ⟨n+1, ?_⟩
        have ho := chOf_ok hS.1
        show eval w g (n+1) ⟨r0, c0 + (lay t).e, .down, 1⟩ m = _
        rw [eval_step (f := true) n h0 (by rw [ho.1]; exact he) ho.2 (r' := r0+1) (c' := c0 + (lay t).e) (adv_down h1)]
        show Option.map _ (eval w g n ⟨r0+1, c0 + (lay t).e, .down, 1⟩ m1) = _
        rw [hn]; exact h
    · cases h
  | br t1 t0 ih1 ih0 =>
    intro hS m out h g r0 c0 hE
    obtain ⟨a1, a2⟩ := lay_e t0
    obtain ⟨b1, b2⟩ := lay_e t1
    generalize ha : lay t0 = a at *
    generalize hb : lay t1 = b at *
    have hE : ∀ r c, r < a.h + b.h + 1 → c < a.w + 1 + b.w → cellAt g (r0 + r) (c0 + c)
        = some ((lay (.br t1 t0)).f r c) := by
      intro r c h1 h2; exact hE r c (by simp only [lay, ha, hb]; exact h1) (by simp only [lay, ha, hb]; exact h2)
    have hcha : cellAt g r0 (c0 + a.w) = some '차' := by
      have := hE 0 a.w (by omega) (by omega); simpa [lay, ha] using this
    have hrow : ∀ c, c < a.w + 1 + b.w → c ≠ a.w → cellAt g r0 (c0 + c)
        = some (if c = a.e ∨ c = a.w + 1 + b.e then '우' else ' ') := by
      intro c h1 h2; have := hE 0 c (by omega) h1; simpa [lay, ha, hb, h2] using this
    have hE0 : Emb g (r0+1) c0 a := by
      intro r c h1 h2
      have := hE (r+1) c (by omega) (by omega)
      rw [show r0 + (r+1) = r0 + 1 + r from by omega] at this
      rw [this]; simp only [lay, ha, hb, if_pos h2, if_pos h1]
    have hE1 : Emb g (r0+1) (c0 + (a.w + 1)) b := by
      intro r c h1 h2
      have := hE (r+1) (a.w + 1 + c) (by omega) (by omega)
      rw [show r0 + (r+1) = r0 + 1 + r from by omega, show c0 + (a.w + 1 + c) = c0 + (a.w + 1) + c from by omega] at this
      rw [this]
      simp only [lay, ha, hb]
      rw [if_neg (by omega), if_neg (by omega), if_pos h1, show a.w + 1 + c - (a.w + 1) = c from by omega]
    have tcha : turn '차' .down 1 = (.right, 1) := by decide +kernel
    have ocha : opOf '차' = .br := by decide +kernel
    simp only [Tree.run] at h
    split at h
    · -- 0 이 아니면 오른쪽
      rename_i out1 m1 he
      cases hr : t1.run w m1 with
      | none => rw [hr] at h; cases h
      | some out2 =>
        rw [hr] at h
        obtain ⟨n, hn⟩ := ih1 hS.1 m1 out2 hr g (r0+1) (c0 + (a.w+1)) hE1
        have hU : cellAt g r0 (c0 + (a.w + 1) + b.e) = some '우' := by
          have := hrow (a.w + 1 + b.e) (by omega) (by omega)
          rw [show c0 + (a.w + 1) + b.e = c0 + (a.w + 1 + b.e) from by omega, this]; simp
        have hB : ∀ i, i < b.e → ∃ x, cellAt g r0 (c0 + (a.w + 1) + i) = some x ∧ x = ' ' := by
          intro i hi
          have := hrow (a.w + 1 + i) (by omega) (by omega)
          rw [show c0 + (a.w + 1) + i = c0 + (a.w + 1 + i) from by omega, this]
          exact ⟨_, rfl, by rw [if_neg (by omega)]⟩
        obtain ⟨k, hk⟩ := walk_right (w := w) (m := m1) b.e (c0 + (a.w+1)) '우'
          (fun i hi => by obtain ⟨x, h1, h2⟩ := hB i hi; rw [h1, h2]) hU
        have hfirst : ∃ x, cellAt g r0 (c0 + a.w + 1) = some x := by
          rw [show c0 + a.w + 1 = c0 + (a.w + 1) from by omega]
          exact ⟨_, hrow (a.w + 1) (by omega) (by omega)⟩
        obtain ⟨x, hx⟩ := hfirst
        have hdn := hE1 0 b.e b2 b1
        refine ⟨(k + (n+1)) + 1, ?_⟩
        show eval w g _ ⟨r0, c0 + (lay (.br t1 t0)).e, .down, 1⟩ m = _
        have ee : (lay (.br t1 t0)).e = a.w := by simp only [lay, ha]
        rw [ee, eval_step (f := true) (k + (n+1)) hcha (by rw [ocha]; exact he) tcha (r' := r0) (c' := c0 + a.w + 1) (adv_right hx)]
        show Option.map _ (eval w g (k + (n+1)) ⟨r0, c0 + a.w + 1, .right, 1⟩ m1) = _
        rw [show c0 + a.w + 1 = c0 + (a.w + 1) from by omega, hk (n+1),
            eval_nop n m1 hU u_op (u_turn _ _) (r' := r0+1) (c' := c0 + (a.w+1) + b.e) (adv_down hdn), hn]
        exact h
    · rename_i out1 m1 he
      cases hr : t0.run w m1 with
      | none => rw [hr] at h; cases h
      | some out2 =>
        rw [hr] at h
        obtain ⟨n, hn⟩ := ih0 hS.2 m1 out2 hr g (r0+1) c0 hE0
        have hU : cellAt g r0 (c0 + a.e) = some '우' := by
          have := hrow a.e (by omega) (by omega); rw [this]; simp
        obtain ⟨k, hk⟩ := walk_left (w := w) (g := g) (r := r0) (m := m1) (a.w - 1 - a.e) (c0 + a.e) (by
          intro i hi
          have := hrow (a.e + 1 + i) (by omega) (by omega)
          rw [show c0 + a.e + 1 + i = c0 + (a.e + 1 + i) from by omega, this, if_neg (by omega)])
        have hdn := hE0 0 a.e a2 a1
        refine ⟨(k + (n+1)) + 1, ?_⟩
        show eval w g _ ⟨r0, c0 + (lay (.br t1 t0)).e, .down, 1⟩ m = _
        have ee : (lay (.br t1 t0)).e = a.w := by simp only [lay, ha]
        rw [ee, eval_step (f := false) (k + (n+1)) hcha (by rw [ocha]; exact he) tcha (r' := r0) (c' := c0 + (a.w - 1))
          (by rw [show c0 + a.w = c0 + (a.w - 1) + 1 from by omega]; exact adv_left)]
        show Option.map _ (eval w g (k + (n+1)) ⟨r0, c0 + (a.w - 1), .left, 1⟩ m1) = _
        rw [show c0 + (a.w - 1) = c0 + a.e + (a.w - 1 - a.e) from by omega, hk (n+1),
            eval_nop n m1 hU u_op (u_turn _ _) (r' := r0+1) (c' := c0 + a.e) (adv_down hdn), hn]
        exact h
    · cases h

end Aheui


/- ════════ 5-2. 결정 나무 전체의 코드 ════════ -/

/-!
  # 결정 나무 전체를 원시 코드로
-/
namespace Aheui

/-! ## 줄을 이어 붙인 문자열 -/

def joinRows : List (List Char) → List Char
  | [] => []
  | [l] => l
  | l :: l' :: ls => l ++ '\n' :: joinRows (l' :: ls)

theorem rows_plain : ∀ (l : List Char), '\n' ∉ l → rows l = [l] := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro h
    have h1 : c ≠ '\n' := fun e => h (by simp [e])
    have h2 := ih (fun e => h (List.mem_cons_of_mem _ e))
    simp only [rows, if_neg h1, h2]

theorem rows_app : ∀ (l : List Char) (r : List Char), '\n' ∉ l → rows (l ++ '\n' :: r) = l :: rows r := by
  intro l r
  induction l with
  | nil => intro _; simp [rows]
  | cons c cs ih =>
    intro h
    have h1 : c ≠ '\n' := fun e => h (by simp [e])
    have h2 := ih (fun e => h (List.mem_cons_of_mem _ e))
    simp only [List.cons_append, rows, if_neg h1, h2]

theorem rows_join : ∀ (ls : List (List Char)), ls ≠ [] → (∀ l ∈ ls, '\n' ∉ l) → rows (joinRows ls) = ls := by
  intro ls
  induction ls with
  | nil => intro h; exact absurd rfl h
  | cons l ls ih =>
    intro _ h
    cases ls with
    | nil => exact rows_plain l (h l List.mem_cons_self)
    | cons l' ls =>
      simp only [joinRows]
      rw [rows_app _ _ (h l List.mem_cons_self), ih (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem mem_join {c : Char} : ∀ {ls : List (List Char)}, c ∈ joinRows ls → c = '\n' ∨ ∃ l ∈ ls, c ∈ l := by
  intro ls
  induction ls with
  | nil => intro h; cases h
  | cons l ls ih =>
    cases ls with
    | nil => intro h; exact .inr ⟨l, List.mem_cons_self, h⟩
    | cons l' ls =>
      intro h
      simp only [joinRows] at h
      rcases List.mem_append.1 h with h | h
      · exact .inr ⟨l, List.mem_cons_self, h⟩
      · rcases List.mem_cons.1 h with h | h
        · exact .inl h
        · rcases ih h with h | ⟨x, h1, h2⟩
          · exact .inl h
          · exact .inr ⟨x, List.mem_cons_of_mem _ h1, h2⟩

def gridOf (f : Nat → Nat → Char) (h w : Nat) : List (List Char) :=
  (List.range h).map (fun r => (List.range w).map (f r))

theorem cell_gridOf {f h w r c} (hr : r < h) (hc : c < w) : cellAt (gridOf f h w) r c = some (f r c) := by
  unfold cellAt gridOf
  simp [hr, hc]

theorem mem_gridOf {f : Nat → Nat → Char} {h w l c} (hl : l ∈ gridOf f h w) (hc : c ∈ l) :
    ∃ r k, r < h ∧ k < w ∧ c = f r k := by
  unfold gridOf at hl
  obtain ⟨r, hr, e⟩ := List.mem_map.1 hl
  subst e
  obtain ⟨k, hk, e⟩ := List.mem_map.1 hc
  exact ⟨r, k, List.mem_range.1 hr, List.mem_range.1 hk, e.symm⟩

/-! ## 나무의 코드. 맨 윗줄에서 들어갈 열까지 간다. `x` 는 실행되지 않는 자리의 글자. -/

def progF (T : Tree) (x : Char) (r c : Nat) : Char :=
  match r with
  | 0 => if c = 0 then '아' else if c = (lay T).e + 1 then '우' else if c = (lay T).w + 1 then x else ' '
  | r+1 => if c = 0 then ' ' else if c ≤ (lay T).w then (lay T).f r (c-1) else ' '

def prog (T : Tree) (x : Char) : List Char :=
  joinRows (gridOf (progF T x) ((lay T).h + 1) ((lay T).w + 2))

/-- 나무 T 가 쓰는 명령은 모두 L 에 있다. -/
def Tree.Uses (L : List Op) : Tree → Prop
  | .halt => True
  | .op o t => o ∈ L ∧ t.Uses L
  | .br t1 t0 => t1.Uses L ∧ t0.Uses L

theorem lay_ops {L : List Op} (hb : .br ∈ L) (hh : .halt ∈ L) : ∀ (T : Tree), T.Simple → T.Uses L → ∀ r c,
    opOf ((lay T).f r c) = .nop ∨ opOf ((lay T).f r c) ∈ L := by
  intro T
  have ocha : opOf '차' = .br := by decide +kernel
  induction T with
  | halt => intro _ _ r c; right; simp only [lay, h_op]; exact hh
  | op o t ih =>
    intro hs hu r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · right; rw [(chOf_ok hs.1).1]; exact hu.1
      · left; exact blank_op
    | succ r => exact ih hs.2 hu.2 r c
  | br t1 t0 h1 h0 =>
    intro hs hu r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · right; rw [ocha]; exact hb
      · split
        · left; exact u_op
        · left; exact blank_op
    | succ r =>
      simp only [lay]
      split
      · split
        · exact h0 hs.2 hu.2 r c
        · left; exact blank_op
      · split
        · left; exact blank_op
        · split
          · exact h1 hs.1 hu.1 r _
          · left; exact blank_op

def UsesOnly (src : List Char) (L : List Op) : Prop := ∀ o, Uses src o → o = .nop ∨ o ∈ L

theorem a_op : opOf '아' = .nop := by decide +kernel
theorem nl_op : opOf '\n' = .nop := by decide +kernel

theorem progF_ops {L : List Op} (hb : .br ∈ L) (hh : .halt ∈ L) {T : Tree} (hs : T.Simple) (hu : T.Uses L)
    {x : Char} (hx : opOf x = .nop ∨ opOf x ∈ L) (r c : Nat) :
    opOf (progF T x r c) = .nop ∨ opOf (progF T x r c) ∈ L := by
  cases r with
  | zero =>
    simp only [progF]
    split
    · left; exact a_op
    · split
      · left; exact u_op
      · split
        · exact hx
        · left; exact blank_op
  | succ r =>
    simp only [progF]
    split
    · left; exact blank_op
    · split
      · exact lay_ops hb hh T hs hu r _
      · left; exact blank_op

theorem prog_only {L : List Op} (hb : .br ∈ L) (hh : .halt ∈ L) {T : Tree} (hs : T.Simple) (hu : T.Uses L)
    {x : Char} (hx : opOf x = .nop ∨ opOf x ∈ L) : UsesOnly (prog T x) L := by
  intro o ⟨c, hc, e⟩
  subst e
  rcases mem_join hc with h | ⟨l, h1, h2⟩
  · subst h; exact .inl nl_op
  · obtain ⟨r, k, _, _, e⟩ := mem_gridOf h1 h2
    subst e
    exact progF_ops hb hh hs hu hx r k

/-- 배치에 줄바꿈 문자는 없다. -/
theorem lay_nonl : ∀ (T : Tree) r c, (lay T).f r c ≠ '\n' := by
  intro T
  induction T with
  | halt => intro r c; simp only [lay]; decide
  | op o t ih =>
    intro r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · unfold chOf; split <;> decide
      · decide
    | succ r => exact ih r c
  | br t1 t0 h1 h0 =>
    intro r c
    cases r with
    | zero =>
      simp only [lay]
      split
      · decide
      · split
        · decide
        · decide
    | succ r =>
      simp only [lay]
      split
      · split
        · exact h0 r c
        · decide
      · split
        · decide
        · split
          · exact h1 r _
          · decide

theorem rows_prog (T : Tree) {x : Char} (hx : x ≠ '\n') :
    rows (prog T x) = gridOf (progF T x) ((lay T).h + 1) ((lay T).w + 2) := by
  refine rows_join _ ?_ ?_
  · intro e
    have := congrArg List.length e
    simp [gridOf] at this
  · intro l hl hc
    obtain ⟨r, k, _, _, e⟩ := mem_gridOf hl hc
    cases r with
    | zero =>
      simp only [progF] at e
      split at e
      · exact absurd e (by decide)
      · split at e
        · exact absurd e (by decide)
        · split at e
          · exact hx e.symm
          · exact absurd e (by decide)
    | succ r =>
      simp only [progF] at e
      split at e
      · exact absurd e (by decide)
      · split at e
        · exact lay_nonl T _ _ e.symm
        · exact absurd e (by decide)

/-- 나무가 out 을 출력하고 끝나면, 그 코드도 out 을 출력하고 끝난다. -/
theorem prog_run {w} {T : Tree} (hs : T.Simple) {x : Char} (hx : x ≠ '\n') {m out} (h : T.run w m = some out) :
    ∃ n, eval w (rows (prog T x)) n start m = some out := by
  obtain ⟨he, hh⟩ := lay_e T
  rw [rows_prog T hx]
  generalize hg : gridOf (progF T x) ((lay T).h + 1) ((lay T).w + 2) = g
  have cell : ∀ r c, r < (lay T).h + 1 → c < (lay T).w + 2 → cellAt g r c = some (progF T x r c) := by
    intro r c h1 h2; rw [← hg]; exact cell_gridOf h1 h2
  have hE : Emb g 1 1 (lay T) := by
    intro r c h1 h2
    have := cell (1 + r) (1 + c) (by omega) (by omega)
    rw [this, show 1 + r = r + 1 from by omega]
    simp only [progF]
    rw [if_neg (by omega), if_pos (by omega), show 1 + c - 1 = c from by omega]
  obtain ⟨n, hn⟩ := lay_run T hs m out h g 1 1 hE
  have c0 : cellAt g 0 0 = some '아' := by rw [cell 0 0 (by omega) (by omega)]; rfl
  have cU : cellAt g 0 (1 + (lay T).e) = some '우' := by
    rw [cell 0 _ (by omega) (by omega)]; simp only [progF]
    rw [if_neg (by omega), if_pos (by omega)]
  have cB : ∀ i, i < (lay T).e → cellAt g 0 (1 + i) = some ' ' := by
    intro i hi
    rw [cell 0 _ (by omega) (by omega)]; simp only [progF]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨k, hk⟩ := walk_right (w := w) (m := m) (lay T).e 1 '우' cB cU
  have ta : ∀ d s, turn '아' d s = (.right, 1) := by
    intro d s; unfold turn
    rw [if_pos (by decide +kernel), show ('아'.toNat - 0xAC00) / 28 % 21 = 0 from by decide +kernel]; rfl
  have c1 : ∃ y, cellAt g 0 (0+1) = some y := ⟨_, cell 0 1 (by omega) (by omega)⟩
  obtain ⟨y, c1⟩ := c1
  have hdn := hE 0 (lay T).e hh he
  refine ⟨(k + (n+1)) + 1, ?_⟩
  show eval w g _ ⟨0, 0, .down, 1⟩ m = _
  rw [eval_nop (k + (n+1)) m c0 a_op (ta _ _) (r' := 0) (c' := 1) (adv_right c1), hk (n+1),
      eval_nop n m cU u_op (u_turn _ _) (r' := 1) (c' := 1 + (lay T).e) (adv_down hdn)]
  exact hn

end Aheui


/- ════════ 5-3. 7가지 명령으로 정렬하기 ════════ -/

/-!
  # 명령 종류 수의 최솟값
  * 어떤 풀이든 (ㅇ 을 빼고) 서로 다른 명령이 6가지 이상 필요하고, 6가지만 쓰는 풀이가 있다.
  * `밯` 없이 풀려면 7가지 이상 필요하고, 7가지만 쓰는 풀이가 있다.
-/
namespace Aheui

/-! ## 기본 스택만 쓰는 메모리 -/

def M (l : List Int) (i : List Char) : Mem := ⟨0, fun j => if j = 0 then l else [], 0, i⟩

theorem M_set (l l' i) : (M l i).set 0 l' = M l' i := by
  unfold M Mem.set
  simp only [Mem.mk.injEq, true_and, and_true]
  funext j; split <;> rfl

theorem M_push (l i v) : (M l i).push 0 v = M (v :: l) i := by
  unfold Mem.push
  have : ins 0 v ((M l i).sto 0) = v :: l := rfl
  rw [this, M_set]; rfl

theorem mem0_M (xs : List Int) : mem0 xs = M [] (inputText xs) := by
  unfold mem0 M
  simp only [Mem.mk.injEq, and_true, true_and]
  funext j; split <;> rfl

/-- 산술 정규화가 절댓값 2000 이하의 수를 바꾸지 않는다. -/
def Mid (w : Int → Int) : Prop := ∀ v : Int, -2000 ≤ v → v ≤ 2000 → w v = v
theorem mid_id : Mid id := fun _ _ _ => rfl

variable {w : Int → Int}

theorem run_dup (t : Tree) (a l i) : (Tree.op .dup t).run w (M (a :: l) i) = t.run w (M (a :: a :: l) i) := by
  have : exec w .dup (M (a :: l) i) = .ok true [] (M (a :: a :: l) i) := by
    show Eff.ok true [] ((M (a :: l) i).set 0 (a :: a :: l)) = _
    rw [M_set]
  simp only [Tree.run, this, map_nil]

theorem run_sub (t : Tree) (a b l i) : (Tree.op .sub t).run w (M (a :: b :: l) i) = t.run w (M (w (b - a) :: l) i) := by
  have : exec w .sub (M (a :: b :: l) i) = .ok true [] (M (w (b - a) :: l) i) := by
    show Eff.ok true [] ((M (a :: b :: l) i).set 0 (w (b - a) :: l)) = _
    rw [M_set]
  simp only [Tree.run, this, map_nil]

theorem run_cmp (t : Tree) (a b l i) :
    (Tree.op .cmp t).run w (M (a :: b :: l) i) = t.run w (M ((if a ≤ b then 1 else 0) :: l) i) := by
  have : exec w .cmp (M (a :: b :: l) i) = .ok true [] (M ((if a ≤ b then 1 else 0) :: l) i) := by
    show Eff.ok true [] ((M (a :: b :: l) i).set 0 ((if a ≤ b then 1 else 0) :: l)) = _
    rw [M_set]
  simp only [Tree.run, this, map_nil]

theorem run_br (t1 t0 : Tree) (a l i) :
    (Tree.br t1 t0).run w (M (a :: l) i) = if a = 0 then t0.run w (M l i) else t1.run w (M l i) := by
  have : exec w .br (M (a :: l) i) = .ok (decide (a ≠ 0)) [] (M l i) := by
    show Eff.ok (decide (a ≠ 0)) [] ((M (a :: l) i).set 0 l) = _
    rw [M_set]
  simp only [Tree.run, this]
  by_cases h : a = 0
  · simp only [h, ne_eq, not_true_eq_false, decide_false, map_nil, if_true]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, map_nil, if_false]

theorem run_readNum (t : Tree) (l i v r) (h : parseNum i = some (v, r)) :
    (Tree.op .readNum t).run w (M l i) = t.run w (M (v :: l) r) := by
  have : exec w .readNum (M l i) = .ok true [] (M (v :: l) r) := by
    have h' : parseNum (M l i).inp = some (v, r) := h
    simp only [exec, h']
    show Eff.ok true [] ((M l r).push 0 v) = _
    rw [M_push]
  simp only [Tree.run, this, map_nil]

theorem run_rc_nil (t : Tree) (l) : (Tree.op .readChr t).run w (M l []) = t.run w (M (-1 :: l) []) := by
  have : exec w .readChr (M l []) = .ok true [] (M (-1 :: l) []) := by
    show Eff.ok true [] ((M l []).push 0 (-1)) = _
    rw [M_push]
  simp only [Tree.run, this, map_nil]

theorem run_rc_cons (t : Tree) (l c r) :
    (Tree.op .readChr t).run w (M l (c :: r)) = t.run w (M ((c.toNat : Int) :: l) r) := by
  have : exec w .readChr (M l (c :: r)) = .ok true [] (M ((c.toNat : Int) :: l) r) := by
    show Eff.ok true [] ((M l r).push 0 (c.toNat : Int)) = _
    rw [M_push]
  simp only [Tree.run, this, map_nil]

theorem run_pchr (t : Tree) (a l i) :
    (Tree.op .printChr t).run w (M (a :: l) i) = (t.run w (M l i)).map (chr a :: ·) := by
  have : exec w .printChr (M (a :: l) i) = .ok true [chr a] (M l i) := by
    show Eff.ok true [chr a] ((M (a :: l) i).set 0 l) = _
    rw [M_set]
  simp only [Tree.run, this]; rfl

/-! ## 상수를 만드는 방법을 추상화한 공통 부분 -/

/-- `push v t` 는 맨 위에 v 를 얹고 t 를 계속한다 (상태 조건 P 아래에서). -/
structure ConstMaker (w : Int → Int) (P : List Int → List Char → Prop) where
  put : Int → Tree → Tree
  ok : ∀ v t l i, -1500 ≤ v → v ≤ 1500 → P l i → (put v t).run w (M l i) = t.run w (M (v :: l) i)
  simple : ∀ v t, t.Simple → (put v t).Simple

variable {P : List Int → List Char → Prop}

/-- 맨 위의 수가 v 이면 `kf` (그 수를 남긴 채), 아니면 `kn`. -/
def test (C : ConstMaker w P) (v : Int) (kf kn : Tree) : Tree :=
  .op .dup (C.put v (.op .sub (.br kn kf)))

theorem test_ok (hw : Mid w) (C : ConstMaker w P) (hP : ∀ a l i, P (a :: l) i) {v u : Int} (h1 : -1500 ≤ v) (h2 : v ≤ 1500)
    (kf kn : Tree) (l i) (hr : -2000 ≤ u - v) (hr2 : u - v ≤ 2000) :
    (test C v kf kn).run w (M (u :: l) i) = if u = v then kf.run w (M (u :: l) i) else kn.run w (M (u :: l) i) := by
  unfold test
  rw [run_dup, C.ok _ _ _ _ h1 h2 (hP _ _ _), run_sub, run_br, hw _ hr hr2]
  by_cases h : u = v
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- 후보 목록에서 맨 위의 수를 찾는다. -/
def search (C : ConstMaker w P) : List Int → (Int → Tree) → Tree
  | [], _ => .halt
  | v :: vs, k => test C v (k v) (search C vs k)

theorem search_ok (hw : Mid w) (C : ConstMaker w P) (hP : ∀ a l i, P (a :: l) i) {vs : List Int}
    (hv : ∀ v ∈ vs, -1000 ≤ v ∧ v ≤ 1000) {k : Int → Tree} {u l i} (hu : u ∈ vs) :
    (search C vs k).run w (M (u :: l) i) = (k u).run w (M (u :: l) i) := by
  have hur := hv u hu
  induction vs with
  | nil => cases hu
  | cons v vs ih =>
    have hvr := hv v List.mem_cons_self
    simp only [search]
    rw [test_ok hw C hP (by omega) (by omega) _ _ _ _ (by omega) (by omega)]
    by_cases h : u = v
    · rw [if_pos h, h]
    · rw [if_neg h]
      exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ((List.mem_cons.1 hu).resolve_left h)

/-- 맨 위의 수를 버린다. -/
def drop1 (t : Tree) : Tree := .br t t
theorem drop1_simple {t : Tree} (h : t.Simple) : (drop1 t).Simple := ⟨h, h⟩
theorem drop1_ok (t : Tree) (a l i) : (drop1 t).run w (M (a :: l) i) = t.run w (M l i) := by
  unfold drop1; rw [run_br]; split <;> rfl

/-- 문자열을 출력한다. -/
def printL (C : ConstMaker w P) : List Char → Tree → Tree
  | [], t => t
  | c :: cs, t => C.put (c.toNat : Int) (.op .printChr (printL C cs t))

theorem chr_toNat (c : Char) : chr (c.toNat : Int) = c := by
  unfold chr
  have h : ((c.toNat : Int)).toNat = c.toNat := by omega
  rw [h]
  have hv : c.toNat.isValidChar := c.valid
  rw [if_pos ⟨by omega, hv⟩]
  exact Char.ofNat_toNat c

theorem printL_ok (C : ConstMaker w P) {l i} (hP : P l i) : ∀ (cs : List Char) (t : Tree) out, (∀ c ∈ cs, c.toNat ≤ 1500) →
    t.run w (M l i) = some out → (printL C cs t).run w (M l i) = some (cs ++ out) := by
  intro cs
  induction cs with
  | nil => intro t out _ h; exact h
  | cons c cs ih =>
    intro t out hc h
    have hc0 := hc c List.mem_cons_self
    simp only [printL]
    rw [C.ok _ _ _ _ (by omega) (by omega) hP, run_pchr, ih t out (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h, chr_toNat]
    rfl

theorem search_simple (C : ConstMaker w P) {k : Int → Tree} (hk : ∀ v, (k v).Simple) : ∀ vs, (search C vs k).Simple := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨by decide, C.simple _ _ ⟨by decide, ih, hk v⟩⟩

theorem printL_simple (C : ConstMaker w P) {t : Tree} (ht : t.Simple) : ∀ cs, (printL C cs t).Simple := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact C.simple _ _ ⟨by decide, ih⟩

/-! ## 출력 문자는 모두 작다 -/

theorem digit_small (k : Nat) : (digit k).toNat ≤ 57 := by
  unfold digit; split <;> decide

theorem showNatAux_small : ∀ f n, ∀ c ∈ showNatAux f n, c.toNat ≤ 57 := by
  intro f
  induction f with
  | zero => intro n c hc; simp only [showNatAux, List.mem_singleton] at hc; subst hc; exact digit_small _
  | succ f ih =>
    intro n c hc
    unfold showNatAux at hc
    split at hc
    · simp only [List.mem_singleton] at hc; subst hc; exact digit_small _
    · rcases List.mem_append.1 hc with h | h
      · exact ih _ c h
      · simp only [List.mem_singleton] at h; subst h; exact digit_small _

theorem showInt_small (v : Int) : ∀ c ∈ showInt v, c.toNat ≤ 57 := by
  intro c hc
  cases v with
  | ofNat n => exact showNatAux_small _ _ c hc
  | negSucc n =>
    rcases List.mem_cons.1 hc with h | h
    · subst h; decide
    · exact showNatAux_small _ _ c h

theorem text_small (ys : List Int) : ∀ c ∈ text ys, c.toNat ≤ 57 := by
  intro c hc
  unfold text at hc
  obtain ⟨y, _, h⟩ := List.mem_flatMap.1 hc
  rcases List.mem_append.1 h with h | h
  · exact showInt_small _ c h
  · simp only [List.mem_singleton] at h; subst h; decide

/-- a, a+1, …, a+n-1 -/
def upto (a : Int) : Nat → List Int
  | 0 => []
  | n+1 => a :: upto (a+1) n

theorem mem_upto {x : Int} : ∀ {n a}, x ∈ upto a n ↔ a ≤ x ∧ x < a + n := by
  intro n
  induction n with
  | zero => intro a; simp only [upto, List.not_mem_nil, false_iff]; omega
  | succ n ih => intro a; simp only [upto, List.mem_cons, ih]; omega

/-! ## 7가지: 방 빠 타 자 차 맣 하 -/

def one7 (t : Tree) : Tree := .op .dup (.op .dup (.op .cmp t))
def zero7 (t : Tree) : Tree := one7 (.op .dup (.op .sub t))
def dec7 (t : Tree) : Tree := one7 (.op .sub t)
def inc7 (t : Tree) : Tree := zero7 (dec7 (.op .sub t))

def pos7 : Nat → Tree → Tree | 0, t => zero7 t | n+1, t => pos7 n (inc7 t)
def neg7 : Nat → Tree → Tree | 0, t => zero7 t | n+1, t => neg7 n (dec7 t)

theorem one7_ok (t u l i) : (one7 t).run w (M (u :: l) i) = t.run w (M (1 :: u :: l) i) := by
  unfold one7; rw [run_dup, run_dup, run_cmp, if_pos (Int.le_refl _)]
theorem zero7_ok (hw : Mid w) (t u l i) : (zero7 t).run w (M (u :: l) i) = t.run w (M (0 :: u :: l) i) := by
  unfold zero7; rw [one7_ok, run_dup, run_sub, hw _ (by omega) (by omega), Int.sub_self]
theorem dec7_ok (hw : Mid w) (t u l i) (h1 : -1999 ≤ u) (h2 : u ≤ 2000) :
    (dec7 t).run w (M (u :: l) i) = t.run w (M ((u - 1) :: l) i) := by
  unfold dec7; rw [one7_ok, run_sub, hw _ (by omega) (by omega)]
theorem inc7_ok (hw : Mid w) (t u l i) (h1 : -2000 ≤ u) (h2 : u ≤ 1999) :
    (inc7 t).run w (M (u :: l) i) = t.run w (M ((u + 1) :: l) i) := by
  unfold inc7; rw [zero7_ok hw, dec7_ok hw _ _ _ _ (by omega) (by omega), run_sub, hw _ (by omega) (by omega),
    show u - (0 - 1) = u + 1 from by omega]

theorem pos7_ok (hw : Mid w) : ∀ (n : Nat) (t : Tree) (u l i), n ≤ 1500 →
    (pos7 n t).run w (M (u :: l) i) = t.run w (M ((n : Int) :: u :: l) i) := by
  intro n
  induction n with
  | zero => intro t u l i _; exact zero7_ok hw t u l i
  | succ n ih => intro t u l i h; simp only [pos7]; rw [ih _ _ _ _ (by omega), inc7_ok hw _ _ _ _ (by omega) (by omega)]; rfl

theorem neg7_ok (hw : Mid w) : ∀ (n : Nat) (t : Tree) (u l i), n ≤ 1500 →
    (neg7 n t).run w (M (u :: l) i) = t.run w (M (-(n : Int) :: u :: l) i) := by
  intro n
  induction n with
  | zero => intro t u l i _; exact zero7_ok hw t u l i
  | succ n ih =>
    intro t u l i h; simp only [neg7]; rw [ih _ _ _ _ (by omega), dec7_ok hw _ _ _ _ (by omega) (by omega)]
    have : -(n : Int) - 1 = -((n + 1 : Nat) : Int) := by omega
    rw [this]

def nonempty (l : List Int) (_ : List Char) : Prop := l ≠ []

def C7 (hw : Mid w) : ConstMaker w nonempty where
  put v t := match v with | .ofNat n => pos7 n t | .negSucc n => neg7 (n+1) t
  ok v t l i h1 h2 hP := by
    cases l with
    | nil => exact absurd rfl hP
    | cons u l =>
      cases v with
      | ofNat n => exact pos7_ok hw n t u l i (by have : (Int.ofNat n) = (n : Int) := rfl; omega)
      | negSucc n =>
        have e : (Int.negSucc n) = -((n + 1 : Nat) : Int) := rfl
        show (neg7 (n+1) t).run w _ = _
        rw [neg7_ok hw (n+1) t u l i (by omega), e]
  simple v t ht := by
    have h1 : ∀ s : Tree, s.Simple → (one7 s).Simple := fun s hs => ⟨by decide, by decide, by decide, hs⟩
    have h0 : ∀ s : Tree, s.Simple → (zero7 s).Simple := fun s hs => h1 _ ⟨by decide, by decide, hs⟩
    have hd : ∀ s : Tree, s.Simple → (dec7 s).Simple := fun s hs => h1 _ ⟨by decide, hs⟩
    have hi : ∀ s : Tree, s.Simple → (inc7 s).Simple := fun s hs => h0 _ (hd _ ⟨by decide, hs⟩)
    have hp : ∀ n (s : Tree), s.Simple → (pos7 n s).Simple := by
      intro n; induction n with
      | zero => exact h0
      | succ n ih => intro s hs; exact ih _ (hi _ hs)
    have hn : ∀ n (s : Tree), s.Simple → (neg7 n s).Simple := by
      intro n; induction n with
      | zero => exact h0
      | succ n ih => intro s hs; exact ih _ (hd _ hs)
    cases v with
    | ofNat n => exact hp _ _ ht
    | negSucc n => exact hn _ _ ht

/-- 수 n 개를 `방` 으로 읽으며 하나씩 알아낸다. -/
def readN (C : ConstMaker w P) : Nat → List Int → (List Int → Tree) → Tree
  | 0, acc, k => k acc
  | n+1, acc, k => .op .readNum (search C (upto (-1000) 2001) (fun v => drop1 (readN C n (acc ++ [v]) k)))

theorem readN_ok (hw : Mid w) (C : ConstMaker w nonempty) (k : List Int → Tree) (u : Int) (l : List Int) :
    ∀ (ys acc : List Int), (∀ y ∈ ys, -1000 ≤ y ∧ y ≤ 1000) →
    (readN C ys.length acc k).run w (M (u :: l) (text ys)) = (k (acc ++ ys)).run w (M (u :: l) []) := by
  intro ys
  induction ys with
  | nil => intro acc _; simp only [List.length_nil, readN, List.append_nil]; rfl
  | cons y ys ih =>
    intro acc h
    have hy := h y List.mem_cons_self
    simp only [List.length_cons, readN]
    rw [run_readNum _ _ _ y (text ys) (by rw [text_cons]; exact parseNum_show y _),
      search_ok hw C (fun _ _ _ => by simp [nonempty]) (fun v hv => by have := mem_upto.1 hv; omega)
        (mem_upto.2 (by omega)), drop1_ok, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem readN_simple (C : ConstMaker w P) {k : List Int → Tree} (hk : ∀ l, (k l).Simple) :
    ∀ n acc, (readN C n acc k).Simple := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih =>
    intro acc
    exact ⟨by decide, search_simple C (fun v => drop1_simple (ih _)) _⟩

def tree7 (hw : Mid w) : Tree :=
  .op .readNum (search (C7 hw) (upto 1 1000) (fun N =>
    readN (C7 hw) N.toNat [] (fun xs => printL (C7 hw) (text (sort xs)) ((C7 hw).put 0 .halt))))

theorem tree7_run (hw : Mid w) {xs : List Int} (hv : Valid xs) :
    (tree7 hw).run w (mem0 xs) = some (text (sort xs)) := by
  obtain ⟨h1, h2, h3, _⟩ := hv
  rw [mem0_M]
  unfold tree7
  have hne : ∀ (a : Int) (l : List Int) (i : List Char), nonempty (a :: l) i := fun _ _ _ => by simp [nonempty]
  have hp : parseNum (inputText xs) = some ((xs.length : Int), text xs) := parseNum_show (xs.length : Int) (text xs)
  rw [run_readNum _ _ _ _ _ hp,
    search_ok hw _ hne (fun v hv => by have := mem_upto.1 hv; omega) (mem_upto.2 (by omega))]
  rw [show ((xs.length : Int)).toNat = xs.length from rfl, readN_ok hw _ _ _ _ xs [] h3]
  have h0 : ((C7 hw).put 0 .halt).run w (M ((xs.length : Int) :: []) []) = some [] := by
    rw [(C7 hw).ok _ _ _ _ (by omega) (by omega) (hne _ _ _)]; rfl
  have := printL_ok (C7 hw) (hne _ _ _) (text (sort ([] ++ xs))) _ [] (fun c hc => by have := text_small _ c hc; omega) h0
  rw [this]; simp

theorem tree7_simple (hw : Mid w) : (tree7 hw).Simple :=
  ⟨by decide, search_simple _ (fun _ => readN_simple _ (fun _ => printL_simple _ ((C7 hw).simple 0 .halt trivial) _) _ _) _⟩

end Aheui


/- ════════ 5-4. 6가지 명령으로 정렬하기, 최솟값 ════════ -/

namespace Aheui
variable {w : Int → Int}

/-! ## 6가지: 밯 빠 타 차 맣 하
  입력을 끝까지(6100번) 읽어 쌓은 뒤, 끝에서 나오는 -1 로 상수를 만들며 하나씩 알아낸다. -/

def atEof (_ : List Int) (i : List Char) : Prop := i = []

def zero6 (t : Tree) : Tree := .op .readChr (.op .readChr (.op .sub t))
def inc6 (t : Tree) : Tree := .op .readChr (.op .sub t)
def pos6 : Nat → Tree → Tree | 0, t => zero6 t | n+1, t => pos6 n (inc6 t)

theorem zero6_ok (hw : Mid w) (t l) : (zero6 t).run w (M l []) = t.run w (M (0 :: l) []) := by
  unfold zero6; rw [run_rc_nil, run_rc_nil, run_sub, hw _ (by omega) (by omega), Int.sub_self]
theorem inc6_ok (hw : Mid w) (t u l) (h1 : -2000 ≤ u) (h2 : u ≤ 1999) :
    (inc6 t).run w (M (u :: l) []) = t.run w (M ((u + 1) :: l) []) := by
  unfold inc6; rw [run_rc_nil, run_sub, hw _ (by omega) (by omega)]
  rw [show u - -1 = u + 1 from by omega]

theorem pos6_ok (hw : Mid w) : ∀ (n : Nat) (t : Tree) (l), n ≤ 1500 →
    (pos6 n t).run w (M l []) = t.run w (M ((n : Int) :: l) []) := by
  intro n
  induction n with
  | zero => intro t l _; exact zero6_ok hw t l
  | succ n ih => intro t l h; simp only [pos6]; rw [ih _ _ (by omega), inc6_ok hw _ _ _ (by omega) (by omega)]; rfl

/-- 음수는 -1 만 필요하다. -/
def put6 (v : Int) (t : Tree) : Tree :=
  match v with | .ofNat n => pos6 n t | .negSucc _ => .op .readChr t

theorem put6_ok (hw : Mid w) {v : Int} (h1 : -1 ≤ v) (h2 : v ≤ 1500) (t : Tree) (l) :
    (put6 v t).run w (M l []) = t.run w (M (v :: l) []) := by
  cases v with
  | ofNat n => exact pos6_ok hw n t l (by have : (Int.ofNat n) = (n : Int) := rfl; omega)
  | negSucc n =>
    have : n = 0 := by have : (Int.negSucc n) = -((n + 1 : Nat) : Int) := rfl; omega
    subst this; exact run_rc_nil t l

theorem put6_simple (v : Int) {t : Tree} (ht : t.Simple) : (put6 v t).Simple := by
  have hz : ∀ s : Tree, s.Simple → (zero6 s).Simple := fun s hs => ⟨by decide, by decide, by decide, hs⟩
  have hi : ∀ s : Tree, s.Simple → (inc6 s).Simple := fun s hs => ⟨by decide, by decide, hs⟩
  cases v with
  | ofNat n =>
    show (pos6 n t).Simple
    revert t
    induction n with
    | zero => intro t ht; exact hz _ ht
    | succ n ih => intro t ht; exact ih (hi _ ht)
  | negSucc n => exact ⟨by decide, ht⟩

def test6 (v : Int) (kf kn : Tree) : Tree := .op .dup (put6 v (.op .sub (.br kn kf)))
def search6 : List Int → (Int → Tree) → Tree
  | [], _ => .halt
  | v :: vs, k => test6 v (k v) (search6 vs k)

/-- 스택에 들어올 수 있는 값: 입력 문자의 번호와 -1 -/
def InC (v : Int) : Prop := -1 ≤ v ∧ v ≤ 57

theorem test6_ok (hw : Mid w) {v u : Int} (hv : InC v) (hu : InC u) (kf kn : Tree) (l) :
    (test6 v kf kn).run w (M (u :: l) []) = if u = v then kf.run w (M (u :: l) []) else kn.run w (M (u :: l) []) := by
  unfold InC at hv hu
  unfold test6
  rw [run_dup, put6_ok hw hv.1 (by omega), run_sub, run_br, hw _ (by omega) (by omega)]
  by_cases h : u = v
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem search6_ok (hw : Mid w) {vs : List Int} (hv : ∀ v ∈ vs, InC v) {k : Int → Tree} {u l} (hu : u ∈ vs) :
    (search6 vs k).run w (M (u :: l) []) = (k u).run w (M (u :: l) []) := by
  have hur := hv u hu
  induction vs with
  | nil => cases hu
  | cons v vs ih =>
    simp only [search6]
    rw [test6_ok hw (hv v List.mem_cons_self) hur]
    by_cases h : u = v
    · rw [if_pos h, h]
    · rw [if_neg h]
      exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ((List.mem_cons.1 hu).resolve_left h)

theorem search6_simple {k : Int → Tree} (hk : ∀ v, (k v).Simple) : ∀ vs, (search6 vs k).Simple := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨by decide, put6_simple _ ⟨by decide, ih, hk v⟩⟩

def print6 : List Char → Tree → Tree
  | [], t => t
  | c :: cs, t => put6 (c.toNat : Int) (.op .printChr (print6 cs t))

theorem print6_ok (hw : Mid w) {l} : ∀ (cs : List Char) (t : Tree) out, (∀ c ∈ cs, c.toNat ≤ 57) →
    t.run w (M l []) = some out → (print6 cs t).run w (M l []) = some (cs ++ out) := by
  intro cs
  induction cs with
  | nil => intro t out _ h; exact h
  | cons c cs ih =>
    intro t out hc h
    have hc0 := hc c List.mem_cons_self
    simp only [print6]
    rw [put6_ok hw (by omega) (by omega), run_pchr, ih t out (fun x hx => hc x (List.mem_cons_of_mem _ hx)) h, chr_toNat]
    rfl

theorem print6_simple {t : Tree} (ht : t.Simple) : ∀ cs, (print6 cs t).Simple := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact put6_simple _ ⟨by decide, ih⟩

/-! ### 입력을 통째로 읽기 -/

def readK : Nat → Tree → Tree | 0, t => t | n+1, t => .op .readChr (readK n t)

/-- n 번 읽었을 때 읽힌 값들 (먼저 읽은 것이 앞) -/
def codes : Nat → List Char → List Int
  | 0, _ => []
  | n+1, [] => -1 :: codes n []
  | n+1, c :: r => (c.toNat : Int) :: codes n r

theorem codes_length : ∀ n i, (codes n i).length = n := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih => intro i; cases i <;> simp [codes, ih]

theorem readK_ok (t : Tree) : ∀ n l i, i.length ≤ n →
    (readK n t).run w (M l i) = t.run w (M ((codes n i).reverse ++ l) []) := by
  intro n
  induction n with
  | zero => intro l i h; cases i with
    | nil => rfl
    | cons c r => exact absurd h (by simp)
  | succ n ih =>
    intro l i h
    cases i with
    | nil => simp only [readK]; rw [run_rc_nil, ih _ _ (by simp)]; simp [codes]
    | cons c r => simp only [readK]; rw [run_rc_cons, ih _ _ (by simpa using h)]; simp [codes]

theorem codes_in : ∀ n i, (∀ c ∈ i, c.toNat ≤ 57) → ∀ v ∈ codes n i, InC v := by
  intro n
  induction n with
  | zero => intro i _ v hv; cases hv
  | succ n ih =>
    intro i h v hv
    cases i with
    | nil =>
      rcases List.mem_cons.1 hv with e | e
      · subst e; exact ⟨by omega, by omega⟩
      · exact ih [] (fun c hc => by cases hc) v e
    | cons c r =>
      rcases List.mem_cons.1 hv with e | e
      · subst e; have := h c List.mem_cons_self; exact ⟨by omega, by omega⟩
      · exact ih r (fun x hx => h x (List.mem_cons_of_mem _ hx)) v e

/-- 읽힌 값들에서 입력을 되살린다. -/
def uncode : List Int → List Char
  | [] => []
  | v :: vs => if v = -1 then [] else Char.ofNat v.toNat :: uncode vs

theorem uncode_codes : ∀ n i, i.length < n → uncode (codes n i) = i := by
  intro n
  induction n with
  | zero => intro i h; exact absurd h (by omega)
  | succ n ih =>
    intro i h
    cases i with
    | nil => simp [codes, uncode]
    | cons c r =>
      simp only [codes, uncode]
      rw [if_neg (by omega), ih r (by simpa using h)]
      congr 1
      rw [show ((c.toNat : Int)).toNat = c.toNat from by omega]
      exact Char.ofNat_toNat c

/-- 스택에서 n 개를 하나씩 알아내어 (먼저 읽은 것이 앞이 되도록) 모은다. -/
def popN : Nat → List Int → (List Int → Tree) → Tree
  | 0, acc, k => k acc
  | n+1, acc, k => search6 (upto (-1) 59) (fun v => drop1 (popN n (v :: acc) k))

theorem popN_ok (hw : Mid w) (k : List Int → Tree) : ∀ (L acc : List Int), (∀ v ∈ L, InC v) →
    (popN L.length acc k).run w (M L []) = (k (L.reverse ++ acc)).run w (M [] []) := by
  intro L
  induction L with
  | nil => intro acc _; rfl
  | cons v L ih =>
    intro acc h
    simp only [List.length_cons, popN]
    rw [search6_ok hw (fun x hx => by have := mem_upto.1 hx; unfold InC; omega)
      (mem_upto.2 (by have := h v List.mem_cons_self; unfold InC at this; omega)), drop1_ok,
      ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem popN_simple {k : List Int → Tree} (hk : ∀ l, (k l).Simple) : ∀ n acc, (popN n acc k).Simple := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih => intro acc; exact search6_simple (fun v => drop1_simple (ih _)) _

/-! ### 입력 문자열을 해석해 답을 정한다 -/

def nums : Nat → List Char → List Int
  | 0, _ => []
  | n+1, i => match parseNum i with | some (v, r) => v :: nums n r | none => []

theorem nums_text : ∀ (ys : List Int), nums ys.length (text ys) = ys := by
  intro ys
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.length_cons, nums, text_cons, parseNum_show, ih]

def answer (i : List Char) : List Char :=
  match parseNum i with
  | some (N, r) => text (sort (nums N.toNat r))
  | none => []

theorem answer_ok (xs : List Int) : answer (inputText xs) = text (sort xs) := by
  have hp : parseNum (inputText xs) = some ((xs.length : Int), text xs) := parseNum_show (xs.length : Int) (text xs)
  unfold answer; rw [hp]
  show text (sort (nums ((xs.length : Int)).toNat (text xs))) = _
  rw [show ((xs.length : Int)).toNat = xs.length from rfl, nums_text]

/-! ### 입력의 길이 -/

theorem showNatAux_len : ∀ f n k, n ≤ f → n < 10 ^ (k+1) → (showNatAux f n).length ≤ k + 1 := by
  intro f
  induction f with
  | zero => intro n k _ _; simp [showNatAux]
  | succ f ih =>
    intro n k h1 h2
    unfold showNatAux
    split
    · simp
    · cases k with
      | zero => exact absurd h2 (by omega)
      | succ k =>
        have hp : 10 ^ (k + 1 + 1) = 10 * 10 ^ (k+1) := by rw [Nat.pow_succ]; omega
        have := ih (n / 10) k (by omega) (by rw [hp] at h2; omega)
        simp only [List.length_append, List.length_singleton]; omega

theorem showInt_len {v : Int} (h1 : -1000 ≤ v) (h2 : v ≤ 1000) : (showInt v).length ≤ 5 := by
  cases v with
  | ofNat n =>
    have := showNatAux_len n n 3 (Nat.le_refl _) (by have : (Int.ofNat n) = (n : Int) := rfl; omega)
    exact Nat.le_trans this (by omega)
  | negSucc n =>
    have e : (Int.negSucc n) = -((n + 1 : Nat) : Int) := rfl
    have := showNatAux_len (n+1) (n+1) 3 (Nat.le_refl _) (by omega)
    simp only [showInt, List.length_cons, showNat]; omega

theorem text_len : ∀ (ys : List Int), (∀ y ∈ ys, -1000 ≤ y ∧ y ≤ 1000) → (text ys).length ≤ 6 * ys.length := by
  intro ys
  induction ys with
  | nil => intro _; exact Nat.le_refl _
  | cons y ys ih =>
    intro h
    have h1 := h y List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := showInt_len h1.1 h1.2
    rw [text_cons]; simp only [List.length_append, List.length_cons]; omega

theorem input_len {xs : List Int} (hv : Valid xs) : (inputText xs).length < 6100 := by
  obtain ⟨h1, h2, h3, _⟩ := hv
  have a := text_len xs h3
  have b := showInt_len (v := (xs.length : Int)) (by omega) (by omega)
  have : (inputText xs).length = (showInt (xs.length : Int)).length + ((text xs).length + 1) := by
    show (showNat xs.length ++ '\n' :: text xs).length = _
    simp only [List.length_append, List.length_cons]; rfl
  omega

theorem input_small (xs : List Int) : ∀ c ∈ inputText xs, c.toNat ≤ 57 := by
  intro c hc
  unfold inputText at hc
  rcases List.mem_append.1 hc with h | h
  · exact showInt_small (xs.length : Int) c h
  · rcases List.mem_cons.1 h with h | h
    · subst h; decide
    · exact text_small xs c h

def tree6 : Tree :=
  readK 6100 (popN 6100 [] (fun acc => print6 ((answer (uncode acc)).filter (fun c => decide (c.toNat ≤ 57))) (put6 0 .halt)))

theorem filter_small {cs : List Char} (h : ∀ c ∈ cs, c.toNat ≤ 57) : cs.filter (fun c => decide (c.toNat ≤ 57)) = cs :=
  List.filter_eq_self.2 (fun c hc => by simpa using h c hc)

theorem tree6_run (hw : Mid w) {xs : List Int} (hv : Valid xs) : tree6.run w (mem0 xs) = some (text (sort xs)) := by
  rw [mem0_M]
  unfold tree6
  have hl := input_len hv
  rw [readK_ok _ 6100 _ _ (by omega), List.append_nil]
  have h := popN_ok hw (fun acc => print6 ((answer (uncode acc)).filter (fun c => decide (c.toNat ≤ 57))) (put6 0 .halt))
    (codes 6100 (inputText xs)).reverse []
    (fun v hv => codes_in _ _ (input_small xs) v (List.mem_reverse.1 hv))
  rw [List.length_reverse, codes_length] at h
  rw [h, List.reverse_reverse, List.append_nil]
  show (print6 ((answer (uncode (codes 6100 (inputText xs)))).filter (fun c => decide (c.toNat ≤ 57))) (put6 0 .halt)).run w _ = _
  rw [uncode_codes _ _ hl, answer_ok, filter_small (text_small _)]
  have h0 : (put6 0 .halt).run w (M [] []) = some [] := by rw [put6_ok hw (by omega) (by omega)]; rfl
  rw [print6_ok hw _ _ [] (text_small _) h0, List.append_nil]

theorem tree6_simple : tree6.Simple := by
  have : ∀ n (t : Tree), t.Simple → (readK n t).Simple := by
    intro n; induction n with
    | zero => intro t h; exact h
    | succ n ih => intro t h; exact ⟨by decide, ih t h⟩
  exact this _ _ (popN_simple (fun _ => print6_simple (put6_simple 0 (t := .halt) trivial) _) _ _)

/-! ## 나무가 쓰는 명령 -/

theorem uses_put7 (hw : Mid w) {L : List Op} (h1 : .dup ∈ L) (h2 : .cmp ∈ L) (h3 : .sub ∈ L) (v : Int) {t : Tree} (ht : t.Uses L) :
    ((C7 hw).put v t).Uses L := by
  have ho : ∀ s : Tree, s.Uses L → (one7 s).Uses L := fun s hs => ⟨h1, h1, h2, hs⟩
  have hz : ∀ s : Tree, s.Uses L → (zero7 s).Uses L := fun s hs => ho _ ⟨h1, h3, hs⟩
  have hd : ∀ s : Tree, s.Uses L → (dec7 s).Uses L := fun s hs => ho _ ⟨h3, hs⟩
  have hi : ∀ s : Tree, s.Uses L → (inc7 s).Uses L := fun s hs => hz _ (hd _ ⟨h3, hs⟩)
  have hp : ∀ n (s : Tree), s.Uses L → (pos7 n s).Uses L := by
    intro n; induction n with
    | zero => exact hz
    | succ n ih => intro s hs; exact ih _ (hi _ hs)
  have hn : ∀ n (s : Tree), s.Uses L → (neg7 n s).Uses L := by
    intro n; induction n with
    | zero => exact hz
    | succ n ih => intro s hs; exact ih _ (hd _ hs)
  cases v with
  | ofNat n => exact hp _ _ ht
  | negSucc n => exact hn _ _ ht

def L7 : List Op := [.readNum, .dup, .cmp, .sub, .br, .printChr, .halt]
def L6 : List Op := [.readChr, .dup, .sub, .br, .printChr, .halt]

theorem drop1_uses {L : List Op} {t : Tree} (h : t.Uses L) : (drop1 t).Uses L := ⟨h, h⟩

theorem uses_search7 (hw : Mid w) {k : Int → Tree} (hk : ∀ v, (k v).Uses L7) : ∀ vs, (search (C7 hw) vs k).Uses L7 := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨by decide, uses_put7 hw (by decide) (by decide) (by decide) _ ⟨by decide, ih, hk v⟩⟩

theorem uses_readN7 (hw : Mid w) {k : List Int → Tree} (hk : ∀ l, (k l).Uses L7) : ∀ n acc, (readN (C7 hw) n acc k).Uses L7 := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih =>
    intro acc
    unfold readN
    generalize upto (-1000) 2001 = vs
    have h := uses_search7 hw (k := fun v => drop1 (readN (C7 hw) n (acc ++ [v]) k)) (fun v => drop1_uses (ih _)) vs
    have h1 : Op.readNum ∈ L7 := by decide
    exact And.intro h1 h

theorem uses_print7 (hw : Mid w) {t : Tree} (ht : t.Uses L7) : ∀ cs, (printL (C7 hw) cs t).Uses L7 := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact uses_put7 hw (by decide) (by decide) (by decide) _ ⟨by decide, ih⟩

theorem tree7_uses (hw : Mid w) : (tree7 hw).Uses L7 :=
  ⟨by decide, uses_search7 hw (fun _ => uses_readN7 hw (fun _ => uses_print7 hw
    (uses_put7 hw (by decide) (by decide) (by decide) 0 (t := .halt) trivial) _) _ _) _⟩

theorem uses_put6 (v : Int) {t : Tree} (ht : t.Uses L6) : (put6 v t).Uses L6 := by
  have hz : ∀ s : Tree, s.Uses L6 → (zero6 s).Uses L6 := fun s hs => ⟨by decide, by decide, by decide, hs⟩
  have hi : ∀ s : Tree, s.Uses L6 → (inc6 s).Uses L6 := fun s hs => ⟨by decide, by decide, hs⟩
  cases v with
  | ofNat n =>
    show (pos6 n t).Uses L6
    revert t
    induction n with
    | zero => intro t ht; exact hz _ ht
    | succ n ih => intro t ht; exact ih (hi _ ht)
  | negSucc n => exact ⟨by decide, ht⟩

theorem uses_search6 {k : Int → Tree} (hk : ∀ v, (k v).Uses L6) : ∀ vs, (search6 vs k).Uses L6 := by
  intro vs
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨by decide, uses_put6 _ ⟨by decide, ih, hk v⟩⟩

theorem uses_popN {k : List Int → Tree} (hk : ∀ l, (k l).Uses L6) : ∀ n acc, (popN n acc k).Uses L6 := by
  intro n
  induction n with
  | zero => intro acc; exact hk acc
  | succ n ih => intro acc; exact uses_search6 (fun v => drop1_uses (ih _)) _

theorem uses_print6 {t : Tree} (ht : t.Uses L6) : ∀ cs, (print6 cs t).Uses L6 := by
  intro cs
  induction cs with
  | nil => exact ht
  | cons c cs ih => exact uses_put6 _ ⟨by decide, ih⟩

theorem tree6_uses : tree6.Uses L6 := by
  have : ∀ n (t : Tree), t.Uses L6 → (readK n t).Uses L6 := by
    intro n; induction n with
    | zero => intro t h; exact h
    | succ n ih => intro t h; exact ⟨by decide, ih t h⟩
  exact this _ _ (uses_popN (fun _ => uses_print6 (uses_put6 0 (t := .halt) trivial) _) _ _)

/-! ## 하한: 명령 종류로 다시 쓰기 -/

theorem nodup_length : ∀ (L K : List Op), L.Nodup → (∀ o ∈ L, o ∈ K) → L.length ≤ K.length := by
  intro L
  induction L with
  | nil => intro K _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro K hn hs
    have ha : a ∈ K := hs a List.mem_cons_self
    have hn' := List.nodup_cons.1 hn
    have := ih (K.erase a) hn'.2 (by
      intro o ho
      have hne : o ≠ a := fun e => hn'.1 (e ▸ ho)
      exact (List.mem_erase_of_ne hne).2 (hs o (List.mem_cons_of_mem _ ho)))
    rw [List.length_erase_of_mem ha] at this
    have : 0 < K.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem only_length {src : List Char} {L K : List Op} (hK : UsesOnly src K) (hn : L.Nodup)
    (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) : L.length ≤ K.length :=
  nodup_length L K hn (fun o ho => (hK o (hu o ho).2).resolve_left (hu o ho).1)

theorem kinds_lower6 {src : List Char} (h : Solves w src) {K : List Op} (hK : UsesOnly src K) : 6 ≤ K.length := by
  obtain ⟨o, ho, hu⟩ := need_arith h
  have n := arith_ne ho
  have mk : ∀ r : Op, (r = .readNum ∨ r = .readChr) → Uses src r → 6 ≤ K.length := by
    intro r hr hru
    refine only_length (L := [r, o, .halt, .printChr, .br, .dup]) hK ?_ ?_
    · have : r ≠ o := by rcases hr with e | e <;> subst e <;> intro e' <;> simp_all
      rcases hr with e | e <;> subst e <;> simp_all
    · intro x hx
      simp at hx
      rcases hx with e | e | e | e | e | e <;> subst e
      · exact ⟨by rcases hr with e | e <;> subst e <;> decide, hru⟩
      · exact ⟨n.1, hu⟩
      · exact ⟨by decide, need_halt h⟩
      · exact ⟨by decide, need_printChr h⟩
      · exact ⟨by decide, need_br h⟩
      · exact ⟨by decide, need_dup h⟩
  rcases need_read h with e | e
  · exact mk _ (.inl rfl) e
  · exact mk _ (.inr rfl) e

theorem kinds_lower7 {src : List Char} (h : Solves id src) (hr : ¬ Uses src .readChr) {K : List Op}
    (hK : UsesOnly src K) : 7 ≤ K.length := by
  obtain ⟨a, b, hab, ha, hb, ua, ub⟩ := need_two_makers h hr
  have na := maker_ne ha; have nb := maker_ne hb
  have hread : Uses src .readNum := (need_read h).resolve_right hr
  refine only_length (L := [a, b, .readNum, .halt, .printChr, .br, .dup]) hK ?_ ?_
  · simp_all
  · intro x hx
    simp at hx
    rcases hx with e | e | e | e | e | e | e <;> subst e
    · exact ⟨na.1, ua⟩
    · exact ⟨nb.1, ub⟩
    · exact ⟨by decide, hread⟩
    · exact ⟨by decide, need_halt h⟩
    · exact ⟨by decide, need_printChr h⟩
    · exact ⟨by decide, need_br h⟩
    · exact ⟨by decide, need_dup h⟩

theorem tree_solves {T : Tree} (hs : T.Simple) (h : ∀ xs, Valid xs → T.run w (mem0 xs) = some (text (sort xs))) :
    Solves w (prog T ' ') := by
  intro xs hv
  obtain ⟨n, hn⟩ := prog_run hs (x := ' ') (by decide) (h xs hv)
  exact ⟨n, _, hn, .inl rfl⟩

/-- **정리 (명령 종류의 최솟값).** BOJ 2750 을 푸는 데 필요한 서로 다른 명령(ㅇ 제외)은 정확히 6가지다. -/
theorem kinds_exact6 (hw : Mid w) :
    (∃ src, Solves w src ∧ UsesOnly src [.readChr, .dup, .sub, .br, .printChr, .halt]) ∧
    (∀ src K, Solves w src → UsesOnly src K → 6 ≤ K.length) :=
  ⟨⟨prog tree6 ' ', tree_solves tree6_simple (fun _ hv => tree6_run hw hv),
    prog_only (L := L6) (by decide) (by decide) tree6_simple tree6_uses (.inl blank_op)⟩,
   fun _ _ h hK => kinds_lower6 h hK⟩

/-- **정리.** `밯` 을 쓰지 않으면 정확히 7가지다. -/
theorem kinds_exact7 :
    (∃ src, Solves id src ∧ ¬ Uses src .readChr ∧ UsesOnly src [.readNum, .dup, .cmp, .sub, .br, .printChr, .halt]) ∧
    (∀ src K, Solves id src → ¬ Uses src .readChr → UsesOnly src K → 7 ≤ K.length) := by
  have ho : UsesOnly (prog (tree7 mid_id) ' ') L7 :=
    prog_only (L := L7) (by decide) (by decide) (tree7_simple mid_id) (tree7_uses mid_id) (.inl blank_op)
  refine ⟨⟨_, tree_solves (tree7_simple mid_id) (fun _ hv => tree7_run mid_id hv), ?_, ho⟩,
    fun _ _ h hr hK => kinds_lower7 h hr hK⟩
  intro h
  rcases ho _ h with e | e
  · cases e
  · revert e; decide

end Aheui


/- ════════ 6-1. 크기를 옛 방식으로 세는 판 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (1) — 일반 틀
  rpaheui 1.2.2-24-gb66f488 (백준 도움말에 적힌 판)은 저장 공간의 크기를 따로 세어 두고 ㅅ 을 실행할 때만 다시 맞춘다.
  ㅆ 으로 지금 고른 저장 공간에 되돌려 넣으면 실제 크기는 그대로인데 세어 둔 값은 1 줄어든다.
  `old = true` 가 그 판, `old = false` 가 명세와 1.2.5 의 동작이다.
-/
namespace Aheui

/-- 명령이 필요로 하는 원소 수 -/
def Op.need : Op → Nat
  | .add | .mul | .sub | .div | .mod | .cmp | .swap => 2
  | .br | .pop | .printNum | .printChr | .dup | .mov _ => 1
  | _ => 0

/-- 명령을 마친 뒤 세어 두는 크기. `len` 은 지금 고른 저장 공간의 실제 크기다. -/
def Op.count (o : Op) (old : Bool) (c len : Nat) : Nat :=
  match old with
  | false => len
  | true => match o with
    | .sel _ => len
    | .dup | .push _ | .readNum | .readChr => c + 1
    | .nop | .halt | .swap => c
    | _ => c - 1

/-- 크기를 c 로 세고 있는 기계의 실행. 실제로는 원소가 모자란데 세어 둔 값이 넉넉하면 `none`(잘못된 접근)이다. -/
def evalC (old : Bool) (w : Int → Int) (g : List (List Char)) :
    Nat → Ctl → Mem → Nat → Option (List Char × Mem)
  | 0, _, _, _ => none
  | n+1, k, m, c =>
    if c < (fetch g k).need then evalC old w g n (next g k false) m c
    else if (m.sto m.sel).length < (fetch g k).need then none
    else match exec w (fetch g k) m with
      | .halt => some ([], m)
      | .stuck => none
      | .ok fwd out m' =>
        (evalC old w g n (next g k fwd) m' ((fetch g k).count old c (m'.sto m'.sel).length)).map
          (fun x => (out ++ x.1, x.2))

theorem exec_short {w o m} (h : (m.sto m.sel).length < o.need) : exec w o m = .ok false [] m := by
  cases o <;> simp only [Op.need] at h <;> try omega
  all_goals
    simp only [exec, bin]
    cases hs : m.sto m.sel with
    | nil => rfl
    | cons a l =>
      rw [hs] at h
      first
        | (simp only [List.length_cons] at h; omega)
        | (cases l with
           | nil => rfl
           | cons b l => simp only [List.length_cons] at h; omega)

/-- 세는 방식이 실제 크기 그대로이면 표준 의미론과 같다. -/
theorem evalC_false (w g) : ∀ n k m, evalC false w g n k m (m.sto m.sel).length = evalM w g n k m := by
  intro n
  induction n with
  | zero => intro k m; rfl
  | succ n ih =>
    intro k m
    unfold evalC evalM
    by_cases h : (m.sto m.sel).length < (fetch g k).need
    · rw [if_pos h, ih, exec_short h]
      simp
    · rw [if_neg h, if_neg h]
      cases exec w (fetch g k) m with
      | halt => rfl
      | stuck => rfl
      | ok fwd out m' => simp only [Op.count, ih]

theorem evalM_eval (w g) : ∀ n k m, (evalM w g n k m).map (·.1) = eval w g n k m := by
  intro n
  induction n with
  | zero => intro k m; rfl
  | succ n ih =>
    intro k m
    unfold evalM eval
    cases exec w (fetch g k) m with
    | halt => rfl
    | stuck => rfl
    | ok fwd out m' =>
      simp only [← ih, Option.map_map]
      rfl

/-! ## 흐름도 -/

structure Flow where
  N : Type
  s0 : N
  op : N → AOp
  nx : N → Bool → N
  lv : N → Bool → Bool

/-- 추상 기계의 한 걸음 -/
def stepC (old : Bool) (w : Int → Int) (o : AOp) (t : St) (c : Nat) : Option (Bool × List Char × St × Nat) :=
  if c < o.op.need then some (false, [], t, c)
  else if (t.get t.r).length < o.op.need then none
  else match o.run w t with
    | none => none
    | some (f, out, t') => some (f, out, t', o.op.count old c (t'.get t'.r).length)

/-- 노드 p, 상태 t, 세어 둔 크기 c 에서 시작해 `out` 을 출력하고 현재 스택이 빈 채로 끝난다. -/
inductive CRun (old : Bool) (F : Flow) (w : Int → Int) : F.N → St → Nat → List Char → Prop
  | halt {p t c} : F.op p = .halt → t.get t.r = [] → CRun old F w p t c []
  | tau {p t c f t' c' out} : F.lv p f = true → stepC old w (F.op p) t c = some (f, [], t', c') →
      CRun old F w (F.nx p f) t' c' out → CRun old F w p t c out
  | emit {p t c f o t' c' out} : F.lv p f = true → stepC old w (F.op p) t c = some (f, o, t', c') →
      CRun old F w (F.nx p f) t' c' out → CRun old F w p t c (o ++ out)

/-- `src` 가 흐름도 F 를 구현한다 -/
def FImpl (F : Flow) (src : List Char) (R : Ctl → F.N → Prop) : Prop :=
  (∃ k, Lands (rows src) start k ∧ R k F.s0) ∧
  ∀ k p, R k p → fetch (rows src) k = (F.op p).op ∧
    ∀ f, F.lv p f = true → ∃ k', Lands (rows src) (next (rows src) k f) k' ∧ R k' (F.nx p f)

theorem lands_evalC {g k k'} (h : Lands g k k') : ∃ n, ∀ old w j m c,
    ∃ c', (old = true → c' = c) ∧ (old = false → c = (m.sto m.sel).length → c' = c) ∧
      evalC old w g (n + j) k m c = evalC old w g j k' m c' := by
  induction h with
  | here _ => exact ⟨0, fun old w j m c => ⟨c, fun _ => rfl, fun _ _ => rfl, by rw [Nat.zero_add]⟩⟩
  | @pass k k' hf _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun old w j m c => ?_⟩
    obtain ⟨c', h1, h2, h3⟩ := hn old w j m (Op.count .nop old c (m.sto m.sel).length)
    have hc : old = true ∨ c = (m.sto m.sel).length → Op.count .nop old c (m.sto m.sel).length = c := by
      intro h
      cases old with
      | true => rfl
      | false => rcases h with h | h; · cases h
                 · exact h.symm
    refine ⟨c', fun ho => (h1 ho).trans (hc (.inl ho)), fun ho he => ?_, ?_⟩
    · exact (h2 ho (hc (.inr he) |>.trans he)).trans (hc (.inr he))
    · rw [show n + 1 + j = (n + j) + 1 from by omega]
      conv => lhs; unfold evalC
      simp only [hf, Op.need, Nat.not_lt_zero, if_false, exec]
      rw [h3]
      cases evalC old w g j k' m c' <;> simp

end Aheui


/- ════════ 6-2. 추상 실행에서 실제 실행으로 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (2) — 추상 실행에서 실제 실행으로
-/
namespace Aheui

/-- 세어 둔 크기의 불변식: 표준 의미론에서는 언제나 실제 크기다. -/
def Exact (old : Bool) (t : St) (c : Nat) : Prop := old = false → c = (t.get t.r).length

theorem stepC_exact {old w o t c f out t' c'} (h : stepC old w o t c = some (f, out, t', c')) (hc : Exact old t c) :
    Exact old t' c' := by
  unfold stepC at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, rfl⟩ := h; exact hc
  · split at h
    · cases h
    · split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl, rfl⟩ := h
        intro ho; subst ho; rfl

theorem stepC_eval {old w o t c f out t' c'} (h : stepC old w o t c = some (f, out, t', c')) (last : Int)
    (g : List (List Char)) (k : Ctl) (hk : fetch g k = o.op) :
    ∃ last', ∀ n, evalC old w g (n + 1) k (conc t last) c =
      (evalC old w g n (next g k f) (conc t' last') c').map (fun x => (out ++ x.1, x.2)) := by
  unfold stepC at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨last, fun n => ?_⟩
    conv => lhs; unfold evalC
    rw [hk, if_pos hlt]
    simp
  · rename_i hlt
    split at h
    · cases h
    · rename_i hle
      split at h
      · cases h
      · rename_i f0 out0 t0 hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨last', he⟩ := run_sound hr last
        refine ⟨last', fun n => ?_⟩
        conv => lhs; unfold evalC
        have e1 : (conc t last).sto (conc t last).sel = t.get t.r := by rw [conc_sel, conc_sto]
        have e2 : (conc t0 last').sto (conc t0 last').sel = t0.get t0.r := by rw [conc_sel, conc_sto]
        rw [hk, if_neg hlt, e1, if_neg hle, he]
        simp only [e2]

theorem impl_evalC {F : Flow} {src R} (h : FImpl F src R) {old w p t c out} (hr : CRun old F w p t c out) :
    Exact old t c → ∀ k last, R k p →
    ∃ n m', evalC old w (rows src) n k (conc t last) c = some (out, m') ∧ m'.sto m'.sel = [] := by
  have key : ∀ {p t c f o t' c' out}, F.lv p f = true → stepC old w (F.op p) t c = some (f, o, t', c') →
      (Exact old t' c' → ∀ k last, R k (F.nx p f) →
        ∃ n m', evalC old w (rows src) n k (conc t' last) c' = some (out, m') ∧ m'.sto m'.sel = []) →
      Exact old t c → ∀ k last, R k p →
      ∃ n m', evalC old w (rows src) n k (conc t last) c = some (o ++ out, m') ∧ m'.sto m'.sel = [] := by
    intro p t c f o t' c' out hl h1 ih hc k last hk
    obtain ⟨hf, hx⟩ := h.2 k p hk
    obtain ⟨last', h2⟩ := stepC_eval h1 last (rows src) k hf
    obtain ⟨k', hk1, hk2⟩ := hx f hl
    have hc' := stepC_exact h1 hc
    obtain ⟨n, hn⟩ := lands_evalC hk1
    obtain ⟨j, m', hj, he⟩ := ih hc' k' last' hk2
    obtain ⟨c2, e1, e2, e3⟩ := hn old w j (conc t' last') c'
    have ec : c2 = c' := by
      cases old with
      | true => exact e1 rfl
      | false => exact e2 rfl (by rw [conc_sel, conc_sto]; exact hc' rfl)
    refine ⟨n + j + 1, m', ?_, he⟩
    rw [h2, e3, ec, hj]; rfl
  induction hr with
  | @halt p t c hp he =>
    intro hc k last hk
    refine ⟨1, conc t last, ?_, by rw [conc_sel, conc_sto]; exact he⟩
    unfold evalC
    rw [(h.2 k _ hk).1, hp]
    rfl
  | tau hl h1 _ ih => exact key hl h1 ih
  | emit hl h1 _ ih => exact key hl h1 ih

/-! ## 표에 적은 제어 상태로 구현을 확인하기 -/

/-- 아무 일도 하지 않는 칸을 지나친다 -/
def skipNop (g : List (List Char)) : Nat → Ctl → Option Ctl
  | 0, _ => none
  | n+1, k => match fetch g k with
    | .nop => skipNop g n (next g k true)
    | _ => some k

theorem skipNop_lands {g} : ∀ {n k k'}, skipNop g n k = some k' → Lands g k k' := by
  intro n
  induction n with
  | zero => intro k k' h; cases h
  | succ n ih =>
    intro k k' h
    unfold skipNop at h
    split at h
    · rename_i hf; exact .pass hf (ih h)
    · rename_i hf
      simp only [Option.some.injEq] at h
      subst h
      exact .here (fun e => hf e)

deriving instance DecidableEq for Ctl

/-- 표 `tb` 의 모든 상태가 흐름도를 따르는지 검사한다 -/
def tblOK {N : Type} [DecidableEq N] (op : N → AOp) (nx : N → Bool → N) (lv : N → Bool → Bool)
    (g : List (List Char)) (tb : List (Ctl × N)) : Bool :=
  tb.all fun x =>
    decide (fetch g x.1 = (op x.2).op) &&
    [true, false].all fun f =>
      !(lv x.2 f) || match skipNop g 9 (next g x.1 f) with
        | some k' => decide ((k', nx x.2 f) ∈ tb)
        | none => false

theorem tbl_impl {F : Flow} [DecidableEq F.N] {src : List Char} {tb : List (Ctl × F.N)}
    (h0 : (match skipNop (rows src) 9 start with | some k => decide ((k, F.s0) ∈ tb) | none => false) = true)
    (h : tblOK F.op F.nx F.lv (rows src) tb = true) : FImpl F src (fun k p => (k, p) ∈ tb) := by
  constructor
  · split at h0
    · rename_i k hk; exact ⟨k, skipNop_lands hk, by simpa using h0⟩
    · cases h0
  · intro k p hk
    have h1 := List.all_eq_true.1 h (k, p) hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, fun f hl => ?_⟩
    have h2 := List.all_eq_true.1 h1.2 f (by cases f <;> simp)
    simp only [hl, Bool.not_true, Bool.false_or] at h2
    split at h2
    · rename_i k' hk'; exact ⟨k', skipNop_lands hk', by simpa using h2⟩
    · cases h2

end Aheui


/- ════════ 6-3. 코드 2: 흐름도 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (3) — 23자 코드 2 의 흐름도
  대벌뱡싀빠싼퓨멓 / 벙뮹텨퍄츄뻐써 / 샨하조쏳싸섷빠싼
-/
namespace Aheui

def codeB : List Char :=
  ['대','벌','뱡','싀','빠','싼','퓨','멓','\n',
   '벙','뮹','텨','퍄','츄','뻐','써','\n',
   '샨','하','조','쏳','싸','섷','빠','싼']

inductive NB where
  | m0 | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8 | m9 | m10 | m11 | m12 | m13 | m14 | m15 | m16 | m17 | m18 | m19 | m20 | m21 | m22 | m23 | m24
  deriving DecidableEq, Repr
open NB

def opB : NB → AOp
  | m0 => .add
  | m1 => .sel .S
  | m2 => .cmp
  | m3 => .sub
  | m4 => .read
  | m5 => .read
  | m6 => .br
  | m7 => .dup
  | m8 => .mov .A
  | m9 => .mov .A
  | m10 => .mov .S
  | m11 => .sel .A
  | m12 => .dup
  | m13 => .sel .P
  | m14 => .mov .P
  | m15 => .swap
  | m16 => .swap
  | m17 => .sel .A
  | m18 => .dup
  | m19 => .pnum
  | m20 => .mov .S
  | m21 => .push5
  | m22 => .halt
  | m23 => .add
  | m24 => .pchr

def nxB : NB → Bool → NB
  | m0, true => m1 | m0, false => m1
  | m1, true => m2 | m1, false => m2
  | m2, true => m3 | m2, false => m4
  | m3, true => m5 | m3, false => m6
  | m4, true => m7 | m4, false => m7
  | m5, true => m8 | m5, false => m8
  | m6, true => m7 | m6, false => m9
  | m7, true => m10 | m7, false => m11
  | m8, true => m12 | m8, false => m12
  | m9, true => m13 | m9, false => m14
  | m10, true => m15 | m10, false => m15
  | m11, true => m7 | m11, false => m7
  | m12, true => m6 | m12, false => m6
  | m13, true => m9 | m13, false => m9
  | m14, true => m16 | m14, false => m17
  | m15, true => m18 | m15, false => m18
  | m16, true => m12 | m16, false => m19
  | m17, true => m14 | m17, false => m14
  | m18, true => m20 | m18, false => m13
  | m19, true => m21 | m19, false => m22
  | m20, true => m1 | m20, false => m1
  | m21, true => m23 | m21, false => m23
  | m22, true => m22 | m22, false => m22
  | m23, true => m24 | m23, false => m21
  | m24, true => m15 | m24, false => m15

def lvB : NB → Bool → Bool
  | m0, true => false | m0, false => true
  | m1, true => true | m1, false => false
  | m2, true => true | m2, false => true
  | m3, true => true | m3, false => true
  | m4, true => true | m4, false => false
  | m5, true => true | m5, false => false
  | m6, true => true | m6, false => true
  | m7, true => true | m7, false => true
  | m8, true => true | m8, false => false
  | m9, true => true | m9, false => true
  | m10, true => true | m10, false => false
  | m11, true => true | m11, false => false
  | m12, true => true | m12, false => false
  | m13, true => true | m13, false => false
  | m14, true => true | m14, false => true
  | m15, true => true | m15, false => true
  | m16, true => true | m16, false => true
  | m17, true => true | m17, false => false
  | m18, true => true | m18, false => true
  | m19, true => true | m19, false => true
  | m20, true => true | m20, false => false
  | m21, true => true | m21, false => false
  | m22, true => false | m22, false => false
  | m23, true => true | m23, false => true
  | m24, true => true | m24, false => false

def FB : Flow := ⟨NB, m0, opB, nxB, lvB⟩
instance : DecidableEq FB.N := inferInstanceAs (DecidableEq NB)

def tabB : List (Ctl × NB) :=
  [(⟨0, 0, .down, 1⟩, m0),
   (⟨2, 0, .up, 1⟩, m1),
   (⟨2, 0, .right, 1⟩, m1),
   (⟨2, 2, .right, 2⟩, m2),
   (⟨1, 2, .up, 1⟩, m3),
   (⟨0, 2, .down, 1⟩, m4),
   (⟨1, 0, .left, 2⟩, m5),
   (⟨1, 4, .right, 2⟩, m6),
   (⟨1, 4, .left, 1⟩, m6),
   (⟨0, 4, .right, 2⟩, m7),
   (⟨0, 4, .down, 2⟩, m7),
   (⟨0, 4, .right, 1⟩, m7),
   (⟨1, 6, .left, 1⟩, m8),
   (⟨2, 4, .up, 2⟩, m9),
   (⟨2, 4, .left, 1⟩, m9),
   (⟨0, 5, .right, 1⟩, m10),
   (⟨0, 3, .left, 1⟩, m11),
   (⟨1, 5, .left, 1⟩, m12),
   (⟨1, 5, .right, 2⟩, m12),
   (⟨2, 5, .right, 1⟩, m13),
   (⟨2, 5, .left, 1⟩, m13),
   (⟨2, 3, .left, 1⟩, m14),
   (⟨2, 3, .up, 1⟩, m14),
   (⟨0, 6, .right, 1⟩, m15),
   (⟨0, 6, .left, 1⟩, m15),
   (⟨1, 3, .up, 1⟩, m16),
   (⟨0, 3, .down, 1⟩, m17),
   (⟨2, 6, .down, 2⟩, m18),
   (⟨2, 6, .up, 2⟩, m18),
   (⟨1, 1, .left, 2⟩, m19),
   (⟨2, 7, .right, 1⟩, m20),
   (⟨0, 1, .down, 2⟩, m21),
   (⟨0, 1, .right, 1⟩, m21),
   (⟨2, 1, .up, 2⟩, m22),
   (⟨0, 0, .left, 1⟩, m23),
   (⟨0, 7, .left, 1⟩, m24)]

theorem codeB_impl : FImpl FB codeB (fun k p => (k, p) ∈ tabB) :=
  tbl_impl (F := FB) (by decide +kernel) (by decide +kernel)

/-! ## 실행 -/

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev RB (old : Bool) (w : Int → Int) (p : NB) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun old FB w p t c out

theorem stepC_br {v : Int} {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c) :
    stepC old w .br t c = some (decide (v ≠ 0), [], t.put t.r l, Op.count .br old c ((t.put t.r l).get t.r).length) := by
  unfold stepC
  have h1 : ¬ c < (AOp.br).op.need := by show ¬ c < 1; omega
  rw [if_neg h1, hg]
  have h2 : ¬ (v :: l).length < (AOp.br).op.need := by show ¬ l.length + 1 < 1; omega
  rw [if_neg h2]
  simp only [AOp.run, hg, put_r, AOp.op]

/-! ### 되돌리기 -/

theorem backB : ∀ (P A : List Int) (i : List Char),
    RB old w m14 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    RB old w m9 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; cases old <;> (tau; tau; tau; exact h)
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    cases old <;> (tau; tau; exact h')

end Aheui


/- ════════ 6-4. 코드 2: 읽기 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (4) — 코드 2 의 정당성
-/
namespace Aheui
open NB

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

/-- ㅊ 에서 0 이 아닌 값 -/
theorem brT {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : RB old w m7 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : RB old w m6 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br hg hc]; simp [hv]

/-- ㅊ 에서 0 -/
theorem brF {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : RB old w m9 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : RB old w m6 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br hg hc]; simp

/-! ### 읽기 -/

theorem startB {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest))
    (h : RB old w m7 ⟨.S, [], [N], [], rest⟩ 1 out) : RB old w m0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC old w .read ⟨.S, [], [], [], inp⟩ c
      = some (true, [], ⟨.S, [], [N], [], rest⟩, Op.count .readNum old c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  cases old <;>
  · tau; tau; tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    exact h

theorem read_oneB (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : RB old w m6 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    RB old w m7 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
  have hcmp : ∀ k, 2 ≤ k → stepC old w .cmp ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩, Op.count .cmp old k 2) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 3 < 2; omega)]
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  have hsub : ∀ k, 2 ≤ k → stepC old w .sub ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩, Op.count .sub old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  have hread : ∀ k, stepC old w .read ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [y, ((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum old k 2) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ 1 < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  cases old <;>
  · tau; tau; tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_readB (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    RB old w m14 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    RB old w m7 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_oneB hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brF rfl (by decide) ?_
      have h' : RB old w m14 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      cases old <;> (tau; tau; tau; tau; tau; exact h')
    | cons z zs =>
      refine brT (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      have h' := ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)
      cases old <;> exact h'

end Aheui


/- ════════ 6-5. 코드 2: 고르기, 출력, 전체 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (5) — 고르기, 출력, 전체
-/
namespace Aheui
open NB

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

/-! ### 두 수의 비교 -/

theorem stepC_cmp {x z : Int} {A P : List Int} {i : List Char} :
    stepC old w .cmp ⟨.S, A, [x, z], P, i⟩ 2
      = some (true, [], ⟨.S, A, [if x ≤ z then 1 else 0], P, i⟩, 1) := by
  cases old <;> rfl

/-- 맨 위가 더 크면 통로로 보낸다. -/
theorem cmp_big {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : RB old w m16 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    RB old w m2 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brF rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; tau; exact h)

/-- 맨 위가 더 작거나 같으면 두 수를 뒤집어 다시 비교한다. -/
theorem cmp_small {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : RB old w m2 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    RB old w m2 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brT (by decide) rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; tau; exact h)

/-- 새 수 b (≠ 0) 를 지금까지의 최솟값 m 과 견주기 시작한다. -/
theorem enterB {m b : Int} (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RB old w m2 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out) :
    RB old w m16 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  cases old <;>
  · tau; tau
    refine brT hb rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
    tau; tau; tau; tau; tau; tau
    exact h

/-- 새 수가 0 이면 통로의 수를 모두 되돌리고 처음부터 다시 고른다. -/
theorem restartB {m : Int} {r P : List Int} {i : List Char}
    (h : RB old w m14 ⟨.A, P.reverse ++ 0 :: m :: r, [], [], i⟩ (P.reverse ++ 0 :: m :: r).length out) :
    RB old w m16 ⟨.A, m :: 0 :: r, [], P, i⟩ (m :: 0 :: r).length out := by
  have h' := backB P (0 :: m :: r) i h
  cases old <;>
  · tau; tau
    refine brF rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
    tau; tau; exact h'

theorem stepB {m b : Int} (hne : m ≠ b) (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RB old w m16 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    RB old w m16 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  refine enterB hb ?_
  by_cases hab : m ≤ b
  · rw [if_pos hab, if_pos hab] at h
    exact cmp_small hab (cmp_big (by omega) h)
  · rw [if_neg hab, if_neg hab] at h
    exact cmp_big hab h

/-- 한 걸음에서 남는 수와 통로로 가는 수 -/
theorem step_perm (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

/-- 남은 수에 0 이 없으면 최솟값을 끝까지 고른다. -/
theorem scanB : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup → (0 : Int) ∉ r →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, RB old w m19 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        RB old w m16 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _ _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) h
  | cons b r ih =>
    intro a P hn h0
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => h0 (by simp [e])
    have hp := step_perm a b r
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h2, h3⟩ := ih (if a ≤ b then a else b) ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2 (fun h => h0 (List.mem_cons_of_mem _ h))
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans hp)
    · intro x hx
      have ha := h2 _ List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hx
      · by_cases h : x ≤ b
        · rw [if_pos h] at ha; exact ha
        · rw [if_neg h] at ha; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · by_cases h : a ≤ x
          · rw [if_pos h] at ha; omega
          · rw [if_neg h] at ha; exact ha
        · exact h2 x (List.mem_cons_of_mem _ hx)
    · intro i out h
      exact stepB hne hb (h3 i out (by simpa using h))

/-- 0 을 만날 때까지 고르고, 0 을 만나면 처음부터 다시 시작한다. -/
theorem scanZ : ∀ (r1 : List Int) (a : Int) (r2 P : List Int), (a :: (r1 ++ 0 :: r2)).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r1) ∧
      ∀ i out, RB old w m14 ⟨.A, (Q ++ P).reverse ++ 0 :: m :: r2, [], [], i⟩
          ((Q ++ P).reverse ++ 0 :: m :: r2).length out →
        RB old w m16 ⟨.A, a :: (r1 ++ 0 :: r2), [], P, i⟩ (a :: (r1 ++ 0 :: r2)).length out := by
  intro r1
  induction r1 with
  | nil =>
    intro a r2 P _
    exact ⟨a, [], List.Perm.refl _, fun i out h => restartB h⟩
  | cons b r1 ih =>
    intro a r2 P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => (List.nodup_cons.1 (List.nodup_cons.1 hn).2).1 (by simp [e])
    have hp := step_perm a b (r1 ++ 0 :: r2)
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h3⟩ := ih (if a ≤ b then a else b) r2 ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans (step_perm a b r1))
    · intro i out h
      exact stepB hne hb (h3 i out (by simpa using h))

/-- 0 이 k 번째에 있을 때의 한 바퀴. 다시 시작할 때마다 0 이 한 칸 앞으로 온다. -/
theorem passZ : ∀ (k : Nat) (pre post : List Int) (d : Int), pre.length = k → (pre ++ 0 :: post).Nodup →
    ∃ m Q, (m :: Q).Perm (pre ++ 0 :: post) ∧ (∀ x ∈ pre ++ 0 :: post, m ≤ x) ∧
      ∀ i out, RB old w m19 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RB old w m14 ⟨.A, d :: (pre ++ 0 :: post), [], [], i⟩ (d :: (pre ++ 0 :: post)).length out := by
  intro k
  induction k with
  | zero =>
    intro pre post d hk hn
    have : pre = [] := List.length_eq_zero_iff.1 hk
    subst this
    obtain ⟨m, Q, h1, h2, h3⟩ := scanB (old := old) (w := w) post 0 [d] hn (List.nodup_cons.1 hn).1
    refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
    have h' := h3 i out h
    cases old <;> (tau; exact h')
  | succ k ih =>
    intro pre post d hk hn
    cases pre with
    | nil => cases hk
    | cons a r1 =>
      obtain ⟨m0, Q0, h1, h3⟩ := scanZ (old := old) (w := w) r1 a post [d] hn
      have hl : Q0.length = k := by
        have := h1.length_eq
        simp only [List.length_cons] at this hk; omega
      have hp : (Q0.reverse ++ 0 :: m0 :: post).Perm ((a :: r1) ++ 0 :: post) := by
        have e1 : (Q0.reverse ++ 0 :: m0 :: post).Perm (Q0 ++ 0 :: m0 :: post) :=
          (List.reverse_perm Q0).append_right _
        have e2 : (Q0 ++ 0 :: m0 :: post).Perm (m0 :: (Q0 ++ 0 :: post)) := by
          have : (Q0 ++ 0 :: m0 :: post).Perm (Q0 ++ m0 :: 0 :: post) :=
            List.Perm.append_left _ (List.Perm.swap _ _ _)
          exact this.trans List.perm_middle
        exact e1.trans (e2.trans (h1.append_right (0 :: post)))
      obtain ⟨m, Q, g1, g2, g3⟩ := ih Q0.reverse (m0 :: post) d (by simpa using hl) (hp.nodup_iff.2 hn)
      refine ⟨m, Q, g1.trans hp, fun x hx => g2 x (hp.mem_iff.2 hx), fun i out h => ?_⟩
      have h' := h3 i out (by simpa using g3 i out h)
      cases old <;> (tau; exact h')

theorem passB (L : List Int) (hL : L ≠ []) (d : Int) (hn : L.Nodup) :
    ∃ m Q, (m :: Q).Perm L ∧ (∀ x ∈ L, m ≤ x) ∧
      ∀ i out, RB old w m19 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RB old w m14 ⟨.A, d :: L, [], [], i⟩ (d :: L).length out := by
  by_cases h0 : (0 : Int) ∈ L
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem h0
    exact passZ _ pre post d rfl hn
  · cases L with
    | nil => exact absurd rfl hL
    | cons a r =>
      obtain ⟨m, Q, h1, h2, h3⟩ := scanB (old := old) (w := w) r a [d] hn
        (fun h => h0 (List.mem_cons_of_mem _ h))
      refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
      have h' := h3 i out h
      cases old <;> (tau; exact h')

/-! ### 출력과 전체 -/

theorem printB (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : RB old w m14 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    RB old w m19 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := backB P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC old w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  cases old <;>
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ FB w m24 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau; tau; tau
    exact h'

theorem main_loopB (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    RB old w m14 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    cases old <;> (tau; tau; tau; exact CRun.halt rfl rfl)
  | succ n ih =>
    intro L hl hn d i
    have hL : L ≠ [] := by intro e; subst e; cases hl
    obtain ⟨m, Q, hp, hm, hr⟩ := passB (old := old) (w := w) L hL d hn
    refine hr i _ ?_
    rw [sort_min hp hm, text_cons]
    refine printB hw ?_
    have hlen : Q.length = n := by
      have := hp.length_eq
      simp only [List.length_cons] at this; omega
    have := ih Q.reverse (by simpa using hlen) ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
    simpa using this

theorem codeB_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    RB old w m0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine startB (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) ?_
  refine phase_readB hw xs [] h1 h2 ?_
  have := main_loopB (old := old) hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 2 는 두 판 모두에서 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem codeB_both (hw : Small w) {xs : List Int} (hv : Valid xs) (old : Bool) :
    ∃ n m', evalC old w (rows codeB) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC codeB_impl (codeB_run (old := old) hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

/-- 코드 2 는 표준 의미론에서 BOJ 2750 을 푼다. -/
theorem codeB_solves (hw : Small w) : Solves w codeB := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := codeB_both hw hv false
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem codeB_length : codeB.length = 25 ∧ hangulCount codeB = 23 ∧ codeB.count '\n' = 2 := by decide +kernel

end Aheui


/- ════════ 6-6. 코드 3: 흐름도 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (6) — 24자 코드 3
  슌수뺘쌰쌴셯 / 뺘쎻쑨뻐서뮿더벌멍하퍄 / 자텨퓨초싸뼈뱅
-/
namespace Aheui

def codeC : List Char :=
  ['슌','수','뺘','쌰','쌴','셯','\n',
   '뺘','쎻','쑨','뻐','서','뮿','더','벌','멍','하','퍄','\n',
   '자','텨','퓨','초','싸','뼈','뱅']

inductive NC where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15 | c16 | c17 | c18 | c19 | c20 | c21 | c22 | c23 | c24
  deriving DecidableEq, Repr
open NC

def opC : NC → AOp
  | c0 => .sel .S
  | c1 => .cmp
  | c2 => .sub
  | c3 => .read
  | c4 => .read
  | c5 => .br
  | c6 => .dup
  | c7 => .mov .A
  | c8 => .dup
  | c9 => .mov .A
  | c10 => .mov .S
  | c11 => .sel .A
  | c12 => .sel .P
  | c13 => .sel .A
  | c14 => .swap
  | c15 => .mov .P
  | c16 => .dup
  | c17 => .swap
  | c18 => .mov .S
  | c19 => .dup
  | c20 => .pnum
  | c21 => .push5
  | c22 => .halt
  | c23 => .add
  | c24 => .pchr

def nxC : NC → Bool → NC
  | c0, true => c1 | c0, false => c1
  | c1, true => c2 | c1, false => c3
  | c2, true => c4 | c2, false => c5
  | c3, true => c6 | c3, false => c6
  | c4, true => c7 | c4, false => c7
  | c5, true => c8 | c5, false => c9
  | c6, true => c5 | c6, false => c5
  | c7, true => c6 | c7, false => c6
  | c8, true => c10 | c8, false => c11
  | c9, true => c12 | c9, false => c13
  | c10, true => c14 | c10, false => c14
  | c11, true => c8 | c11, false => c8
  | c12, true => c9 | c12, false => c9
  | c13, true => c15 | c13, false => c15
  | c14, true => c16 | c14, false => c16
  | c15, true => c17 | c15, false => c17
  | c16, true => c18 | c16, false => c18
  | c17, true => c19 | c17, false => c20
  | c18, true => c0 | c18, false => c0
  | c19, true => c10 | c19, false => c10
  | c20, true => c21 | c20, false => c22
  | c21, true => c23 | c21, false => c23
  | c22, true => c22 | c22, false => c22
  | c23, true => c24 | c23, false => c21
  | c24, true => c12 | c24, false => c12

def lvC : NC → Bool → Bool
  | c0, true => true | c0, false => false
  | c1, true => true | c1, false => true
  | c2, true => true | c2, false => true
  | c3, true => true | c3, false => false
  | c4, true => true | c4, false => false
  | c5, true => true | c5, false => true
  | c6, true => true | c6, false => false
  | c7, true => true | c7, false => false
  | c8, true => true | c8, false => true
  | c9, true => true | c9, false => true
  | c10, true => true | c10, false => false
  | c11, true => true | c11, false => false
  | c12, true => true | c12, false => false
  | c13, true => true | c13, false => false
  | c14, true => true | c14, false => true
  | c15, true => true | c15, false => false
  | c16, true => true | c16, false => false
  | c17, true => true | c17, false => true
  | c18, true => true | c18, false => false
  | c19, true => true | c19, false => false
  | c20, true => true | c20, false => true
  | c21, true => true | c21, false => false
  | c22, true => false | c22, false => false
  | c23, true => true | c23, false => true
  | c24, true => true | c24, false => false

def FC : Flow := ⟨NC, c0, opC, nxC, lvC⟩
instance : DecidableEq FC.N := inferInstanceAs (DecidableEq NC)

def tabC : List (Ctl × NC) :=
  [(⟨0, 0, .down, 1⟩, c0),
   (⟨0, 0, .right, 2⟩, c0),
   (⟨2, 0, .down, 2⟩, c1),
   (⟨2, 1, .right, 1⟩, c2),
   (⟨2, 6, .left, 1⟩, c3),
   (⟨2, 6, .left, 2⟩, c4),
   (⟨2, 3, .right, 2⟩, c5),
   (⟨2, 3, .left, 2⟩, c5),
   (⟨2, 5, .left, 1⟩, c6),
   (⟨2, 5, .right, 1⟩, c6),
   (⟨2, 4, .left, 2⟩, c7),
   (⟨1, 3, .up, 1⟩, c8),
   (⟨1, 3, .left, 1⟩, c8),
   (⟨0, 3, .down, 1⟩, c9),
   (⟨0, 3, .left, 2⟩, c9),
   (⟨1, 2, .left, 1⟩, c10),
   (⟨1, 2, .right, 2⟩, c10),
   (⟨1, 4, .right, 1⟩, c11),
   (⟨0, 5, .right, 2⟩, c12),
   (⟨0, 5, .down, 2⟩, c12),
   (⟨0, 1, .left, 2⟩, c13),
   (⟨2, 2, .down, 1⟩, c14),
   (⟨1, 1, .down, 1⟩, c15),
   (⟨0, 2, .down, 2⟩, c16),
   (⟨0, 2, .up, 2⟩, c16),
   (⟨1, 10, .left, 2⟩, c17),
   (⟨0, 4, .right, 2⟩, c18),
   (⟨1, 0, .right, 2⟩, c19),
   (⟨1, 8, .left, 2⟩, c20),
   (⟨1, 7, .left, 1⟩, c21),
   (⟨1, 7, .right, 1⟩, c21),
   (⟨1, 9, .right, 1⟩, c22),
   (⟨1, 6, .left, 1⟩, c23),
   (⟨1, 5, .left, 1⟩, c24)]

theorem codeC_impl : FImpl FC codeC (fun k p => (k, p) ∈ tabC) :=
  tbl_impl (F := FC) (by decide +kernel) (by decide +kernel)

end Aheui


/- ════════ 6-7. 코드 3: 정당성 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (7) — 코드 3 의 정당성
  0 을 따로 보지 않으므로 다시 시작하는 일이 없다.
-/
namespace Aheui
open NC

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev RC (old : Bool) (w : Int → Int) (p : NC) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun old FC w p t c out

theorem stepC_brC {v : Int} {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c) :
    stepC old w .br t c = some (decide (v ≠ 0), [], t.put t.r l, Op.count .br old c ((t.put t.r l).get t.r).length) := by
  unfold stepC
  have h1 : ¬ c < (AOp.br).op.need := by show ¬ c < 1; omega
  rw [if_neg h1, hg]
  have h2 : ¬ (v :: l).length < (AOp.br).op.need := by show ¬ l.length + 1 < 1; omega
  rw [if_neg h2]
  simp only [AOp.run, hg, put_r, AOp.op]

theorem brTC {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : RC old w c8 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : RC old w c5 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_brC hg hc]; simp [hv]

theorem brFC {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : RC old w c9 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : RC old w c5 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_brC hg hc]; simp

theorem backC : ∀ (P A : List Int) (i : List Char),
    RC old w c15 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    RC old w c9 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; cases old <;> (tau; tau; exact h)
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    cases old <;> (tau; tau; exact h')

/-! ### 읽기 -/

theorem startC {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : RC old w c8 ⟨.S, [], [N], [], rest⟩ 1 out) : RC old w c0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC old w .read ⟨.S, [], [], [], inp⟩ c
      = some (true, [], ⟨.S, [], [N], [], rest⟩, Op.count .readNum old c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  cases old <;>
  · tau; tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau
    exact brTC hN rfl (show (1:Nat) ≤ 2 by decide) h

theorem read_oneC (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : RC old w c5 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    RC old w c8 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
  have hcmp : ∀ k, 2 ≤ k → stepC old w .cmp ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩, Op.count .cmp old k 2) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 3 < 2; omega)]
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  have hsub : ∀ k, 2 ≤ k → stepC old w .sub ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩, Op.count .sub old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  have hread : ∀ k, stepC old w .read ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [y, ((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum old k 2) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ 1 < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  cases old <;>
  · tau; tau; tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_readC (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    RC old w c15 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    RC old w c8 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_oneC hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brFC rfl (by decide) ?_
      have h' : RC old w c15 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      cases old <;> (tau; tau; tau; tau; exact h')
    | cons z zs =>
      refine brTC (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      have h' := ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)
      cases old <;> exact h'

/-! ### 고르기 -/

theorem stepC_cmpC {x z : Int} {A P : List Int} {i : List Char} :
    stepC old w .cmp ⟨.S, A, [x, z], P, i⟩ 2
      = some (true, [], ⟨.S, A, [if x ≤ z then 1 else 0], P, i⟩, 1) := by
  cases old <;> rfl

theorem cmp_bigC {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : RC old w c17 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    RC old w c1 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmpC ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brFC rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; exact h)

theorem cmp_smallC {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : RC old w c1 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    RC old w c1 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmpC ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brTC (by decide) rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; tau; exact h)

theorem stepC_C {m b : Int} (hne : m ≠ b) {r P : List Int} {i : List Char}
    (h : RC old w c17 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    RC old w c17 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  have key : RC old w c1 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out := by
    by_cases hab : m ≤ b
    · rw [if_pos hab, if_pos hab] at h
      exact cmp_smallC hab (cmp_bigC (by omega) h)
    · rw [if_neg hab, if_neg hab] at h
      exact cmp_bigC hab h
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; exact key)

theorem step_permC (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

theorem scanC : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, RC old w c20 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        RC old w c17 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) h
  | cons b r ih =>
    intro a P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hp := step_permC a b r
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h2, h3⟩ := ih (if a ≤ b then a else b) ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans hp)
    · intro x hx
      have ha := h2 _ List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hx
      · by_cases h : x ≤ b
        · rw [if_pos h] at ha; exact ha
        · rw [if_neg h] at ha; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · by_cases h : a ≤ x
          · rw [if_pos h] at ha; omega
          · rw [if_neg h] at ha; exact ha
        · exact h2 x (List.mem_cons_of_mem _ hx)
    · intro i out h
      exact stepC_C hne (h3 i out (by simpa using h))

/-! ### 출력과 전체 -/

theorem printC (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : RC old w c15 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    RC old w c20 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := backC P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC old w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  cases old <;>
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ FC w c24 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loopC (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    RC old w c15 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    cases old <;> (tau; tau; tau; exact CRun.halt rfl rfl)
  | succ n ih =>
    intro L hl hn d i
    cases L with
    | nil => cases hl
    | cons a r =>
      obtain ⟨m, Q, hp, hm, hr⟩ := scanC (old := old) (w := w) r a [d] hn
      have hlen : Q.length = n := by
        have := hp.length_eq
        simp only [List.length_cons] at this hl; omega
      have h1 := ih Q.reverse (by simpa using hlen)
        ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
      have h2 := hr i (showInt m ++ '\n' :: text (sort Q.reverse)) (printC hw (by simpa using h1))
      rw [sort_min hp hm, text_cons]
      cases old <;> (tau; exact h2)

theorem codeC_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    RC old w c0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine startC (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_readC hw xs [] h1 h2 ?_
  have := main_loopC (old := old) hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 3 도 두 판 모두에서 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem codeC_both (hw : Small w) {xs : List Int} (hv : Valid xs) (old : Bool) :
    ∃ n m', evalC old w (rows codeC) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC codeC_impl (codeC_run (old := old) hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

theorem codeC_solves (hw : Small w) : Solves w codeC := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := codeC_both hw hv false
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem codeC_length : codeC.length = 26 ∧ hangulCount codeC = 24 ∧ codeC.count '\n' = 2 := by decide +kernel

end Aheui


/- ════════ 6-8. 코드 4: 흐름도 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (8) — 22자 코드 4
  샌투저샤뭉파빠쌴 / 븅서묳더벌하소 / 빠쳐샇써사쑿뿌
-/
namespace Aheui

def code22 : List Char :=
  ['샌','투','저','샤','뭉','파','빠','쌴','\n',
   '븅','서','묳','더','벌','하','소','\n',
   '빠','쳐','샇','써','사','쑿','뿌']

inductive N22 where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23
  deriving DecidableEq, Repr
open N22

def op22 : N22 → AOp
  | q0 => .sel .S
  | q1 => .read
  | q2 => .sel .S
  | q3 => .dup
  | q4 => .br
  | q5 => .dup
  | q6 => .mov .A
  | q7 => .dup
  | q8 => .sel .A
  | q9 => .sel .P
  | q10 => .sel .A
  | q11 => .mov .S
  | q12 => .mov .P
  | q13 => .sel .S
  | q14 => .swap
  | q15 => .halt
  | q16 => .cmp
  | q17 => .pnum
  | q18 => .sub
  | q19 => .sel .A
  | q20 => .push5
  | q21 => .sel .A
  | q22 => .add
  | q23 => .pchr

def nx22 : N22 → Bool → N22
  | q0, true => q1 | q0, false => q1
  | q1, true => q2 | q1, false => q2
  | q2, true => q3 | q2, false => q3
  | q3, true => q4 | q3, false => q4
  | q4, true => q5 | q4, false => q6
  | q5, true => q7 | q5, false => q8
  | q6, true => q9 | q6, false => q10
  | q7, true => q11 | q7, false => q11
  | q8, true => q7 | q8, false => q7
  | q9, true => q6 | q9, false => q6
  | q10, true => q12 | q10, false => q12
  | q11, true => q13 | q11, false => q13
  | q12, true => q14 | q12, false => q15
  | q13, true => q16 | q13, false => q16
  | q14, true => q7 | q14, false => q17
  | q15, true => q15 | q15, false => q15
  | q16, true => q18 | q16, false => q19
  | q17, true => q20 | q17, false => q10
  | q18, true => q21 | q18, false => q4
  | q19, true => q14 | q19, false => q14
  | q20, true => q22 | q20, false => q22
  | q21, true => q1 | q21, false => q1
  | q22, true => q23 | q22, false => q20
  | q23, true => q9 | q23, false => q9

def lv22 : N22 → Bool → Bool
  | q0, true => true | q0, false => false
  | q1, true => true | q1, false => false
  | q2, true => true | q2, false => false
  | q3, true => true | q3, false => false
  | q4, true => true | q4, false => true
  | q5, true => true | q5, false => true
  | q6, true => true | q6, false => true
  | q7, true => true | q7, false => false
  | q8, true => true | q8, false => false
  | q9, true => true | q9, false => false
  | q10, true => true | q10, false => false
  | q11, true => true | q11, false => false
  | q12, true => true | q12, false => true
  | q13, true => true | q13, false => false
  | q14, true => true | q14, false => true
  | q15, true => false | q15, false => false
  | q16, true => true | q16, false => true
  | q17, true => true | q17, false => true
  | q18, true => true | q18, false => true
  | q19, true => true | q19, false => false
  | q20, true => true | q20, false => false
  | q21, true => true | q21, false => false
  | q22, true => true | q22, false => true
  | q23, true => true | q23, false => false

def F22 : Flow := ⟨N22, q0, op22, nx22, lv22⟩
instance : DecidableEq F22.N := inferInstanceAs (DecidableEq N22)

def tab22 : List (Ctl × N22) :=
  [(⟨0, 0, .down, 1⟩, q0),
   (⟨1, 0, .down, 1⟩, q1),
   (⟨1, 0, .left, 1⟩, q1),
   (⟨0, 0, .down, 2⟩, q2),
   (⟨2, 0, .down, 2⟩, q3),
   (⟨2, 1, .right, 1⟩, q4),
   (⟨2, 1, .up, 1⟩, q4),
   (⟨2, 6, .left, 2⟩, q5),
   (⟨2, 3, .right, 2⟩, q6),
   (⟨2, 3, .right, 1⟩, q6),
   (⟨0, 6, .down, 1⟩, q7),
   (⟨0, 6, .up, 1⟩, q7),
   (⟨0, 6, .right, 1⟩, q7),
   (⟨1, 6, .up, 1⟩, q8),
   (⟨2, 2, .left, 1⟩, q9),
   (⟨2, 2, .up, 2⟩, q9),
   (⟨2, 4, .right, 1⟩, q10),
   (⟨2, 4, .up, 1⟩, q10),
   (⟨0, 7, .right, 1⟩, q11),
   (⟨2, 5, .right, 1⟩, q12),
   (⟨0, 0, .right, 2⟩, q13),
   (⟨0, 5, .down, 1⟩, q14),
   (⟨0, 5, .right, 2⟩, q14),
   (⟨1, 5, .up, 1⟩, q15),
   (⟨0, 2, .right, 2⟩, q16),
   (⟨0, 4, .left, 1⟩, q17),
   (⟨0, 1, .left, 1⟩, q18),
   (⟨0, 3, .right, 1⟩, q19),
   (⟨1, 4, .down, 1⟩, q20),
   (⟨1, 4, .right, 1⟩, q20),
   (⟨1, 1, .down, 1⟩, q21),
   (⟨1, 3, .left, 1⟩, q22),
   (⟨1, 2, .left, 1⟩, q23)]

theorem code22_impl : FImpl F22 code22 (fun k p => (k, p) ∈ tab22) :=
  tbl_impl (F := F22) (by decide +kernel) (by decide +kernel)

end Aheui


/- ════════ 6-9. 코드 4: 정당성 ════════ -/

/-!
  # 두 판의 rpaheui 에서 함께 옳은 코드 (9) — 22자 코드 4 의 정당성
  코드 3 과 같은 일을 같은 차례로 한다. 글자만 두 개 적다.
-/
namespace Aheui
open N22

variable {old : Bool} {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev R22 (old : Bool) (w : Int → Int) (p : N22) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun old F22 w p t c out

theorem stepC_br22 {v : Int} {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c) :
    stepC old w .br t c = some (decide (v ≠ 0), [], t.put t.r l, Op.count .br old c ((t.put t.r l).get t.r).length) := by
  unfold stepC
  have h1 : ¬ c < (AOp.br).op.need := by show ¬ c < 1; omega
  rw [if_neg h1, hg]
  have h2 : ¬ (v :: l).length < (AOp.br).op.need := by show ¬ l.length + 1 < 1; omega
  rw [if_neg h2]
  simp only [AOp.run, hg, put_r, AOp.op]

theorem brT22 {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : R22 old w q5 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : R22 old w q4 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br22 hg hc]; simp [hv]

theorem brF22 {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : R22 old w q6 (t.put t.r l) (Op.count .br old c ((t.put t.r l).get t.r).length) out) : R22 old w q4 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC old w .br t c = _
  rw [stepC_br22 hg hc]; simp

theorem back22 : ∀ (P A : List Int) (i : List Char),
    R22 old w q12 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    R22 old w q6 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; cases old <;> (tau; tau; exact h)
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    cases old <;> (tau; tau; exact h')

/-! ### 읽기 -/

theorem start22 {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : R22 old w q5 ⟨.S, [], [N], [], rest⟩ 1 out) : R22 old w q0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC old w .read ⟨.S, [], [], [], inp⟩ c
      = some (true, [], ⟨.S, [], [N], [], rest⟩, Op.count .readNum old c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  cases old <;>
  · tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau; tau
    exact brT22 hN rfl (show (1:Nat) ≤ 2 by decide) h

theorem read_one22 (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : R22 old w q4 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    R22 old w q5 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
  have hcmp : ∀ k, 2 ≤ k → stepC old w .cmp ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩, Op.count .cmp old k 2) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 3 < 2; omega)]
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  have hsub : ∀ k, 2 ≤ k → stepC old w .sub ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩, Op.count .sub old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  have hread : ∀ k, stepC old w .read ⟨.A, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.A, y :: acc, [((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum old k (y :: acc).length) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ acc.length < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  cases old <;>
  · tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    tau
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_read22 (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    R22 old w q12 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    R22 old w q5 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_one22 hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brF22 rfl (by decide) ?_
      have h' : R22 old w q12 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      cases old <;> (tau; tau; tau; tau; exact h')
    | cons z zs =>
      refine brT22 (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      have h' := ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)
      cases old <;> exact h'

/-! ### 고르기 -/

theorem stepC_cmp22 {x z : Int} {A P : List Int} {i : List Char} :
    stepC old w .cmp ⟨.S, A, [x, z], P, i⟩ 2
      = some (true, [], ⟨.S, A, [if x ≤ z then 1 else 0], P, i⟩, 1) := by
  cases old <;> rfl

theorem cmp_big22 {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : R22 old w q14 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    R22 old w q16 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp22 ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brF22 rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; exact h)

theorem cmp_small22 {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : R22 old w q16 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    R22 old w q16 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp22 ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) ?_
  refine brT22 (by decide) rfl (Nat.le_refl _) ?_
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; exact h)

theorem step22 {m b : Int} (hne : m ≠ b) {r P : List Int} {i : List Char}
    (h : R22 old w q14 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    R22 old w q14 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  have key : R22 old w q16 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out := by
    by_cases hab : m ≤ b
    · rw [if_pos hab, if_pos hab] at h
      exact cmp_small22 hab (cmp_big22 (by omega) h)
    · rw [if_neg hab, if_neg hab] at h
      exact cmp_big22 hab h
  cases old <;> (tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; exact key)

theorem step_perm22 (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

theorem scan22 : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, R22 old w q17 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        R22 old w q14 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl (by cases old <;> rfl) h
  | cons b r ih =>
    intro a P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hp := step_perm22 a b r
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h2, h3⟩ := ih (if a ≤ b then a else b) ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans hp)
    · intro x hx
      have ha := h2 _ List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hx
      · by_cases h : x ≤ b
        · rw [if_pos h] at ha; exact ha
        · rw [if_neg h] at ha; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · by_cases h : a ≤ x
          · rw [if_pos h] at ha; omega
          · rw [if_neg h] at ha; exact ha
        · exact h2 x (List.mem_cons_of_mem _ hx)
    · intro i out h
      exact step22 hne (h3 i out (by simpa using h))

/-! ### 출력과 전체 -/

theorem print22 (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : R22 old w q12 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    R22 old w q17 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := back22 P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC old w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add old k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  cases old <;>
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ F22 w q23 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loop22 (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    R22 old w q12 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    cases old <;> (tau; tau; tau; tau; tau; exact CRun.halt rfl rfl)
  | succ n ih =>
    intro L hl hn d i
    cases L with
    | nil => cases hl
    | cons a r =>
      obtain ⟨m, Q, hp, hm, hr⟩ := scan22 (old := old) (w := w) r a [d] hn
      have hlen : Q.length = n := by
        have := hp.length_eq
        simp only [List.length_cons] at this hl; omega
      have h1 := ih Q.reverse (by simpa using hlen)
        ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
      have h2 := hr i (showInt m ++ '\n' :: text (sort Q.reverse)) (print22 hw (by simpa using h1))
      rw [sort_min hp hm, text_cons]
      cases old <;> (tau; exact h2)

theorem code22_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    R22 old w q0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine start22 (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_read22 hw xs [] h1 h2 ?_
  have := main_loop22 (old := old) hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 4 도 두 판 모두에서 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code22_both (hw : Small w) {xs : List Int} (hv : Valid xs) (old : Bool) :
    ∃ n m', evalC old w (rows code22) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC code22_impl (code22_run (old := old) hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

theorem code22_solves (hw : Small w) : Solves w code22 := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := code22_both hw hv false
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem code22_length : code22.length = 24 ∧ hangulCount code22 = 22 ∧ code22.count '\n' = 2 := by decide +kernel

end Aheui


/- ════════ 6-10. 코드 5: 흐름도 ════════ -/

/-!
  # 한글 21자 코드 5: 흐름도
  쏘싀쌓포 / 봉 하망두 / 토뿌숳쟈몋 / 차쑨쏘 / 빼퍼 손불쎤
-/
namespace Aheui

def code21 : List Char :=
  ['쏘','싀','쌓','포','\n',
   '봉',' ','하','망','두','\n',
   '토','뿌','숳','쟈','몋','\n',
   '차','쑨','쏘','\n',
   '빼','퍼',' ','손','불','쎤']

inductive N21 where
  | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | p10 | p11 | p12 | p13 | p14 | p15 | p16 | p17 | p18 | p19 | p20 | p21 | p22
  deriving DecidableEq, Repr
open N21

def op21 : N21 → AOp
  | p0 => .mov .A
  | p1 => .dup
  | p2 => .read
  | p3 => .br
  | p4 => .mov .S
  | p5 => .mov .A
  | p6 => .swap
  | p7 => .dup
  | p8 => .sel .P
  | p9 => .mov .P
  | p10 => .dup
  | p11 => .sel .S
  | p12 => .sel .A
  | p13 => .swap
  | p14 => .sel .A
  | p15 => .mov .S
  | p16 => .cmp
  | p17 => .pnum
  | p18 => .sub
  | p19 => .add
  | p20 => .halt
  | p21 => .pchr
  | p22 => .push5

def nx21 : N21 → Bool → N21
  | p0, true => p1 | p0, false => p2
  | p1, true => p3 | p1, false => p3
  | p2, true => p0 | p2, false => p0
  | p3, true => p4 | p3, false => p5
  | p4, true => p6 | p4, false => p7
  | p5, true => p8 | p5, false => p9
  | p6, true => p10 | p6, false => p11
  | p7, true => p4 | p7, false => p12
  | p8, true => p5 | p8, false => p5
  | p9, true => p13 | p9, false => p14
  | p10, true => p15 | p10, false => p15
  | p11, true => p16 | p11, false => p16
  | p12, true => p7 | p12, false => p7
  | p13, true => p11 | p13, false => p17
  | p14, true => p9 | p14, false => p9
  | p15, true => p11 | p15, false => p11
  | p16, true => p18 | p16, false => p7
  | p17, true => p19 | p17, false => p20
  | p18, true => p2 | p18, false => p3
  | p19, true => p21 | p19, false => p22
  | p20, true => p20 | p20, false => p20
  | p21, true => p8 | p21, false => p8
  | p22, true => p19 | p22, false => p19

def lv21 : N21 → Bool → Bool
  | p0, true => true | p0, false => true
  | p1, true => true | p1, false => false
  | p2, true => true | p2, false => false
  | p3, true => true | p3, false => true
  | p4, true => true | p4, false => true
  | p5, true => true | p5, false => true
  | p6, true => true | p6, false => true
  | p7, true => true | p7, false => true
  | p8, true => true | p8, false => false
  | p9, true => true | p9, false => true
  | p10, true => true | p10, false => false
  | p11, true => true | p11, false => false
  | p12, true => true | p12, false => false
  | p13, true => true | p13, false => true
  | p14, true => true | p14, false => false
  | p15, true => true | p15, false => false
  | p16, true => true | p16, false => true
  | p17, true => true | p17, false => true
  | p18, true => true | p18, false => true
  | p19, true => true | p19, false => true
  | p20, true => false | p20, false => false
  | p21, true => true | p21, false => false
  | p22, true => true | p22, false => false

def F21 : Flow := ⟨N21, p0, op21, nx21, lv21⟩
instance : DecidableEq F21.N := inferInstanceAs (DecidableEq N21)

def tab21 : List (Ctl × N21) :=
  [(⟨0, 0, .down, 1⟩, p0),
   (⟨0, 0, .up, 1⟩, p0),
   (⟨4, 0, .up, 1⟩, p1),
   (⟨1, 0, .down, 1⟩, p2),
   (⟨1, 0, .up, 1⟩, p2),
   (⟨3, 0, .up, 1⟩, p3),
   (⟨3, 0, .down, 1⟩, p3),
   (⟨3, 1, .right, 1⟩, p4),
   (⟨3, 1, .down, 1⟩, p4),
   (⟨3, 2, .left, 1⟩, p5),
   (⟨3, 2, .down, 1⟩, p5),
   (⟨4, 1, .down, 1⟩, p6),
   (⟨2, 1, .up, 1⟩, p7),
   (⟨2, 1, .down, 1⟩, p7),
   (⟨2, 1, .left, 2⟩, p7),
   (⟨2, 2, .up, 1⟩, p8),
   (⟨2, 2, .left, 2⟩, p8),
   (⟨0, 2, .down, 1⟩, p9),
   (⟨0, 2, .right, 1⟩, p9),
   (⟨4, 0, .left, 1⟩, p10),
   (⟨4, 3, .right, 1⟩, p11),
   (⟨4, 3, .up, 1⟩, p11),
   (⟨4, 3, .left, 2⟩, p11),
   (⟨0, 1, .up, 1⟩, p12),
   (⟨0, 3, .right, 1⟩, p13),
   (⟨0, 1, .left, 1⟩, p14),
   (⟨4, 5, .left, 1⟩, p15),
   (⟨2, 3, .up, 1⟩, p16),
   (⟨1, 3, .down, 1⟩, p17),
   (⟨2, 0, .right, 2⟩, p18),
   (⟨1, 4, .right, 1⟩, p19),
   (⟨1, 4, .down, 1⟩, p19),
   (⟨1, 2, .left, 1⟩, p20),
   (⟨2, 4, .down, 1⟩, p21),
   (⟨4, 4, .up, 1⟩, p22)]

theorem code21_impl : FImpl F21 code21 (fun k p => (k, p) ∈ tab21) :=
  tbl_impl (F := F21) (by decide +kernel) (by decide +kernel)

end Aheui


/- ════════ 6-11. 코드 5: 정당성 ════════ -/

/-!
  # 한글 21자 코드 5: 정당성
  코드 3, 4 와 같은 비교를 같은 차례로 한다. 명세대로 세는 기계에서만 옳다.
-/
namespace Aheui
open N21

variable {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev R21 (w : Int → Int) (p : N21) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun false F21 w p t c out

theorem stepC_br21 {v : Int} {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c) :
    stepC false w .br t c = some (decide (v ≠ 0), [], t.put t.r l, Op.count .br false c ((t.put t.r l).get t.r).length) := by
  unfold stepC
  have h1 : ¬ c < (AOp.br).op.need := by show ¬ c < 1; omega
  rw [if_neg h1, hg]
  have h2 : ¬ (v :: l).length < (AOp.br).op.need := by show ¬ l.length + 1 < 1; omega
  rw [if_neg h2]
  simp only [AOp.run, hg, put_r, AOp.op]

theorem brT21 {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : R21 w p4 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : R21 w p3 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp [hv]

theorem brF21 {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : R21 w p5 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : R21 w p3 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp

theorem back21 : ∀ (P A : List Int) (i : List Char),
    R21 w p9 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    R21 w p5 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; tau; tau; tau; exact h
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    tau; tau; exact h'

/-! ### 읽기 -/

theorem start21 {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : R21 w p16 ⟨.S, [], [N], [], rest⟩ 1 out) : R21 w p0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC false w .read ⟨.A, [], [], [], inp⟩ c
      = some (true, [], ⟨.A, [N], [], [], rest⟩, Op.count .readNum false c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  · tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau; tau
    refine brT21 hN rfl (show (1:Nat) ≤ 2 by decide) ?_
    tau; tau; tau; exact h

theorem read_one21 (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : R21 w p3 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    R21 w p16 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
  have hcmp : ∀ k, 2 ≤ k → stepC false w .cmp ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩, Op.count .cmp false k 2) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 3 < 2; omega)]
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  have hsub : ∀ k, 2 ≤ k → stepC false w .sub ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩, Op.count .sub false k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  have hread : ∀ k, stepC false w .read ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [y, ((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum false k 2) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ 1 < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  · tau; tau; tau; tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_read21 (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    R21 w p9 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    R21 w p16 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_one21 hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brF21 rfl (by decide) ?_
      have h' : R21 w p9 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      tau; tau; tau; tau; tau; exact h'
    | cons z zs =>
      refine brT21 (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      have h' := ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)
      tau; tau; tau; exact h'

/-! ### 고르기 -/

theorem stepC_cmp21 {x z : Int} {A P : List Int} {i : List Char} :
    stepC false w .cmp ⟨.S, A, [x, z], P, i⟩ 2
      = some (true, [], ⟨.S, A, [if x ≤ z then 1 else 0], P, i⟩, 1) := by
  rfl

theorem cmp_big21 {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : R21 w p13 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    R21 w p16 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl rfl ?_
  refine brF21 rfl (Nat.le_refl _) ?_
  tau; tau; tau; tau; exact h

theorem cmp_small21 {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : R21 w p16 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    R21 w p16 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl rfl ?_
  refine brT21 (by decide) rfl (Nat.le_refl _) ?_
  tau; tau; tau; tau; tau; tau; tau; tau; tau; exact h

theorem step21 {m b : Int} (hne : m ≠ b) {r P : List Int} {i : List Char}
    (h : R21 w p13 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    R21 w p13 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  have key : R21 w p16 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out := by
    by_cases hab : m ≤ b
    · rw [if_pos hab, if_pos hab] at h
      exact cmp_small21 hab (cmp_big21 (by omega) h)
    · rw [if_neg hab, if_neg hab] at h
      exact cmp_big21 hab h
  tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; tau; exact key

theorem step_perm21 (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

theorem scan21 : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, R21 w p17 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        R21 w p13 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl rfl h
  | cons b r ih =>
    intro a P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hp := step_perm21 a b r
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h2, h3⟩ := ih (if a ≤ b then a else b) ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans hp)
    · intro x hx
      have ha := h2 _ List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hx
      · by_cases h : x ≤ b
        · rw [if_pos h] at ha; exact ha
        · rw [if_neg h] at ha; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · by_cases h : a ≤ x
          · rw [if_pos h] at ha; omega
          · rw [if_neg h] at ha; exact ha
        · exact h2 x (List.mem_cons_of_mem _ hx)
    · intro i out h
      exact step21 hne (h3 i out (by simpa using h))

/-! ### 출력과 전체 -/

theorem print21 (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : R21 w p9 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    R21 w p17 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := back21 P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC false w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add false k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ F21 w p21 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loop21 (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    R21 w p9 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    tau; tau; tau; exact CRun.halt rfl rfl
  | succ n ih =>
    intro L hl hn d i
    cases L with
    | nil => cases hl
    | cons a r =>
      obtain ⟨m, Q, hp, hm, hr⟩ := scan21 (w := w) r a [d] hn
      have hlen : Q.length = n := by
        have := hp.length_eq
        simp only [List.length_cons] at this hl; omega
      have h1 := ih Q.reverse (by simpa using hlen)
        ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
      have h2 := hr i (showInt m ++ '\n' :: text (sort Q.reverse)) (print21 hw (by simpa using h1))
      rw [sort_min hp hm, text_cons]
      tau; exact h2

theorem code21_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    R21 w p0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine start21 (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_read21 hw xs [] h1 h2 ?_
  have := main_loop21 hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 5 는 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code21_exit (hw : Small w) {xs : List Int} (hv : Valid xs) :
    ∃ n m', evalC false w (rows code21) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC code21_impl (code21_run hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

theorem code21_solves (hw : Small w) : Solves w code21 := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := code21_exit hw hv
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem code21_length : hangulCount code21 = 21 ∧ code21.count '\n' = 4 ∧ code21.length = 27 := by decide +kernel

end Aheui


/- ════════ 6-12. 코드 6: 흐름도 ════════ -/

/-!
  # 한글 21자 코드 6: 흐름도
  손 뺘뼈프셔쌘 / (빈 줄) / 하뭏더벌명 / 셔샿 쎠쓯 / 자텨 추싸뼈뱅
-/
namespace Aheui

def code21b : List Char :=
  ['손',' ','뺘','뼈','프','셔','쌘','\n',
   '\n',
   '하','뭏','더','벌','명','\n',
   '셔','샿',' ','쎠','쓯','\n',
   '자','텨',' ','추','싸','뼈','뱅']

inductive N21b where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24
  deriving DecidableEq, Repr
open N21b

def op21b : N21b → AOp
  | q0 => .sel .S
  | q1 => .cmp
  | q2 => .sub
  | q3 => .read
  | q4 => .read
  | q5 => .br
  | q6 => .dup
  | q7 => .mov .A
  | q8 => .dup
  | q9 => .mov .A
  | q10 => .mov .S
  | q11 => .sel .A
  | q12 => .sel .P
  | q13 => .sel .A
  | q14 => .swap
  | q15 => .mov .P
  | q16 => .dup
  | q17 => .swap
  | q18 => .swap
  | q19 => .pnum
  | q20 => .mov .S
  | q21 => .add
  | q22 => .halt
  | q23 => .pchr
  | q24 => .push5

def nx21b : N21b → Bool → N21b
  | q0, true => q1 | q0, false => q1
  | q1, true => q2 | q1, false => q3
  | q2, true => q4 | q2, false => q5
  | q3, true => q6 | q3, false => q6
  | q4, true => q7 | q4, false => q7
  | q5, true => q8 | q5, false => q9
  | q6, true => q5 | q6, false => q5
  | q7, true => q6 | q7, false => q6
  | q8, true => q10 | q8, false => q11
  | q9, true => q12 | q9, false => q13
  | q10, true => q14 | q10, false => q14
  | q11, true => q8 | q11, false => q8
  | q12, true => q9 | q12, false => q9
  | q13, true => q15 | q13, false => q15
  | q14, true => q16 | q14, false => q16
  | q15, true => q17 | q15, false => q17
  | q16, true => q18 | q16, false => q18
  | q17, true => q7 | q17, false => q19
  | q18, true => q20 | q18, false => q20
  | q19, true => q21 | q19, false => q22
  | q20, true => q0 | q20, false => q0
  | q21, true => q23 | q21, false => q24
  | q22, true => q22 | q22, false => q22
  | q23, true => q12 | q23, false => q12
  | q24, true => q21 | q24, false => q21

def lv21b : N21b → Bool → Bool
  | q0, true => true | q0, false => false
  | q1, true => true | q1, false => true
  | q2, true => true | q2, false => true
  | q3, true => true | q3, false => false
  | q4, true => true | q4, false => false
  | q5, true => true | q5, false => true
  | q6, true => true | q6, false => false
  | q7, true => true | q7, false => false
  | q8, true => true | q8, false => true
  | q9, true => true | q9, false => true
  | q10, true => true | q10, false => false
  | q11, true => true | q11, false => false
  | q12, true => true | q12, false => false
  | q13, true => true | q13, false => false
  | q14, true => true | q14, false => false
  | q15, true => true | q15, false => false
  | q16, true => true | q16, false => false
  | q17, true => true | q17, false => true
  | q18, true => true | q18, false => false
  | q19, true => true | q19, false => true
  | q20, true => true | q20, false => false
  | q21, true => true | q21, false => true
  | q22, true => false | q22, false => false
  | q23, true => true | q23, false => false
  | q24, true => true | q24, false => false

def F21b : Flow := ⟨N21b, q0, op21b, nx21b, lv21b⟩
instance : DecidableEq F21b.N := inferInstanceAs (DecidableEq N21b)

def tab21b : List (Ctl × N21b) :=
  [(⟨0, 0, .down, 1⟩, q0),
   (⟨0, 0, .right, 2⟩, q0),
   (⟨4, 0, .up, 1⟩, q1),
   (⟨4, 1, .right, 1⟩, q2),
   (⟨4, 6, .left, 1⟩, q3),
   (⟨4, 6, .left, 2⟩, q4),
   (⟨4, 3, .right, 2⟩, q5),
   (⟨4, 3, .left, 2⟩, q5),
   (⟨4, 5, .left, 1⟩, q6),
   (⟨4, 5, .right, 1⟩, q6),
   (⟨4, 4, .left, 2⟩, q7),
   (⟨4, 4, .up, 2⟩, q7),
   (⟨0, 3, .down, 1⟩, q8),
   (⟨0, 3, .left, 2⟩, q8),
   (⟨3, 3, .up, 1⟩, q9),
   (⟨3, 3, .right, 2⟩, q9),
   (⟨0, 6, .left, 2⟩, q10),
   (⟨0, 5, .right, 2⟩, q11),
   (⟨3, 1, .left, 2⟩, q12),
   (⟨3, 1, .down, 1⟩, q12),
   (⟨3, 0, .right, 2⟩, q13),
   (⟨0, 4, .left, 2⟩, q14),
   (⟨3, 4, .left, 2⟩, q15),
   (⟨0, 2, .left, 2⟩, q16),
   (⟨0, 4, .down, 2⟩, q17),
   (⟨0, 4, .right, 2⟩, q18),
   (⟨2, 4, .down, 2⟩, q19),
   (⟨0, 6, .right, 2⟩, q20),
   (⟨2, 2, .left, 2⟩, q21),
   (⟨2, 2, .left, 1⟩, q21),
   (⟨2, 0, .right, 2⟩, q22),
   (⟨2, 1, .left, 1⟩, q23),
   (⟨2, 3, .right, 1⟩, q24)]

theorem code21b_impl : FImpl F21b code21b (fun k p => (k, p) ∈ tab21b) :=
  tbl_impl (F := F21b) (by decide +kernel) (by decide +kernel)

end Aheui


/- ════════ 6-13. 코드 6: 정당성 ════════ -/

/-!
  # 한글 21자 코드 6: 정당성
  코드 2 와 같은 비교를 같은 차례로 한다. 백준 판의 -O2 에서도 시험을 통과했지만, 이 증명은 명세대로 세는 기계에서만 한 것이다.
-/
namespace Aheui
open N21b

variable {w : Int → Int} {out : List Char}

local macro "tau" : tactic => `(tactic| refine CRun.tau rfl rfl ?_)

abbrev RH (w : Int → Int) (p : N21b) (t : St) (c : Nat) (out : List Char) : Prop :=
  CRun false F21b w p t c out

theorem brTH {v : Int} (hv : v ≠ 0) {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = v :: l) (hc : 1 ≤ c)
    (h : RH w q8 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : RH w q5 t c out := by
  refine CRun.tau (f := true) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp [hv]

theorem brFH {t : St} {c : Nat} {l : List Int} (hg : t.get t.r = 0 :: l) (hc : 1 ≤ c)
    (h : RH w q9 (t.put t.r l) (Op.count .br false c ((t.put t.r l).get t.r).length) out) : RH w q5 t c out := by
  refine CRun.tau (f := false) rfl ?_ h
  show stepC false w .br t c = _
  rw [stepC_br21 hg hc]; simp

theorem backH : ∀ (P A : List Int) (i : List Char),
    RH w q15 ⟨.A, P.reverse ++ A, [], [], i⟩ (P.reverse ++ A).length out →
    RH w q9 ⟨.P, A, [], P, i⟩ P.length out := by
  intro P
  induction P with
  | nil => intro A i h; tau; tau; exact h
  | cons x P ih =>
    intro A i h
    have h' := ih (x :: A) i (by simpa using h)
    tau; tau; exact h'

/-! ### 읽기 -/

theorem startH {inp rest : List Char} {N : Int} (hp : parseNum inp = some (N, rest)) (hN : N ≠ 0)
    (h : RH w q8 ⟨.S, [], [N], [], rest⟩ 1 out) : RH w q0 ⟨.A, [], [], [], inp⟩ 0 out := by
  have hr : ∀ c, stepC false w .read ⟨.S, [], [], [], inp⟩ c
      = some (true, [], ⟨.S, [], [N], [], rest⟩, Op.count .readNum false c 1) := by
    intro c; unfold stepC
    rw [if_neg (by show ¬ c < 0; omega), if_neg (by show ¬ 0 < 0; omega)]
    simp only [AOp.run, hp]; rfl
  · tau; tau
    refine CRun.tau (f := true) rfl (hr _) ?_
    tau
    exact brTH hN rfl (show (1:Nat) ≤ 2 by decide) h

theorem read_oneH (hw : Small w) {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 1000) {y : Int} {ys acc : List Int}
    (h : RH w q5 ⟨.S, y :: acc, [((c - 1 : Nat) : Int), ((c - 1 : Nat) : Int)], [], text ys⟩ 2 out) :
    RH w q8 ⟨.S, acc, [(c : Int)], [], text (y :: ys)⟩ 1 out := by
  have hcmp : ∀ k, 2 ≤ k → stepC false w .cmp ⟨.S, acc, [(c : Int), (c : Int), (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩, Op.count .cmp false k 2) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 3 < 2; omega)]
    simp only [AOp.run, St.get, if_pos (Int.le_refl _)]; rfl
  have hsub : ∀ k, 2 ≤ k → stepC false w .sub ⟨.S, acc, [1, (c : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩, Op.count .sub false k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    have e : w ((c : Int) - 1) = ((c - 1 : Nat) : Int) := by
      rw [hw _ (by omega) (by omega)]; omega
    simp only [AOp.run, St.get, e]; rfl
  have hread : ∀ k, stepC false w .read ⟨.S, acc, [((c - 1 : Nat) : Int)], [], text (y :: ys)⟩ k
      = some (true, [], ⟨.S, acc, [y, ((c - 1 : Nat) : Int)], [], text ys⟩, Op.count .readNum false k 2) := by
    intro k; unfold stepC
    rw [if_neg (by show ¬ k < 0; omega), if_neg (by show ¬ 1 < 0; omega)]
    simp only [AOp.run, text_cons, parseNum_show]; rfl
  · tau; tau; tau; tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hcmp _ (show (2:Nat) ≤ 3 by decide)) ?_
    refine CRun.tau (f := true) rfl (hsub _ (show (2:Nat) ≤ 2 by decide)) ?_
    refine CRun.tau (f := true) rfl (hread _) ?_
    tau; tau
    exact h

theorem phase_readH (hw : Small w) : ∀ (ys acc : List Int), 1 ≤ ys.length → ys.length ≤ 1000 →
    RH w q15 ⟨.A, 0 :: (ys.reverse ++ acc), [], [], []⟩ (0 :: (ys.reverse ++ acc)).length out →
    RH w q8 ⟨.S, acc, [(ys.length : Int)], [], text ys⟩ 1 out := by
  intro ys
  induction ys with
  | nil => intro acc h; exact absurd h (by simp)
  | cons y ys ih =>
    intro acc h1 h2 h
    refine read_oneH hw h1 h2 ?_
    have e : (y :: ys).length - 1 = ys.length := rfl
    rw [e]
    cases ys with
    | nil =>
      refine brFH rfl (by decide) ?_
      have h' : RH w q15 ⟨.A, 0 :: y :: acc, [], [], []⟩ (0 :: y :: acc).length out := by simpa using h
      tau; tau; tau; tau; exact h'
    | cons z zs =>
      refine brTH (by simp only [List.length_cons]; omega) rfl (by decide) ?_
      exact ih (y :: acc) (by simp) (by simp only [List.length_cons] at h2 ⊢; omega) (by simpa using h)

/-! ### 두 수의 비교 -/

/-- 맨 위가 더 크면 통로로 보낸다. -/
theorem cmp_bigH {x y : Int} (h1 : ¬ x ≤ y) {r P : List Int} {i : List Char}
    (h : RH w q17 ⟨.A, y :: r, [], x :: P, i⟩ (y :: r).length out) :
    RH w q1 ⟨.S, x :: y :: r, [x, y], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_neg h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [0], P, i⟩) (c' := 1) rfl rfl ?_
  refine brFH rfl (Nat.le_refl _) ?_
  tau; tau; tau; exact h

/-- 맨 위가 더 작거나 같으면 두 수를 뒤집어 다시 비교한다. -/
theorem cmp_smallH {x y z : Int} (h1 : x ≤ z) {r P : List Int} {i : List Char}
    (h : RH w q1 ⟨.S, y :: x :: r, [y, x], P, i⟩ 2 out) :
    RH w q1 ⟨.S, x :: y :: r, [x, z], P, i⟩ 2 out := by
  refine CRun.tau (f := true) rfl stepC_cmp21 ?_
  rw [if_pos h1]
  refine CRun.tau (f := false) (t' := ⟨.S, x :: y :: r, [1], P, i⟩) (c' := 1) rfl rfl ?_
  refine brTH (by decide) rfl (Nat.le_refl _) ?_
  tau; tau; tau; tau; tau; tau; tau; tau; tau; exact h

/-- 새 수 b (≠ 0) 를 지금까지의 최솟값 m 과 견주기 시작한다. -/
theorem enterH {m b : Int} (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RH w q1 ⟨.S, m :: b :: r, [m, b], P, i⟩ 2 out) :
    RH w q17 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  tau; tau; tau
  refine brTH hb rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
  tau; tau; tau; tau; tau; tau; tau
  exact h

/-- 새 수가 0 이면 통로의 수를 모두 되돌리고 처음부터 다시 고른다. -/
theorem restartH {m : Int} {r P : List Int} {i : List Char}
    (h : RH w q15 ⟨.A, P.reverse ++ 0 :: m :: r, [], [], i⟩ (P.reverse ++ 0 :: m :: r).length out) :
    RH w q17 ⟨.A, m :: 0 :: r, [], P, i⟩ (m :: 0 :: r).length out := by
  have h' := backH P (0 :: m :: r) i h
  tau; tau; tau
  refine brFH rfl (show (1:Nat) ≤ r.length + 3 by omega) ?_
  tau; tau; exact h'

theorem stepH {m b : Int} (hne : m ≠ b) (hb : b ≠ 0) {r P : List Int} {i : List Char}
    (h : RH w q17 ⟨.A, (if m ≤ b then m else b) :: r, [], (if m ≤ b then b else m) :: P, i⟩
      ((if m ≤ b then m else b) :: r).length out) :
    RH w q17 ⟨.A, m :: b :: r, [], P, i⟩ (m :: b :: r).length out := by
  refine enterH hb ?_
  by_cases hab : m ≤ b
  · rw [if_pos hab, if_pos hab] at h
    exact cmp_smallH hab (cmp_bigH (by omega) h)
  · rw [if_neg hab, if_neg hab] at h
    exact cmp_bigH hab h

/-- 한 걸음에서 남는 수와 통로로 가는 수 -/
theorem step_permH (m b : Int) (r : List Int) :
    ((if m ≤ b then b else m) :: (if m ≤ b then m else b) :: r).Perm (m :: b :: r) := by
  by_cases h : m ≤ b
  · rw [if_pos h, if_pos h]; exact List.Perm.swap _ _ _
  · rw [if_neg h, if_neg h]

/-- 남은 수에 0 이 없으면 최솟값을 끝까지 고른다. -/
theorem scanH : ∀ (r : List Int) (a : Int) (P : List Int), (a :: r).Nodup → (0 : Int) ∉ r →
    ∃ m Q, (m :: Q).Perm (a :: r) ∧ (∀ x ∈ a :: r, m ≤ x) ∧
      ∀ i out, RH w q19 ⟨.A, [m], [], Q ++ P, i⟩ 1 out →
        RH w q17 ⟨.A, a :: r, [], P, i⟩ (a :: r).length out := by
  intro r
  induction r with
  | nil =>
    intro a P _ _
    refine ⟨a, [], List.Perm.refl _, by simp, ?_⟩
    intro i out h
    refine CRun.tau (f := false) (t' := ⟨.A, [a], [], P, i⟩) (c' := 1) rfl rfl h
  | cons b r ih =>
    intro a P hn h0
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => h0 (by simp [e])
    have hp := step_permH a b r
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h2, h3⟩ := ih (if a ≤ b then a else b) ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2 (fun h => h0 (List.mem_cons_of_mem _ h))
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans hp)
    · intro x hx
      have ha := h2 _ List.mem_cons_self
      rcases List.mem_cons.1 hx with rfl | hx
      · by_cases h : x ≤ b
        · rw [if_pos h] at ha; exact ha
        · rw [if_neg h] at ha; omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · by_cases h : a ≤ x
          · rw [if_pos h] at ha; omega
          · rw [if_neg h] at ha; exact ha
        · exact h2 x (List.mem_cons_of_mem _ hx)
    · intro i out h
      exact stepH hne hb (h3 i out (by simpa using h))

/-- 0 을 만날 때까지 고르고, 0 을 만나면 처음부터 다시 시작한다. -/
theorem scanZH : ∀ (r1 : List Int) (a : Int) (r2 P : List Int), (a :: (r1 ++ 0 :: r2)).Nodup →
    ∃ m Q, (m :: Q).Perm (a :: r1) ∧
      ∀ i out, RH w q15 ⟨.A, (Q ++ P).reverse ++ 0 :: m :: r2, [], [], i⟩
          ((Q ++ P).reverse ++ 0 :: m :: r2).length out →
        RH w q17 ⟨.A, a :: (r1 ++ 0 :: r2), [], P, i⟩ (a :: (r1 ++ 0 :: r2)).length out := by
  intro r1
  induction r1 with
  | nil =>
    intro a r2 P _
    exact ⟨a, [], List.Perm.refl _, fun i out h => restartH h⟩
  | cons b r1 ih =>
    intro a r2 P hn
    have hne : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    have hb : b ≠ 0 := fun e => (List.nodup_cons.1 (List.nodup_cons.1 hn).2).1 (by simp [e])
    have hp := step_permH a b (r1 ++ 0 :: r2)
    have hn' := (hp.nodup_iff.2 hn)
    obtain ⟨m, Q, h1, h3⟩ := ih (if a ≤ b then a else b) r2 ((if a ≤ b then b else a) :: P)
      (List.nodup_cons.1 hn').2
    refine ⟨m, Q ++ [if a ≤ b then b else a], ?_, ?_⟩
    · have e : (m :: (Q ++ [if a ≤ b then b else a])).Perm ((if a ≤ b then b else a) :: (m :: Q)) := by
        have := List.perm_append_comm (l₁ := m :: Q) (l₂ := [if a ≤ b then b else a])
        simpa using this
      exact e.trans ((List.Perm.cons _ h1).trans (step_permH a b r1))
    · intro i out h
      exact stepH hne hb (h3 i out (by simpa using h))

/-- 0 이 k 번째에 있을 때의 한 바퀴. 다시 시작할 때마다 0 이 한 칸 앞으로 온다. -/
theorem passZH : ∀ (k : Nat) (pre post : List Int) (d : Int), pre.length = k → (pre ++ 0 :: post).Nodup →
    ∃ m Q, (m :: Q).Perm (pre ++ 0 :: post) ∧ (∀ x ∈ pre ++ 0 :: post, m ≤ x) ∧
      ∀ i out, RH w q19 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RH w q15 ⟨.A, d :: (pre ++ 0 :: post), [], [], i⟩ (d :: (pre ++ 0 :: post)).length out := by
  intro k
  induction k with
  | zero =>
    intro pre post d hk hn
    have : pre = [] := List.length_eq_zero_iff.1 hk
    subst this
    obtain ⟨m, Q, h1, h2, h3⟩ := scanH (w := w) post 0 [d] hn (List.nodup_cons.1 hn).1
    refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
    have h' := h3 i out h
    tau; exact h'
  | succ k ih =>
    intro pre post d hk hn
    cases pre with
    | nil => cases hk
    | cons a r1 =>
      obtain ⟨m0, Q0, h1, h3⟩ := scanZH (w := w) r1 a post [d] hn
      have hl : Q0.length = k := by
        have := h1.length_eq
        simp only [List.length_cons] at this hk; omega
      have hp : (Q0.reverse ++ 0 :: m0 :: post).Perm ((a :: r1) ++ 0 :: post) := by
        have e1 : (Q0.reverse ++ 0 :: m0 :: post).Perm (Q0 ++ 0 :: m0 :: post) :=
          (List.reverse_perm Q0).append_right _
        have e2 : (Q0 ++ 0 :: m0 :: post).Perm (m0 :: (Q0 ++ 0 :: post)) := by
          have : (Q0 ++ 0 :: m0 :: post).Perm (Q0 ++ m0 :: 0 :: post) :=
            List.Perm.append_left _ (List.Perm.swap _ _ _)
          exact this.trans List.perm_middle
        exact e1.trans (e2.trans (h1.append_right (0 :: post)))
      obtain ⟨m, Q, g1, g2, g3⟩ := ih Q0.reverse (m0 :: post) d (by simpa using hl) (hp.nodup_iff.2 hn)
      refine ⟨m, Q, g1.trans hp, fun x hx => g2 x (hp.mem_iff.2 hx), fun i out h => ?_⟩
      have h' := h3 i out (by simpa using g3 i out h)
      tau; exact h'

theorem passH (L : List Int) (hL : L ≠ []) (d : Int) (hn : L.Nodup) :
    ∃ m Q, (m :: Q).Perm L ∧ (∀ x ∈ L, m ≤ x) ∧
      ∀ i out, RH w q19 ⟨.A, [m], [], Q ++ [d], i⟩ 1 out →
        RH w q15 ⟨.A, d :: L, [], [], i⟩ (d :: L).length out := by
  by_cases h0 : (0 : Int) ∈ L
  · obtain ⟨pre, post, rfl⟩ := List.append_of_mem h0
    exact passZH _ pre post d rfl hn
  · cases L with
    | nil => exact absurd rfl hL
    | cons a r =>
      obtain ⟨m, Q, h1, h2, h3⟩ := scanH (w := w) r a [d] hn
        (fun h => h0 (List.mem_cons_of_mem _ h))
      refine ⟨m, Q, h1, h2, fun i out h => ?_⟩
      have h' := h3 i out h
      tau; exact h'

/-! ### 출력과 전체 -/

theorem printH (hw : Small w) {m : Int} {P : List Int} {i : List Char}
    (h : RH w q15 ⟨.A, P.reverse, [], [], i⟩ P.reverse.length out) :
    RH w q19 ⟨.A, [m], [], P, i⟩ 1 (showInt m ++ '\n' :: out) := by
  have h' := backH P [] i (by simpa using h)
  have hadd : ∀ k, 2 ≤ k → stepC false w .add ⟨.A, [5, 5], [], P, i⟩ k
      = some (true, [], ⟨.A, [10], [], P, i⟩, Op.count .add false k 1) := by
    intro k hk; unfold stepC
    rw [if_neg (by show ¬ k < 2; omega), if_neg (by show ¬ 2 < 2; omega)]
    simp only [AOp.run, St.get]
    rw [show w (5 + 5) = 10 from hw 10 (by omega) (by omega)]; rfl
  · refine CRun.emit (f := true) (o := showInt m) rfl rfl ?_
    tau; tau; tau; tau
    refine CRun.tau (f := true) rfl (hadd _ (show (2:Nat) ≤ 2 by decide)) ?_
    show CRun _ F21b w q23 _ _ (['\n'] ++ out)
    refine CRun.emit (f := true) (o := ['\n']) rfl rfl ?_
    tau
    exact h'

theorem main_loopH (hw : Small w) : ∀ (n : Nat) (L : List Int), L.length = n → L.Nodup → ∀ d i,
    RH w q15 ⟨.A, d :: L, [], [], i⟩ (d :: L).length (text (sort L)) := by
  intro n
  induction n with
  | zero =>
    intro L hl _ d i
    have : L = [] := List.length_eq_zero_iff.1 hl
    subst this
    tau; tau; tau; exact CRun.halt rfl rfl
  | succ n ih =>
    intro L hl hn d i
    have hL : L ≠ [] := by intro e; subst e; cases hl
    obtain ⟨m, Q, hp, hm, hr⟩ := passH (w := w) L hL d hn
    refine hr i _ ?_
    rw [sort_min hp hm, text_cons]
    refine printH hw ?_
    have hlen : Q.length = n := by
      have := hp.length_eq
      simp only [List.length_cons] at this; omega
    have := ih Q.reverse (by simpa using hlen) ((List.reverse_perm Q).nodup_iff.2 (List.nodup_cons.1 (hp.nodup_iff.2 hn)).2) d i
    simpa using this

theorem code21b_run (hw : Small w) (xs : List Int) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 1000) (hn : xs.Nodup) :
    RH w q0 ⟨.A, [], [], [], inputText xs⟩ 0 (text (sort xs)) := by
  refine startH (N := (xs.length : Int)) (rest := text xs) (parseNum_show (xs.length : Int) (text xs)) (by omega) ?_
  refine phase_readH hw xs [] h1 h2 ?_
  have := main_loopH hw _ (xs.reverse ++ []) rfl (by simpa using (List.reverse_perm xs).nodup_iff.2 hn) 0 []
  rwa [sort_perm (l := xs.reverse ++ []) (l' := xs) (by simp)] at this

/-- 코드 6 은 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code21b_exit (hw : Small w) {xs : List Int} (hv : Valid xs) :
    ∃ n m', evalC false w (rows code21b) n start (mem0 xs) 0 = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_evalC code21b_impl (code21b_run hw xs h1 h2 hn) (fun _ => rfl) start 0 (by decide +kernel)

theorem code21b_solves (hw : Small w) : Solves w code21b := by
  intro xs hv
  obtain ⟨n, m', h, _⟩ := code21b_exit hw hv
  refine ⟨n, _, ?_, Or.inl rfl⟩
  rw [← evalM_eval, ← evalC_false]
  have : ((mem0 xs).sto (mem0 xs).sel).length = 0 := rfl
  rw [this, h]; rfl

theorem code21b_length : hangulCount code21b = 21 ∧ code21b.count '\n' = 4 ∧ code21b.length = 28 := by decide +kernel

end Aheui


/- ════════ 각 정리가 쓰는 공리 ════════ -/
#print axioms Aheui.lower6
#print axioms Aheui.lower7
#print axioms Aheui.lower8
#print axioms Aheui.code23_solves
#print axioms Aheui.code23_exit
#print axioms Aheui.codeB_both
#print axioms Aheui.codeB_solves
#print axioms Aheui.codeC_both
#print axioms Aheui.codeC_solves
#print axioms Aheui.code22_both
#print axioms Aheui.code22_solves
#print axioms Aheui.code21_exit
#print axioms Aheui.code21_solves
#print axioms Aheui.code21b_exit
#print axioms Aheui.code21b_solves
#print axioms Aheui.flow_exact
#print axioms Aheui.kinds_exact6
#print axioms Aheui.kinds_exact7
