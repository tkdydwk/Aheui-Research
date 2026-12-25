import C1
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
