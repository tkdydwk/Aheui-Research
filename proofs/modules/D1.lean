import C5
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
