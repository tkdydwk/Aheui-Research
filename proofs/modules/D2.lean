import D1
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
