import StackD
/-! # 정리 S (5): 실행을 나누기 -/
namespace Aheui
variable {w : Int → Int} {g : List (List Char)}

/-! ### 입력의 뒷부분을 바꾸어도 앞부분을 읽는 동안은 똑같이 움직인다 -/

theorem step_in {q l i o c'} (h : sstep w g ⟨q, l, i⟩ = .ok o c') :
    (c'.i = i ∧ ∀ i2, sstep w g ⟨q, l, i2⟩ = .ok o ⟨c'.q, c'.l, i2⟩) ∨
    (∃ r v, (r = parseNum ∨ r = rchr) ∧ r i = some (v, c'.i) ∧ fetch g q.k ≠ .nop ∧
      ∀ i2 i3, r i2 = some (v, i3) → sstep w g ⟨q, l, i2⟩ = .ok o ⟨c'.q, c'.l, i3⟩) := by
  have hk := kind h
  cases hk with
  | read r v hr h1 ho h2 hn hf =>
    right
    refine ⟨r, v, hr, h1, hn, ?_⟩
    intro i2 i3 e; rw [hf l i2 i3 e, ho, h2]
  | top u u' l' e1 e2 e3 hs _ =>
    left; simp only at e1 e3
    refine ⟨e3, fun i2 => ?_⟩
    rw [e1, e2]; exact hs l' i2
  | fail e1 e2 e3 e4 _ =>
    left; refine ⟨e3, fun i2 => ?_⟩
    simp only [sstep] at h ⊢
    simp only at e1 e2
    cases ha : act w (fetch g q.k) q.s q.p with
    | halt => rw [ha] at h; cases h
    | rd r =>
      rw [ha] at h; simp only at h
      split at h
      · cases h
      · cases h; have := congrArg List.length e1; simp at this
    | free p u => rw [ha] at h; cases h; rfl
    | reset s => rw [ha] at h; cases h; rfl
    | one f => rw [ha] at h; simp only at h ⊢; split at h <;> cases h <;> rfl
    | two f =>
      rw [ha] at h; simp only at h ⊢
      split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h; rfl
  | reset e1 e3 e4 _ =>
    left; refine ⟨e3, fun i2 => ?_⟩
    simp only [sstep] at h ⊢
    cases ha : act w (fetch g q.k) q.s q.p with
    | halt => rw [ha] at h; cases h
    | rd r =>
      rw [ha] at h; simp only at h
      split at h
      · cases h
      · cases h; simp at e1
    | free p u => rw [ha] at h; cases h; rfl
    | reset s => rw [ha] at h; cases h; rfl
    | one f => rw [ha] at h; simp only at h ⊢; split at h <;> cases h <;> rfl
    | two f =>
      rw [ha] at h; simp only at h ⊢
      split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h; rfl

/-- 한 걸음: 입력이 `x ++ Y` 이고 x 가 줄바꿈으로 끝나는 경우 -/
theorem step_app {q l x Y o c'} (hx : NL x) (h : sstep w g ⟨q, l, x ++ Y⟩ = .ok o c') :
    (∃ x', x' <:+ x ∧ (x' = x ∨ fetch g q.k ≠ .nop) ∧ c'.i = x' ++ Y ∧ ∀ Y', sstep w g ⟨q, l, x ++ Y'⟩ = .ok o ⟨c'.q, c'.l, x' ++ Y'⟩) ∨
    (x = [] ∧ c'.i <:+ Y ∧ (Y ≠ [] → c'.i.length < Y.length)) := by
  rcases step_in h with ⟨h1, h2⟩ | ⟨r, v, hr, h1, hn, h2⟩
  · exact .inl ⟨x, List.suffix_refl _, .inl rfl, h1, fun Y' => h2 _⟩
  · by_cases h0 : x = []
    · subst h0
      obtain ⟨a, b, _⟩ := read_spec hr h1
      exact .inr ⟨rfl, by simpa using a, by simpa using b⟩
    · obtain ⟨x', a, _, c, d⟩ := read_app hr hx h0 h1
      exact .inl ⟨x', a, .inr hn, c, fun Y' => h2 _ _ (d Y')⟩

theorem suf_run : ∀ {n c o c'}, run w g n c = some (o, c') → c'.i <:+ c.i := by
  intro n
  induction n with
  | zero => intro c o c' h; simp [run] at h; exact h.2 ▸ List.suffix_refl _
  | succ n ih =>
    intro c o c' h
    simp only [run] at h
    cases e : sstep w g c with
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h
    | ok o1 c1 =>
      rw [e] at h; simp only at h
      cases e2 : run w g n c1 with
      | none => rw [e2] at h; cases h
      | some x =>
        rw [e2] at h; simp at h
        refine (ih (by rw [e2, ← h.2])).trans ?_
        rcases step_in (q := c.q) (l := c.l) (i := c.i) e with ⟨a, _⟩ | ⟨r, v, hr, a, _⟩
        · rw [a]; exact List.suffix_refl _
        · exact (read_spec hr a).1

/-- 여러 걸음 -/
theorem run_app {Y : List Char} (hY : Y ≠ []) : ∀ {n q l x o c'}, NL x → run w g n ⟨q, l, x ++ Y⟩ = some (o, c') →
    (∃ x', x' <:+ x ∧ c'.i = x' ++ Y ∧ ∀ Y', run w g n ⟨q, l, x ++ Y'⟩ = some (o, ⟨c'.q, c'.l, x' ++ Y'⟩)) ∨
    (c'.i <:+ Y ∧ c'.i.length < Y.length) := by
  intro n
  induction n with
  | zero => intro q l x o c' _ h; simp [run] at h; obtain ⟨a, b⟩ := h; subst a; subst b; exact .inl ⟨x, List.suffix_refl _, rfl, fun _ => rfl⟩
  | succ n ih =>
    intro q l x o c' hx h
    simp only [run] at h
    cases e : sstep w g ⟨q, l, x ++ Y⟩ with
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h
    | ok o1 c1 =>
      rw [e] at h; simp only at h
      cases e2 : run w g n c1 with
      | none => rw [e2] at h; cases h
      | some z =>
        obtain ⟨o2, c2⟩ := z
        rw [e2] at h; simp at h; obtain ⟨a, b⟩ := h; subst a; subst b
        rcases step_app hx e with ⟨x1, s1, _, i1, f1⟩ | ⟨_, s1, l1⟩
        · obtain ⟨q1, l1', i1'⟩ := c1
          simp only at i1 f1; subst i1
          rcases ih (hx.suf s1) e2 with ⟨x2, s2, i2, f2⟩ | r
          · exact .inl ⟨x2, s2.trans s1, i2, fun Y' => run_succ (f1 Y') (f2 Y')⟩
          · exact .inr r
        · have := suf_run e2
          exact .inr ⟨this.trans s1, Nat.lt_of_le_of_lt this.length_le (l1 hY)⟩

theorem ak_of {t c o c'} (I : SInv t c) (h : sstep w g c = .ok o c') (hn : fetch g c.q.k ≠ .nop) : AK g c'.q.k := by
  have key : ∃ f, c'.q.k = next g c.q.k f := by
    simp only [sstep] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨_, rfl⟩
    · cases h; exact ⟨_, rfl⟩
    · cases h; exact ⟨_, rfl⟩
    · split at h <;> cases h <;> exact ⟨_, rfl⟩
    · split at h
      · split at h
        · cases h
        · cases h; exact ⟨_, rfl⟩
      · cases h; exact ⟨_, rfl⟩
  obtain ⟨f, e⟩ := key
  exact ⟨c.q.k, f, ⟨hn, I.ks⟩, e⟩

/-- 끝나는 실행은 x 를 다 읽는 순간을 지나거나, 아니면 그 뒤의 입력과 상관없다. -/
theorem cross {t} (ho : ∀ k, OneStack t (fetch g k)) {Y : List Char} : ∀ N q l x T, NL x → x ≠ [] → SInv t ⟨q, l, x ++ Y⟩ →
    seval wrap64 g N ⟨q, l, x ++ Y⟩ = some T →
    (∃ n o c', run wrap64 g n ⟨q, l, x ++ Y⟩ = some (o, c') ∧ c'.i = Y ∧ AK g c'.q.k) ∨
    (∀ Y', seval wrap64 g N ⟨q, l, x ++ Y'⟩ = some T) := by
  intro N
  induction N with
  | zero => intro q l x T _ _ _ h; simp [seval] at h
  | succ N ih =>
    intro q l x T hx h0 I h
    simp only [seval] at h
    cases e : sstep wrap64 g ⟨q, l, x ++ Y⟩ with
    | halt =>
      right; intro Y'
      rw [e] at h
      have : sstep wrap64 g ⟨q, l, x ++ Y'⟩ = .halt := by
        simp only [sstep] at e ⊢
        split at e
        · rfl
        · split at e <;> cases e
        · cases e
        · cases e
        · split at e <;> cases e
        · split at e
          · split at e <;> cases e
          · cases e
      simp only [seval, this]; exact h
    | stuck => rw [e] at h; cases h
    | ok o c1 =>
      rw [e] at h; simp only at h
      cases e2 : seval wrap64 g N c1 with
      | none => rw [e2] at h; cases h
      | some T1 =>
        rw [e2] at h; simp at h
        rcases step_app hx e with ⟨x1, s1, hx1, i1, f1⟩ | ⟨a, _⟩
        · have I1 := I.step ho e
          by_cases h1 : x1 = []
          · left
            subst h1
            have hn := hx1.resolve_left (fun e => h0 e.symm)
            exact ⟨1, o, c1, by simp [run, e], by simpa using i1, ak_of I e hn⟩
          · obtain ⟨q1, l1, i1'⟩ := c1
            simp only at i1 f1; subst i1
            rcases ih q1 l1 x1 T1 (hx.suf s1) h1 I1 e2 with ⟨n, o2, c2, r1, r2, r3⟩ | r
            · exact .inl ⟨n+1, _, c2, run_succ e r1, r2, r3⟩
            · right; intro Y'; simp only [seval, f1 Y', r Y']; simpa using h
        · exact absurd a h0

/-! ### 바닥을 건드리기 전까지 -/

def touch (a : Act) (u : List Int) : Bool :=
  match a, u with
  | .halt, _ => true
  | .reset _, _ => true
  | .one _, [] => true
  | .two _, [] => true
  | .two _, [_] => true
  | _, _ => false

def tch (w : Int → Int) (g : List (List Char)) (q : Md) (u : List Int) : Bool := touch (act w (fetch g q.k) q.s q.p) u

/-- u 만 가지고 바닥을 건드릴 때까지 실행한 출력 -/
def rel (w : Int → Int) (g : List (List Char)) : Nat → Cfg → Option (List Char)
  | 0, _ => none
  | n+1, c => if tch w g c.q c.l then some [] else
    match sstep w g c with
    | .ok o c' => (rel w g n c').map (o ++ ·)
    | _ => none

theorem rel_det : ∀ {n n' c a b}, rel w g n c = some a → rel w g n' c = some b → a = b := by
  intro n
  induction n with
  | zero => intro n' c a b h; simp [rel] at h
  | succ n ih =>
    intro n' c a b h h'
    cases n' with
    | zero => simp [rel] at h'
    | succ n' =>
      simp only [rel] at h h'
      split at h
      · rename_i ht; rw [if_pos ht] at h'; cases h; cases h'; rfl
      · rename_i ht; rw [if_neg ht] at h'
        cases e : sstep w g c with
        | halt => rw [e] at h; cases h
        | stuck => rw [e] at h; cases h
        | ok o c' =>
          rw [e] at h h'; simp only at h h'
          cases h1 : rel w g n c' with
          | none => rw [h1] at h; cases h
          | some x =>
            cases h2 : rel w g n' c' with
            | none => rw [h2] at h'; cases h'
            | some y => rw [h1] at h; rw [h2] at h'; cases h; cases h'; rw [ih h1 h2]

theorem nt_frame {q u i} (ht : tch w g q u = false) (r : List Int) :
    sstep w g ⟨q, u ++ r, i⟩ = match sstep w g ⟨q, u, i⟩ with
      | .ok o c => .ok o ⟨c.q, c.l ++ r, c.i⟩
      | x => x := by
  unfold tch at ht
  simp only [sstep]
  cases ha : act w (fetch g q.k) q.s q.p with
  | halt => rfl
  | rd f => simp only; split <;> simp_all
  | free p v => simp
  | reset s => rw [ha] at ht; simp [touch] at ht
  | one f =>
    rw [ha] at ht
    cases u with
    | nil => simp [touch] at ht
    | cons a u => simp
  | two f =>
    rw [ha] at ht
    rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp [touch] at ht
    · simp [touch] at ht
    · simp only [List.cons_append]; split <;> simp_all

/-- 끝나는 실행을 처음 바닥을 건드리는(또는 멈추는) 때에서 나눈다. -/
theorem split1 : ∀ N q u r i T, seval w g N ⟨q, u ++ r, i⟩ = some T →
    ∃ A n q1 u1 i1 N1 T1, rel w g n ⟨q, u, i⟩ = some A ∧ T = A ++ T1 ∧ seval w g N1 ⟨q1, u1 ++ r, i1⟩ = some T1 ∧ N1 ≤ N ∧
      tch w g q1 u1 = true ∧ ∃ m, run w g m ⟨q, u ++ r, i⟩ = some (A, ⟨q1, u1 ++ r, i1⟩) := by
  intro N
  induction N with
  | zero => intro q u r i T h; simp [seval] at h
  | succ N ih =>
    intro q u r i T h
    by_cases ht : tch w g q u = true
    · exact ⟨[], 1, q, u, i, N+1, T, by simp [rel, ht], rfl, h, Nat.le_refl _, ht, 0, rfl⟩
    · have ht' : tch w g q u = false := by simpa using ht
      have hf := nt_frame (i := i) ht' r
      simp only [seval] at h
      cases e : sstep w g ⟨q, u, i⟩ with
      | halt =>
        exfalso
        simp only [sstep] at e
        unfold tch at ht'
        cases ha : act w (fetch g q.k) q.s q.p with
        | halt => rw [ha] at ht'; simp [touch] at ht'
        | rd f => rw [ha] at e; simp only at e; split at e <;> cases e
        | free p v => rw [ha] at e; cases e
        | reset s => rw [ha] at e; cases e
        | one f => rw [ha] at e; simp only at e; split at e <;> cases e
        | two f =>
          rw [ha] at e; simp only at e; split at e
          · split at e <;> cases e
          · cases e
      | stuck => rw [e] at hf; rw [hf] at h; cases h
      | ok o c1 =>
        rw [e] at hf; simp only at hf
        rw [hf] at h; simp only at h
        cases e2 : seval w g N ⟨c1.q, c1.l ++ r, c1.i⟩ with
        | none => rw [e2] at h; cases h
        | some T1 =>
          rw [e2] at h; simp at h
          obtain ⟨A, n, q1, u1, i1, N1, T2, h1, h2, h3, h4, h5, m, h6⟩ := ih _ _ _ _ _ e2
          refine ⟨o ++ A, n+1, q1, u1, i1, N1, T2, ?_, by rw [← h, h2]; simp, h3, by omega, h5, m+1, run_succ hf h6⟩
          simp only [rel, ht', e]; simp [h1]

end Aheui
