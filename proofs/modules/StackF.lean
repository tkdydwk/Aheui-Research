import StackE
/-! # 정리 S (6): 앞뒤로 나누기와 스택 높이 -/
namespace Aheui
variable {g : List (List Char)}

theorem drop_min (S : List Int) (j : Nat) : S.drop (min j S.length) = S.drop j := by
  by_cases h : j ≤ S.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]

theorem touch_step {w q u r i o c'} (ht : tch w g q u = true) (h : sstep w g ⟨q, u ++ r, i⟩ = .ok o c') :
    c'.i = i ∧ fetch g q.k ≠ .nop ∧ (∃ u' d, u'.length ≤ 2 ∧ c'.l = u' ++ r.drop d) ∧ (u.length ≤ 1 ∨ (o = [] ∧ c'.l = [])) := by
  have hk := kind h
  have hn : fetch g q.k ≠ .nop := by
    intro e; unfold tch at ht; rw [e] at ht; simp [act, touch] at ht
  have hu : u.length ≤ 1 ∨ (o = [] ∧ c'.l = []) := by
    unfold tch at ht
    simp only [sstep] at h
    cases ha : act w (fetch g q.k) q.s q.p with
    | halt => rw [ha] at h; cases h
    | rd f => rw [ha] at ht; simp [touch] at ht
    | free p v => rw [ha] at ht; simp [touch] at ht
    | reset s => rw [ha] at h; cases h; exact .inr ⟨rfl, rfl⟩
    | one f => rw [ha] at ht; cases u with
      | nil => simp
      | cons a u => simp [touch] at ht
    | two f => rw [ha] at ht; rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
               · simp
               · simp
               · simp [touch] at ht
  have hr : ∀ f, act w (fetch g q.k) q.s q.p ≠ .rd f := by
    intro f e; unfold tch at ht; rw [e] at ht; simp [touch] at ht
  refine ⟨?_, hn, ?_, hu⟩
  · simp only [sstep] at h
    cases ha : act w (fetch g q.k) q.s q.p with
    | rd f => exact absurd ha (hr f)
    | halt => rw [ha] at h; cases h
    | free p v => rw [ha] at h; cases h; rfl
    | reset s => rw [ha] at h; cases h; rfl
    | one f => rw [ha] at h; simp only at h; split at h <;> cases h <;> rfl
    | two f =>
      rw [ha] at h; simp only at h; split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h; rfl
  · rcases hu with hu | ⟨_, hu⟩
    · cases hk with
      | fail e1 _ _ _ _ => exact ⟨u, 0, by omega, by simpa using e1⟩
      | reset e1 _ _ _ => exact ⟨[], r.length, by simp, by simp [e1]⟩
      | read f v hf e1 e2 e3 e4 e5 =>
        exfalso
        simp only [sstep] at h
        cases ha : act w (fetch g q.k) q.s q.p with
        | rd f => exact hr f ha
        | halt => rw [ha] at h; cases h
        | free p v => unfold tch at ht; rw [ha] at ht; simp [touch] at ht
        | reset s => rw [ha] at h; cases h; simp at e3
        | one f' =>
          have ue : u = [] := by unfold tch at ht; rw [ha] at ht; cases u with
            | nil => rfl
            | cons a u => simp [touch] at ht
          subst ue
          have q1 := e5 [] i c'.i e1
          simp only [sstep, ha] at q1
          have q2 := congrArg (fun r => match r with | SR.ok _ c => c.l.length | _ => 0) q1
          simp at q2
        | two f' =>
          have q1 := e5 [] i c'.i e1
          simp only [sstep, ha] at q1
          have q2 := congrArg (fun r => match r with | SR.ok _ c => c.l.length | _ => 0) q1
          simp at q2
      | top v v' l e1 e2 _ _ h3 =>
        simp only at e1
        have hv : v.length ≤ 2 ∧ v'.length ≤ 2 := by
          rcases h3 with ⟨a, b⟩ | ⟨_, ⟨a, x, b⟩ | ⟨y, a, b | ⟨x, b⟩ | ⟨x, z, b⟩⟩ | ⟨y, y', a, ⟨x, b⟩ | ⟨x, z, b⟩⟩⟩ <;> simp [a, b]
        by_cases hle : u.length ≤ v.length
        · refine ⟨v', v.length - u.length, hv.2, ?_⟩
          rw [e2]
          have := congrArg (List.drop v.length) e1
          rw [List.drop_left, List.drop_append, List.drop_of_length_le hle] at this
          rw [← this]; simp
        · -- |v| = 0, |u| = 1
          have v0 : v = [] := List.length_eq_zero_iff.1 (by omega)
          subst v0
          rcases h3 with ⟨_, b⟩ | ⟨_, ⟨_, x, b⟩ | ⟨y, a, _⟩ | ⟨y, y', a, _⟩⟩
          · exact ⟨u, 0, by omega, by rw [e2, b]; simpa using e1.symm⟩
          · refine ⟨x :: u, 0, by simp; omega, by rw [e2, b]; simpa using e1.symm⟩
          · cases a
          · cases a
    · exact ⟨[], r.length, by simp, by simp [hu]⟩

/-! ### 높이 -/

def MH (g : List (List Char)) (t : Nat) (q : Md) (x : Int) : Prop := MK g t q ∧ VB x

theorem mh_of {t c o c'} (ho : ∀ k, OneStack t (fetch g k)) (I : SInv t c) (h : sstep wrap64 g c = .ok o c')
    (hn : fetch g c.q.k ≠ .nop) : ∀ x ∈ c'.l, MH g t c'.q x := by
  have I' := I.step ho h
  intro x hx
  exact ⟨⟨.inr (ak_of I h hn), I'.s, I'.p⟩, I'.l x hx⟩

theorem height {t G L} (ho : ∀ k, OneStack t (fetch g k)) (hG : Card (fun a : Md × Int => MH g t a.1 a.2) G) :
    ∀ n c o c' N T, SInv t c → c.i.length ≤ L → HI wrap64 g (MH g t) (1 + (G+1) * (L - c.i.length)) c → c'.i ≠ [] →
      run wrap64 g n c = some (o, c') → seval wrap64 g N c' = some T → c'.l.length ≤ 1 + (G+1) * (L+1) := by
  intro n
  induction n with
  | zero =>
    intro c o c' N T I hL H _ h e
    simp [run] at h; rw [← h.2] at e ⊢
    have := H.len (fun L hn hp => hG.len L hn hp) e
    have h2 : (G+1) * (L - c.i.length) ≤ (G+1) * L := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add]; omega
  | succ n ih =>
    intro c o c' N T I hL H hi h e
    have h' := h
    simp only [run] at h
    cases e1 : sstep wrap64 g c with
    | halt => rw [e1] at h; cases h
    | stuck => rw [e1] at h; cases h
    | ok o1 c1 =>
      rw [e1] at h; simp only at h
      cases e2 : run wrap64 g n c1 with
      | none => rw [e2] at h; cases h
      | some x =>
        obtain ⟨o2, c2⟩ := x
        rw [e2] at h; simp at h; obtain ⟨_, b⟩ := h; subst b
        have I1 := I.step ho e1
        have sfull : seval wrap64 g (n+1+N) c = some (o ++ T) := by rw [seval_run h', e]; rfl
        have hc := H.len (fun L hn hp => hG.len L hn hp) sfull
        have s1 := suf_run (n := 1) (c := c) (c' := c1) (o := o1) (w := wrap64) (g := g) (by simp [run, e1])
        have s2 := suf_run e2
        refine ih c1 o2 c2 N T I1 (Nat.le_trans s1.length_le hL) ?_ hi e2 e
        rcases H.step (by omega) (kind e1) (mh_of ho I e1) with H1 | ⟨v, r, e3, hr, e4⟩
        · obtain ⟨ms, ys, rest, a1, a2, a3, a4⟩ := H1
          refine ⟨ms, ys, rest, a1, Nat.le_trans a2 ?_, a3, a4⟩
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by have := s1.length_le; omega)) _
        · refine .base ?_
          have hne : c.i ≠ [] := by
            intro e0; rw [e0] at s1; rw [List.suffix_nil.1 s1] at s2; exact hi (List.suffix_nil.1 s2)
          have hlt := (read_spec hr e4).2.1 hne
          rw [e3, List.length_cons]
          have h2 : (G+1) * (L - c.i.length + 1) ≤ (G+1) * (L - c1.i.length) := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_add] at h2; omega

/-! ### 앞뒤로 나누기 -/

theorem split2 {t : Nat} (ho : ∀ k, OneStack t (fetch g k)) (C : Cfg) (IC : SInv t C) (S : List Int) (mid fin : List Char)
    (hf : fin ≠ []) (T : List Char) (hT : 2 ≤ T.length)
    (good : ∀ n o c x, run wrap64 g n C = some (o, c) → c.i = x ++ fin → o.length ≤ 1) :
    ∀ N n q u j x o T1, run wrap64 g n C = some (o, ⟨q, u ++ S.drop j, x ++ fin⟩) → NL x → x <:+ mid → u.length ≤ 2 → KK g q.k →
      j ≤ S.length → seval wrap64 g N ⟨q, u ++ S.drop j, x ++ fin⟩ = some T1 → T = o ++ T1 →
      ∃ q' u' x' o' A n' j' m', run wrap64 g m' C = some (o', ⟨q', u' ++ S.drop j', x' ++ fin⟩) ∧ x' <:+ mid ∧ u'.length ≤ 2 ∧ KK g q'.k ∧
        rel wrap64 g n' ⟨q', u', x' ++ fin⟩ = some A ∧
        ∃ qr ur jr ir N' B, KK g qr.k ∧ ur.length ≤ 2 ∧ jr ≤ S.length ∧ ir <:+ fin ∧ SInv t ⟨qr, ur ++ S.drop jr, ir⟩ ∧
          seval wrap64 g N' ⟨qr, ur ++ S.drop jr, ir⟩ = some B ∧ T = o' ++ A ++ B := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro n q u j x o T1 hr hx hxm hu hk hj he hT1
    obtain ⟨A, n1, q1, u1, i1, N1, T2, h1, h2, h3, h4, h5, m, h6⟩ := split1 N q u _ _ T1 he
    have hrun := run_add hr h6
    have I1 := IC.run ho hrun
    have hi1 : (∃ x', x' <:+ x ∧ i1 = x' ++ fin) ∨ i1 <:+ fin := by
      rcases run_app hf hx h6 with ⟨x', a, b, _⟩ | ⟨a, _⟩
      · exact .inl ⟨x', a, b⟩
      · exact .inr a
    have TT : T = o ++ A ++ T2 := by rw [hT1, h2]; simp
    cases N1 with
    | zero => simp [seval] at h3
    | succ N1 =>
    simp only [seval] at h3
    cases e : sstep wrap64 g ⟨q1, u1 ++ S.drop j, i1⟩ with
    | stuck => rw [e] at h3; cases h3
    | halt =>
      rw [e] at h3; cases h3
      rcases hi1 with ⟨x', _, e1⟩ | hi1
      · have := good _ _ _ x' hrun e1
        rw [TT] at hT; simp at hT this; omega
      · have hh : act wrap64 (fetch g q1.k) q1.s q1.p = .halt := by
          simp only [sstep] at e
          split at e
          · assumption
          · split at e <;> cases e
          · cases e
          · cases e
          · split at e <;> cases e
          · split at e
            · split at e <;> cases e
            · cases e
        have hn : fetch g q1.k ≠ .nop := by intro e0; rw [e0] at hh; simp [act] at hh
        refine ⟨q, u, x, o, A, n1, j, n, hr, hxm, hu, hk, h1, q1, [], S.length, i1, 1, [], .inl ⟨hn, I1.ks⟩, by simp, Nat.le_refl _, hi1, ?_, ?_, TT⟩
        · exact ⟨I1.ks, I1.s, I1.p, by simp, I1.i⟩
        · simp [seval, sstep, hh]
    | ok o3 c3 =>
      rw [e] at h3; simp only at h3
      cases e4 : seval wrap64 g N1 c3 with
      | none => rw [e4] at h3; cases h3
      | some T3 =>
        rw [e4] at h3; simp at h3
        obtain ⟨t1, t2, ⟨u', d, t3, t4⟩, t5⟩ := touch_step h5 e
        have hak := ak_of I1 e t2
        have run3 : run wrap64 g (n + m + 1) C = some (o ++ A ++ o3, c3) := by
          have := run_add hrun (run_succ (n := 0) e rfl); simpa using this
        obtain ⟨q3, l3, i3⟩ := c3
        simp only at t1 t4 hak
        subst t1
        rcases hi1 with ⟨x', s', e1⟩ | hi1
        · subst e1
          rw [List.drop_drop, ← drop_min] at t4
          subst t4
          exact ih N1 (by omega) _ q3 u' _ x' _ T3 run3 (hx.suf s') (s'.trans hxm) t3 (.inr hak) (Nat.min_le_right _ _) e4 (by rw [TT, ← h3]; simp)
        · rcases t5 with t5 | ⟨t5, t6⟩
          · refine ⟨q, u, x, o, A, n1, j, n, hr, hxm, hu, hk, h1, q1, u1, j, _, N1+1, T2, .inl ⟨t2, I1.ks⟩, by omega, hj, hi1, I1, ?_, TT⟩
            simp only [seval, e, e4]; simpa using h3
          · subst t5; subst t6
            have I3 := IC.run ho run3
            refine ⟨q, u, x, o, A, n1, j, n, hr, hxm, hu, hk, h1, q3, [], S.length, _, N1, T2, .inr hak, by simp, Nat.le_refl _, hi1, ?_, ?_, TT⟩
            · simpa using I3
            · simp at h3; simpa [h3] using e4

end Aheui
