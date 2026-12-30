import Loops
import Words
/-! # 남은 두 가지 되풀이
  - 자라는 되풀이: 맨 앞의 몇 값만으로 명령을 모두 하고 그 값들이 다시 맨 앞에 온다. 읽은 글자와 상관없이 끝나지 않는다.
  - 세 배씩 커지는 되풀이: 한 바퀴를 앞부분에 넣고 나면 32로 나눈 나머지가 되풀이된다(`odd_false`). -/
namespace Aheui
variable {g : List (List Char)}

/-- 한 바퀴를 앞부분에 넣는다 -/
theorem Lp.shift {G : Tile .add g} {V p0 p u' v'} (h : Lp G V p0 p u' v') : Lp G V p0 p (u' ++ v') v' := by
  have h1 := h.fl_at 1
  have e1 : Rp 1 v' = v' := by simp [Rp]
  rw [e1] at h1
  refine ⟨h.h0, fun c t e => ?_, ?_, ?_, h.ne, ?_⟩
  · cases hu : u' ++ v' with
    | nil => have := h.ne; rw [List.append_eq_nil_iff] at hu; exact absurd hu.2 this
    | cons a l => rw [hu] at e; cases e; exact h.hd _ _ hu
  · rw [fl_app]; exact h.p1.app h.p2
  · rw [h1]; exact h.p2
  · rw [lnL_app]
    rcases h.st with e | ⟨e1, e2⟩
    · exact .inl (by rw [e, e])
    · obtain ⟨s1, s2⟩ := fl_shift e2 e1
      exact .inr ⟨by omega, by rw [s1]; exact e2⟩

inductive Crx where
  | grow (a j m : Nat)
  | odd (a j : Nat)

/-- 증명서 확인. L 은 입력들의 목록, c 는 앞에 정해진 글자. -/
noncomputable def Crx.chk (L : List (List Nat)) (c u v : List Nat) : Crx → Bool
  | .grow a j m =>
    let x := L.getD a []
    Nat.blt a L.length && rnH (u ++ v) [] (c ++ x) && (match rn (u ++ Rp j v) [] (c ++ x) with
      | some (q, z) => (rn v q z).isSome && loc v q m
      | none => false)
  | .odd a j => (Crt.odd a j).chk L c (u ++ v) v

theorem lopL_str : ∀ {l F}, lopL (str l) F = lopL l F := by
  intro l; induction l with
  | nil => intro F; rfl
  | cons c l ih =>
    intro F
    rw [str_cons]; split
    · rename_i h
      obtain ⟨n, rfl⟩ : ∃ n, c = n + 4 := ⟨c - 4, by omega⟩
      rw [ih]; cases F <;> rfl
    · simp only [lopL]
      cases lop c F with
      | none => rfl
      | some F' => exact ih
theorem runL_sq : ∀ {L Q I Q' I'}, runL L Q I = some (Q', I') → Sq L Q Q' := by
  intro L; induction L with
  | nil => intro Q I Q' I' h; cases h; exact .nil
  | cons a L ih =>
    intro Q I Q' I' h; obtain ⟨c, f⟩ := a
    unfold runL at h
    split at h
    · rename_i hf
      exact .cons (I := I) (I' := (one c Q I).2.1) (by rw [← hf]) (ih h)
    · cases h
theorem fl_fst : ∀ {l n}, (fl l n).map Prod.fst = l := by
  intro l; induction l with
  | nil => intro n; rfl
  | cons c l ih => intro n; simp only [fl, List.map_cons, ih]

theorem crx_false {G : Tile .add g} {V p0 p u' v'} (hp : Lp G V p0 p u' v') {F : Fz} {L c} (hL : Lib F L) (hc : Ch c) (hlive : G.Live V F p0 c) {cr : Crx} (h : cr.chk L c (str u') (str v') = true) : False := by
  cases cr with
  | odd a j => exact odd_false hp.shift hL hc hlive (a := a) (j := j) (by rw [str_app]; exact h)
  | grow a j m =>
    simp only [Crx.chk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have za := hL.z _ (getD_mem h1)
    rw [← str_app] at h2
    obtain ⟨c1, c2⟩ := hp.ct hc hlive za h2
    rw [← str_Rp, ← str_app, rn_str] at h3
    cases s1 : rn (u' ++ Rp j v') [] (c ++ L.getD a []) with
    | none => rw [s1] at h3; cases h3
    | some s =>
      obtain ⟨q, z⟩ := s
      rw [s1] at h3; simp only [Bool.and_eq_true] at h3
      obtain ⟨g1, g2⟩ := h3
      rw [rn_str] at g1
      cases s2 : rn v' q z with
      | none => rw [s2] at g1; cases g1
      | some t =>
        obtain ⟨q2, z2⟩ := t
        obtain ⟨n, T, r1, _⟩ := hlive _ za
        have w1 := runN_ok (rn_run s1).1 nil_sm (hc.app (F.ch _ za)) F.R
        obtain ⟨m1, _, t1⟩ := (hp.many c1 c2 j).run hp.h0 w1.1 r1
        have hq : q.length = lnL (u' ++ Rp j v') 0 := (rn_run s1).2
        have w2 := runN_ok (rn_run s2).1 w1.2.1 w1.2.2 F.R
        rw [hq, hp.fl_at] at w2
        obtain ⟨m2, _, t2⟩ := c2.run (c1.lt hp.h0) w2.1 t1
        refine loc_ok (c1.lt hp.h0) (fun e => ?_) c2 (runL_sq w2.1) (m := m) ?_ t2
        · have := congrArg List.length e; rw [fl_len] at this; exact hp.ne (List.length_eq_zero_iff.1 this)
        · rw [fl_fst]; unfold loc at g2 ⊢; rwa [lopL_str] at g2

/-- 표의 한 줄: u, u ++ v, 증명서 -/
abbrev Row2 := Nat × Nat × Crx
noncomputable def Row2.ok (L : List (List Nat)) (c : List Nat) (r : Row2) : Bool :=
  let u := dcd r.1; r.2.2.chk L c u ((dcd r.2.1).drop u.length)

end Aheui
#print axioms Aheui.crx_false
