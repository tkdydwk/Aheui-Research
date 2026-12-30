import Pair
import Wrap
/-! # 읽으면서 자라는 되풀이를 배치 탐색에 넣기 -/
namespace Aheui
noncomputable section

/-- 표 ps 에 있는 되풀이이면, 거기서 벗어날 수 없는 자리들의 모임을 찾는다 -/
def tbR (T : List (List Nat)) (N : List Nat) (ps : List (Nat × Nat)) : TB := fun past key XA XB Z m F a h' h =>
  bif' (ps.any fun x => Nat.beq x.2 h && Nat.beq x.1 h') (svK N XA XB Z m a fun XA XB => clz T N 200 XA XB F (etab past key) [] [(key, 1, false)] []) true
def QR (T : List (List Nat)) (N H : List Nat) (ps : List (Nat × Nat)) (W : Wd) (p0 : Ps) (u v : List Nat) (p : Ps) : Prop :=
  (cde u, cde (u ++ v)) ∈ ps → ∃ past XA XB F, Bk W p0 past (u ++ v) p ∧ Sv T N H W XA XB F ∧ clz T N 200 XA XB F (etab past (ky p)) [] [(ky p, 1, false)] [] = true

def tbA (a b : TB) : TB := fun past key XA XB Z m F x h' h => bif' (a past key XA XB Z m F x h' h) (b past key XA XB Z m F x h' h) false
theorem tbA_ok {T N H W p0 a b} {Q Q' : List Nat → List Nat → Ps → Prop} (h1 : TbOk T N H W a Q p0) (h2 : TbOk T N H W b Q' p0) : TbOk T N H W (tbA a b) (fun u v p => Q u v p ∧ Q' u v p) p0 := by
  intro len rd h past XA XB Z m F a p o cs u v hn e h
  have h := bif_and h
  exact ⟨h1 hn e h.1, h2 hn e h.2⟩
theorem tbR_ok {T N H ps W p0} (hT : TabOk T N H) (hN : N.length = 5) : TbOk T N H W (tbR T N ps) (QR T N H ps W p0) p0 := by
  intro len rd h past XA XB Z m F a p o cs u v hn e h hm
  subst e
  have h : (bif' (ps.any fun x => Nat.beq x.2 (cde (u ++ v)) && Nat.beq x.1 (cde u)) (svK N XA XB Z m a fun XA XB => clz T N 200 XA XB F (etab past (ky p)) [] [(ky p, 1, false)] []) true) = true := h
  rw [List.any_eq_true.2 ⟨_, hm, by simp⟩] at h
  obtain ⟨XA', XB', h3, h4⟩ := sv_ok hT hN hn.st h
  exact ⟨past, XA', XB', F, hn.bk, h3, h4⟩

/-! ### 지나온 길의 표 -/

variable {g : List (List Char)}
inductive LT (G : Tile g) (V : View2) : Ps → List (Nat × Bool) → Ps → Prop where
  | nil {p} : LT G V p [] p
  | cons {p p' q f l} : Lnk G V p f p' → LT G V p' l q → LT G V p ((p.c, f) :: l) q
theorem lt_of (G : Tile g) (V) {p l q} (h : (G.wd V).Path p l q) (hp : p.c < 5) {n Q I T} (hg : Fine2 l Q I) (hn : G.Run V n p Q I T) (hT : Sg T) : LT G V p l q := by
  induction h generalizing n Q I with
  | nil => exact .nil
  | @cons p p' q f l hm _ ih =>
    obtain ⟨h1, h2, h3⟩ := hg
    obtain ⟨n1, _, h5⟩ := G.run_one V hp hn
    rw [h1] at h5
    rcases edge2 G V hp h5 with ⟨hs, _⟩ | ⟨p2, hc⟩
    · exact (no_stop h2 hs h5 hT).elim
    · have : p2 = p' := Option.some.inj (hc.1.1.symm.trans hm)
      subst this
      obtain ⟨n2, _, h6⟩ := hc.1.2.2 _ _ _ _ h5
      exact .cons hc (ih hc.1.2.1 h3 h6)
theorem LT.split {G : Tile g} {V} : ∀ {l l' p q}, LT G V p (l ++ l') q → ∃ r, LT G V p l r ∧ LT G V r l' q := by
  intro l; induction l with
  | nil => intro l' p q h; exact ⟨p, .nil, h⟩
  | cons a l ih => intro l' p q h; cases h with | cons h1 h2 => obtain ⟨r, h3, h4⟩ := ih h2; exact ⟨r, .cons h1 h3, h4⟩
theorem LT.lt {G : Tile g} {V p l q} (h : LT G V p l q) (hp : p.c < 5) : q.c < 5 := by
  induction h with | nil => exact hp | cons a _ ih => exact ih a.1.2.1
theorem LT.ct {G : Tile g} {V p l q} (h : LT G V p l q) : G.CT V p l q := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons a.1 ih
theorem etab_ln {G : Tile g} {V p0} (hp : p0.c < 5) {past cs p} (h : Bk (G.wd V) p0 past cs p) : LT G V p0 (fl cs 0) p → ELn G V (etab past (ky p)) := by
  induction h with
  | nil => intro _ x hx; cases hx
  | @cons l cs p p' f hB hf hm ih =>
    intro hc
    rw [fl_app] at hc
    obtain ⟨r, h1, h2⟩ := hc.split
    have := path_ct hB.path h1.ct
    subst this
    have hpc := h1.lt hp
    have h2 : LT G V p [(p.c, f)] p' := by rw [hf]; exact h2
    intro x hx
    have hx : x ∈ (ekey (ky p) (Bool.rec true false (!f)), ky p') :: etab l (ky p) := hx
    rcases List.mem_cons.1 hx with rfl | hx
    · cases h2 with
      | cons a b => cases b; exact ⟨p, f, _, hpc, by cases f <;> rfl, a⟩
    · exact ih h1 x hx

end
end Aheui
#print axioms Aheui.tbR_ok
#print axioms Aheui.etab_ln
