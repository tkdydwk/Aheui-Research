import PasC
/-! # `나` 와 통로: 2 4 6 을 어디에 놓든 막힌다
  입력은 7 8 9 2 4 6 0, 7 8 9 4 2 6 0, 7 8 9 2 6 4 0 이다. 앞의 둘을 견주면 2 와 4 가 모두 통로에 놓여야 하고, 그러면 첫째와 셋째를 견주어 6 도 통로에 놓여야 한다. 그러면 첫째 입력에서 4 가 2 를 막는다. -/
set_option linter.unusedSectionVars false
namespace Aheui.Quot
open Wall

/-! ### 두 실행 -/
structure PL where
  sel : Nat
  sto : Nat → List (Int × Int)
  la : Int × Int
def PL.put (p : PL) (l : List (Int × Int)) : PL := { p with sto := fun s => if s = p.sel then l else p.sto s }
def PL.push (p : PL) (z : Int × Int) : PL := { p.put (pins p.sel z (p.sto p.sel)) with la := if p.sel = 27 then z else p.la }
/-- m 은 짝 p 의 한쪽이고, 남은 입력은 inp 의 한쪽이다. -/
structure Pk (f : Int × Int → Int) (fc : Char × Char → Char) (inp : List (Char × Char)) (p : PL) (m : Mem) : Prop where
  sl : m.sel = p.sel
  st : ∀ s, m.sto s = (p.sto s).map f
  la : m.last = f p.la
  ip : m.inp = inp.map fc
theorem Pk.set {f fc inp p m l} (h : Pk f fc inp p m) : Pk f fc inp (p.put l) (m.set m.sel (l.map f)) :=
  ⟨h.sl, fun s => by
    show (if s = m.sel then _ else _) = (if s = p.sel then l else p.sto s).map f
    rw [h.sl]; split
    · rfl
    · exact h.st s, h.la, h.ip⟩
theorem Pk.push {f fc inp inp' p} {m : Mem} {i0} {z : Int × Int} (h : Pk f fc inp p m) (e : i0 = inp'.map fc) : Pk f fc inp' (p.push z) (({ m with inp := i0 } : Mem).push m.sel (f z)) :=
  ⟨h.sl, fun s => by
    show (if s = m.sel then ins m.sel (f z) (m.sto m.sel) else _) = (if s = p.sel then pins p.sel z (p.sto p.sel) else p.sto s).map f
    rw [h.sl, h.st p.sel]; split
    · rw [pins_map]
    · exact h.st s, by show (if m.sel = 27 then f z else m.last) = f (if p.sel = 27 then z else p.la); rw [h.sl]; split; rfl; exact h.la, e⟩

/-- 출력 없이 (k, m) 에서 (k', m') 까지 간다. -/
inductive Rch (w : Int → Int) (g : List (List Char)) : Ctl → Mem → Ctl → Mem → Prop where
  | refl {k m} : Rch w g k m k m
  | step {k m f m1 k2 m2} : exec w (fetch g k) m = .ok f [] m1 → Rch w g (next g k f) m1 k2 m2 → Rch w g k m k2 m2

/-- 두 입력의 모습. x 째와 y 째에 두 숫자가 있고 나머지는 같다. t0 째부터만 본다. -/
structure In2 (a b l0 x y t0 : Nat) (cs : List (Nat × Int)) (I : List (Char × Char)) : Prop where
  xy : x < y ∧ y ≤ 4 ∧ l0 = x + 1
  at_ : ∀ t, t0 ≤ t → t < 8 → ∃ c, I.drop t = c :: I.drop (t+1) ∧ (t = x ∧ c.1.toNat = a ∧ c.2.toNat = b ∨ t = y ∧ c.1.toNat = b ∧ c.2.toNat = a ∨
    t ≠ x ∧ t ≠ y ∧ x < t ∧ c.1 = c.2 ∧ (t < y → E1 a ((c.1.toNat : Int), (c.1.toNat : Int))) ∧ (t + 1, (c.1.toNat : Int)) ∈ cs)
  e8 : I.drop 8 = []
  e9 : (9, -1) ∈ cs
  z0 : ∀ t, t ≤ y → ('0', '0') ∈ I.drop t

structure Iv (a b l0 y t0 : Nat) (cs : List (Nat × Int)) (K : Ky → Prop) (R : Ky → Ky → Prop) (I : List (Char × Char)) (t : Nat) (inp : List (Char × Char)) (p : PL) : Prop where
  t8 : t0 ≤ t ∧ t ≤ 8
  ip : ∃ pre, inp = pre ++ I.drop t ∧ (pre = [] ∨ t = 0 ∧ ∀ c ∈ pre, c.1 = c.2 ∧ E1 a ((c.1.toNat : Int), (c.1.toNat : Int)) ∧ c.1.toNat ≠ b)
  eq0 : ∀ s, s ≠ 21 → s ≠ 27 → ∀ z ∈ p.sto s, z.1 = z.2 ∧ z.1.natAbs ≤ 57
  s0 : t = 0 ∨ p.sel = 21 ∨ p.sel = 27
  pp : Pp a b l0 y cs K R t (p.sto 27) p.la
  qu : Qg a b (p.sto 21)

/-- 숫자를 통로에 겹쳐 놓기(또는 첫 숫자를 기본 스택에 놓기) 바로 앞까지 간다. -/
def Rs (w : Int → Int) (g : List (List Char)) (a b l0 x y t0 : Nat) (cs : List (Nat × Int)) (K : Ky → Prop) (R : Ky → Ky → Prop) (I : List (Char × Char)) (k : Ctl) (m : Mem) (T : List Char) : Prop :=
  ∃ n1 k1 m1 p1 t1, Rch w g k m k1 m1 ∧ eval w g (n1+1) k1 m1 = some T ∧ fetch g k1 = .readChr ∧ Pk Prod.fst Prod.fst (I.drop t1) p1 m1 ∧ Iv a b l0 y t0 cs K R I t1 (I.drop t1) p1 ∧ Sg m1 ∧
    (t1 = x ∧ p1.sel ≠ 21 ∧ p1.sel ≠ 27 ∨ t1 = y ∧ p1.sel = 27 ∧ ∃ μ, μ ≤ y ∧ Ps a b l0 cs K R μ (p1.sto 27) p1.la)

section
variable {w : Int → Int} {g : List (List Char)}
variable {a b l0 x y t0 : Nat} {cs : List (Nat × Int)} {K : Ky → Prop} {R : Ky → Ky → Prop} (tb : Tb a b l0 cs K R) (hab : a = 50 ∧ b = 52 ∨ a = 52 ∧ b = 54) (hcs : ∀ c ∈ cs, Eg a b (c.2, c.2))
variable (h00 : ∀ {u : Ky}, R (l0, a, b) u → u.1 ≤ l0 → u.2 = ((a : Int), (b : Int)) ∨ u.2.1 = u.2.2 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ 1)
variable {I : List (Char × Char)} (hI : In2 a b l0 x y t0 cs I)
include tb hab hcs h00 hI

theorem Iv.ag {t inp p} (H : Iv a b l0 y t0 cs K R I t inp p) (hs : p.sel = 21 ∨ p.sel = 27) : ∀ z ∈ p.sto p.sel, Ag a b z := fun z hz => by
  rcases hs with e | e <;> rw [e] at hz
  · exact Dh.ag (hd hab) (H.qu.1 z hz)
  · exact (Pp.ag tb hab hcs h00 H.pp).1 z hz
theorem Iv.rng {t inp p} (H : Iv a b l0 y t0 cs K R I t inp p) : ∀ z ∈ p.sto p.sel, z.1.natAbs ≤ 57 ∧ z.2.natAbs ≤ 57 := fun z hz => by
  by_cases e : p.sel = 21 ∨ p.sel = 27
  · have := Iv.ag tb hab hcs h00 hI H e z hz; unfold Ag at this; omega
  · have := H.eq0 _ (fun q => e (.inl q)) (fun q => e (.inr q)) z hz; omega
theorem Iv.zero {t inp p z l} (H : Iv a b l0 y t0 cs K R I t inp p) (e : p.sto p.sel = z :: l) : z.1 = 0 ↔ z.2 = 0 := by
  by_cases h1 : p.sel = 21
  · have := H.qu; rw [← h1, e] at this; exact Dh.zero (hd hab) (this.1 z (by simp))
  by_cases h2 : p.sel = 27
  · have := H.pp; rw [← h2, e] at this; exact Pp.zero tb hab hcs h00 this
  · rw [(H.eq0 _ h1 h2 z (by rw [e]; simp)).1]
/-- 고른 곳의 내용을 l 로 바꾼다. -/
theorem Iv.put {t inp p l} (H : Iv a b l0 y t0 cs K R I t inp p) (h1 : p.sel = 21 → Qg a b l) (h2 : p.sel = 27 → Pp a b l0 y cs K R t l p.la) (h3 : p.sel ≠ 21 → p.sel ≠ 27 → ∀ z ∈ l, z.1 = z.2 ∧ z.1.natAbs ≤ 57) :
    Iv a b l0 y t0 cs K R I t inp (p.put l) := by
  have at_ : ∀ s, (p.put l).sto s = if s = p.sel then l else p.sto s := fun s => rfl
  refine ⟨H.t8, H.ip, fun s e1 e2 => ?_, H.s0, ?_, ?_⟩
  · rw [at_]; split
    · rename_i q; subst q; exact h3 e1 e2
    · exact H.eq0 s e1 e2
  · rw [at_]; split
    · rename_i q; exact h2 q.symm
    · exact H.pp
  · rw [at_]; split
    · rename_i q; exact h1 q.symm
    · exact H.qu
/-- 고른 곳에서 숫자 c 가 없어졌다. (첫 실행에서) -/
def Lz (a b : Nat) (p : PL) (l : List (Int × Int)) : Prop := ∃ c, (c = a ∨ c = b) ∧ ((∃ z ∈ p.sto p.sel, z.1.natAbs = c) ∨ p.sel = 27 ∧ p.la.1.natAbs = c) ∧ (∀ z ∈ l, z.1.natAbs ≠ c) ∧ (p.sel = 27 → p.la.1.natAbs ≠ c)
theorem Iv.tail {t inp p z l} (H : Iv a b l0 y t0 cs K R I t inp p) (e : p.sto p.sel = z :: l) : Iv a b l0 y t0 cs K R I t inp (p.put l) ∨ Lz a b p l := by
  by_cases h1 : p.sel = 21
  · refine .inl (Iv.put tb hab hcs h00 hI H (fun _ => ?_) (fun q => by omega) (fun q => absurd h1 q))
    have := H.qu; rw [← h1, e] at this; exact Qg.tail (hd hab) this
  by_cases h2 : p.sel = 27
  · have := H.pp; rw [← h2, e] at this
    refine (Pp.tail tb hab hcs h00 this).imp (fun q => Iv.put tb hab hcs h00 hI H (fun q => absurd q h1) (fun _ => q) (fun _ q => absurd h2 q)) fun ⟨c, a1, a2, a3, a4⟩ => ⟨c, a1, ?_, a3, fun _ => a4⟩
    rw [e]; exact a2.imp id fun q => ⟨h2, q⟩
  · exact .inl (Iv.put tb hab hcs h00 hI H (fun q => absurd q h1) (fun q => absurd q h2) fun _ _ y hy => H.eq0 _ h1 h2 y (by rw [e]; simp [hy]))
theorem Iv.dup {t inp p z l} (H : Iv a b l0 y t0 cs K R I t inp p) (e : p.sto p.sel = z :: l) : Iv a b l0 y t0 cs K R I t inp (p.put ((if p.sel = 27 then p.la else z) :: z :: l)) := by
  refine Iv.put tb hab hcs h00 hI H (fun h1 => ?_) (fun h2 => ?_) (fun h1 h2 => ?_)
  · have := H.qu; rw [← h1, e] at this; rw [if_neg (by omega)]; exact Qg.dup (hd hab) this
  · have := H.pp; rw [← h2, e] at this; rw [if_pos h2]; exact Pp.dup tb hab hcs h00 this
  · rw [if_neg h2]; intro y hy; exact H.eq0 _ h1 h2 y (by rw [e]; simpa using hy)
theorem Iv.op {t inp p u v l} (H : Iv a b l0 y t0 cs K R I t inp p) (e : p.sto p.sel = u :: v :: l) (h0 : u.1 ≠ 0) :
    Iv a b l0 y t0 cs K R I t inp (p.put (pins p.sel (dv v u) l)) ∨ Lz a b p (pins p.sel (dv v u) l) := by
  by_cases h1 : p.sel = 21
  · have := H.qu; rw [← h1, e] at this
    have E : pins p.sel (dv v u) l = l ++ [dv v u] := if_pos h1
    rw [E]
    refine (Qg.op (hd hab) this h0).imp (fun q => Iv.put tb hab hcs h00 hI H (fun _ => q) (fun q => by omega) (fun q => absurd h1 q)) fun ⟨c, a1, a2, a3⟩ => ⟨c, a1, .inl ?_, a3, fun q => by omega⟩
    rw [e]; exact a2
  have E : pins p.sel (dv v u) l = dv v u :: l := if_neg h1
  rw [E]
  by_cases h2 : p.sel = 27
  · have := H.pp; rw [← h2, e] at this
    refine (Pp.op tb hab hcs h00 this h0).imp (fun q => Iv.put tb hab hcs h00 hI H (fun q => absurd q h1) (fun _ => q) (fun _ q => absurd h2 q)) fun ⟨c, a1, a2, a3, a4⟩ => ⟨c, a1, ?_, a3, fun _ => a4⟩
    rw [e]; exact a2.imp id fun q => ⟨h2, q⟩
  · refine .inl (Iv.put tb hab hcs h00 hI H (fun q => absurd q h1) (fun q => absurd q h2) fun _ _ y hy => ?_)
    have eu := H.eq0 _ h1 h2 u (by rw [e]; simp); have ev := H.eq0 _ h1 h2 v (by rw [e]; simp)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨by show v.1.fdiv u.1 = v.2.fdiv u.2; rw [eu.1, ev.1], (div_small eu.2 ev.2 h0).1⟩
    · exact H.eq0 _ h1 h2 y (by rw [e]; simp [hy])
theorem Pp.mono {t t' l la} (h : Pp a b l0 y cs K R t l la) (h1 : t ≤ t') : Pp a b l0 y cs K R t' l la := by
  rcases h with ⟨h, h'⟩ | ⟨μ, m, h⟩ | ⟨ht, μ, m, h⟩
  · exact .inl ⟨fun z hz => ⟨(h z hz).1, fun q => (h z hz).2 (by omega)⟩, h'.1, fun q => h'.2 (by omega)⟩
  · exact .inr (.inl ⟨μ, by omega, h⟩)
  · exact .inr (.inr ⟨by omega, μ, by omega, h⟩)
/-- 글자 하나를 읽는다. -/
theorem Iv.push {t t' inp inp' p z} (H : Iv a b l0 y t0 cs K R I t inp p) (ht : t ≤ t' ∧ t' ≤ 8) (hip : ∃ pre, inp' = pre ++ I.drop t' ∧ (pre = [] ∨ t' = 0 ∧ ∀ c ∈ pre, c.1 = c.2 ∧ E1 a ((c.1.toNat : Int), (c.1.toNat : Int)) ∧ c.1.toNat ≠ b))
    (hs : t' = 0 ∨ p.sel = 21 ∨ p.sel = 27) (h1 : p.sel = 21 → Qg a b (p.sto 21 ++ [z])) (h2 : p.sel = 27 → Pp a b l0 y cs K R t' (z :: p.sto 27) z) (h3 : p.sel ≠ 21 → p.sel ≠ 27 → z.1 = z.2 ∧ z.1.natAbs ≤ 57) :
    Iv a b l0 y t0 cs K R I t' inp' (p.push z) := by
  have at_ : ∀ s, (p.push z).sto s = if s = p.sel then pins p.sel z (p.sto p.sel) else p.sto s := fun s => rfl
  have la_ : (p.push z).la = if p.sel = 27 then z else p.la := rfl
  refine ⟨⟨by have := H.t8; omega, ht.2⟩, hip, fun s e1 e2 => ?_, hs, ?_, ?_⟩
  · rw [at_]; split
    · rename_i q; subst q; intro u hu
      rcases pins_mem.1 hu with rfl | hu
      · exact h3 e1 e2
      · exact H.eq0 _ e1 e2 u hu
    · exact H.eq0 s e1 e2
  · rw [at_, la_]; split
    · rename_i q; rw [if_pos q.symm, ← q]; exact h2 q.symm
    · rename_i q; rw [if_neg (fun e => q e.symm)]; exact Pp.mono tb hab hcs h00 hI H.pp ht.1
  · rw [at_]; split
    · rename_i q; rw [← q]; exact h1 q.symm
    · exact H.qu
end
end Aheui.Quot
