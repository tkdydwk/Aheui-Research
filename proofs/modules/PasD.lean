import PasC
/-! # `나` 와 통로: 2 4 6 을 어디에 놓든 막힌다
  입력은 7 8 9 2 4 6 0, 7 8 9 4 2 6 0, 7 8 9 2 6 4 0 이다. 앞의 둘을 견주면 2 와 4 가 모두 통로에 놓여야 하고, 그러면 첫째와 셋째를 견주어 6 도 통로에 놓여야 한다. 그러면 첫째 입력에서 4 가 2 를 막는다. -/
set_option linter.unusedSectionVars false
namespace Aheui.Quot
open Wall

/-! ### 큐 -/
def Dh (a b : Nat) (z : Int × Int) : Prop := Eg a b z ∨ Ra a b z ∨ Ra a b (Sw z)
def Qg (a b : Nat) (l : List (Int × Int)) : Prop := (∀ z ∈ l, Dh a b z) ∧ U2 a b (l.map Prod.fst) (l.map Prod.fst)
def Lt (a b : Nat) (l l' : List (Int × Int)) : Prop := ∃ c, (c = a ∨ c = b) ∧ (∃ z ∈ l, z.1.natAbs = c) ∧ ∀ z ∈ l', z.1.natAbs ≠ c
section
variable {a b : Nat} (hab : a = 50 ∧ b = 52 ∨ a = 52 ∧ b = 54) {u v : Int × Int} {l : List (Int × Int)}
include hab
theorem Dh.ag {z} (h : Dh a b z) : Ag a b z := by
  rcases h with h | h | h
  · exact Eg.ag hab h
  · exact Ra.ag hab h
  · exact Ag.sw hab (Ra.ag hab h)
theorem Dh.zero {z} (h : Dh a b z) : z.1 = 0 ↔ z.2 = 0 := by
  rcases h with h | h | h
  · rw [h.1]
  · have := Ra.ne0 hab h; omega
  · have := Ra.ne0 hab h; unfold Sw at this; simp only at this; omega
theorem Qg.tail (h : Qg a b (v :: l)) : Qg a b l := ⟨fun z hz => h.1 z (by simp [hz]), U2.tail (x := v.1) h.2⟩
theorem Qg.dup (h : Qg a b (v :: l)) : Qg a b (v :: v :: l) := ⟨fun z hz => h.1 z (by simpa using hz), U2.dup (x := v.1) h.2⟩
theorem Qg.add {z} (h : Qg a b l) (hz : Eg a b z) : Qg a b (l ++ [z]) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with q | q
    · exact h.1 y q
    · rw [List.mem_singleton.1 q]; exact .inl hz
  · rw [List.map_append]
    refine U2.ins (t := l.map Prod.fst) (u := []) (z := z.1) (by rw [List.append_nil]; exact h.2) ?_
    obtain ⟨_, _, c, d⟩ := hz
    exact fun e => e.elim c d
/-- 큐에 없는 숫자를 넣는다. -/
theorem Qg.new {z} (h : Qg a b l) (hz : Dh a b z) (hn : ∀ y ∈ l, y.1.natAbs ≠ z.1.natAbs) : Qg a b (l ++ [z]) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with q | q
    · exact h.1 y q
    · rw [List.mem_singleton.1 q]; exact hz
  · obtain ⟨i, p, R, h1, h2, h3, h4⟩ := h.2
    have hR : cn z.1.natAbs R = 0 := cn_zero.2 fun x hx => by
      have : x ∈ l.map Prod.fst := by rw [h1]; exact List.mem_append_right _ hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 this
      exact hn y hy
    have e : ∀ c : Nat, cn c R ≤ 1 → cn c (R ++ [z.1]) ≤ 1 := fun c hc => by
      rw [cn_app, cn_cons, show cn c [] = 0 from rfl]
      by_cases q : z.1.natAbs = c
      · rw [q] at hR; rw [hR, if_pos q]; omega
      · rw [if_neg q]; omega
    refine ⟨i, p, R ++ [z.1], by rw [List.map_append, h1]; simp, h2.imp id fun ⟨a, R', b⟩ => ⟨by simp at a ⊢; omega, R' ++ [z.1], by rw [b]; rfl⟩, e _ h3, e _ h4⟩
theorem dh_big {z} (h : Dh a b z) (hd : z.1.natAbs = a ∨ z.1.natAbs = b) : z.1 = a ∧ z.2 = b ∨ z.1 = -a ∧ z.2 = -b ∨ z.1 = b ∧ z.2 = a ∨ z.1 = -b ∧ z.2 = -a := by
  rcases h with q | q | q
  · unfold Eg at q; omega
  · rcases q with rfl | rfl <;> simp
  · unfold Ra Sw at q; simp only [Prod.mk.injEq] at q; omega
theorem dh_mk {z : Int × Int} (h : z.1 = a ∧ z.2 = b ∨ z.1 = -a ∧ z.2 = -b ∨ z.1 = b ∧ z.2 = a ∨ z.1 = -b ∧ z.2 = -a) : Dh a b z := by
  right; unfold Ra Sw; obtain ⟨x, y⟩ := z; simp only [Prod.mk.injEq] at h ⊢; omega
theorem dh_eq (hu : Dh a b u) (hv : Dh a b v) (du : u.1.natAbs = a ∨ u.1.natAbs = b) (e : u.1 = v.1) : u.2 = v.2 := by
  have h1 := dh_big hab hu du; have h2 := dh_big hab hv (by rw [← e]; exact du)
  clear hu hv du
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega
theorem Qg.op (h : Qg a b (u :: v :: l)) (h0 : u.1 ≠ 0) : Qg a b (l ++ [dv v u]) ∨ Lt a b (u :: v :: l) (l ++ [dv v u]) := by
  have hu := h.1 u (by simp); have hv := h.1 v (by simp)
  have ab : 50 ≤ a ∧ 50 ≤ b := by omega
  have au : u.1.natAbs ≤ 57 ∧ u.2.natAbs ≤ 57 := ⟨(Dh.ag hab hu).1, (Dh.ag hab hu).2.1⟩
  have av : v.1.natAbs ≤ 57 ∧ v.2.natAbs ≤ 57 := ⟨(Dh.ag hab hv).1, (Dh.ag hab hv).2.1⟩
  have lose : ∀ c, (c = a ∨ c = b) → u.1 ≠ v.1 → (u.1.natAbs = c ∨ v.1.natAbs = c) → u.1.natAbs ≠ 1 → Lt a b (u :: v :: l) (l ++ [dv v u]) := fun c hc hne huv h1 => by
    have cnt := U2.two (p := u.1) (q := v.1) h.2 hne
    have cc : cn c (u.1 :: v.1 :: l.map Prod.fst) ≤ 1 := by rcases hc with rfl | rfl; exact cnt.1; exact cnt.2
    rw [cn_cons, cn_cons] at cc
    refine ⟨c, hc, ?_, fun z hz => ?_⟩
    · rcases huv with q | q
      · exact ⟨u, by simp, q⟩
      · exact ⟨v, by simp, q⟩
    · rcases List.mem_append.1 hz with q | q
      · refine (cn_zero (x := c) (S := l.map Prod.fst)).1 ?_ z.1 (List.mem_map_of_mem q)
        rcases huv with r | r <;> rw [if_pos r] at cc <;> omega
      · rw [List.mem_singleton.1 q]
        have := dv_big au.1 av.1 h0 h1
        have hc' : 50 ≤ c := by rcases hc with rfl | rfl; exact ab.1; exact ab.2
        show (v.1.fdiv u.1).natAbs ≠ c; clear hc huv cc cnt hab au av; omega
  have tt : Qg a b l := Qg.tail hab (Qg.tail hab h)
  by_cases du : u.1.natAbs = a ∨ u.1.natAbs = b
  · by_cases e : u.1 = v.1
    · left
      refine Qg.add hab tt ?_
      have e2 : u.2 = v.2 := dh_eq hab hu hv du e
      have r1 : v.1.fdiv u.1 = 1 := by rw [e]; exact dv_self av.1 (by omega)
      have r2 : v.2.fdiv u.2 = 1 := by rw [e2]; exact dv_self av.2 (fun q => h0 (e.trans ((Dh.zero hab hv).2 q)))
      show Eg a b (v.1.fdiv u.1, v.2.fdiv u.2)
      rw [r1, r2]; exact ⟨rfl, (by decide : (1 : Int).natAbs ≤ 57), by show 1 ≠ a; omega, by show 1 ≠ b; omega⟩
    · exact .inr (lose _ du e (.inl rfl) (by omega))
  · have eu : Eg a b u := by
      rcases hu with q | q | q
      · exact q
      · have := Ra.ne0 hab q; omega
      · have := Ra.ne0 hab q; unfold Sw at this; simp only at this; omega
    by_cases dv' : v.1.natAbs = a ∨ v.1.natAbs = b
    · have ne : u.1 ≠ v.1 := fun e => du (by rw [e]; exact dv')
      by_cases h1 : u.1.natAbs = 1
      · left
        have cnt := U2.two (p := u.1) (q := v.1) h.2 ne
        rw [cn_cons, cn_cons, cn_cons, cn_cons] at cnt
        have big := dh_big hab hv dv'
        have hz : (dv v u).1.natAbs = v.1.natAbs ∧ Dh a b (dv v u) := by
          have p1 : u.1 = 1 ∧ u.2 = 1 ∨ u.1 = -1 ∧ u.2 = -1 := by have := eu.1; omega
          rcases p1 with ⟨p, q⟩ | ⟨p, q⟩
          · have : dv v u = v := by show (v.1.fdiv u.1, v.2.fdiv u.2) = v; rw [p, q, (dv_one av.1).1, (dv_one av.2).1]
            rw [this]; exact ⟨rfl, hv⟩
          · have : dv v u = (-v.1, -v.2) := by show (v.1.fdiv u.1, v.2.fdiv u.2) = _; rw [p, q, (dv_one av.1).2, (dv_one av.2).2]
            rw [this]; refine ⟨by show (-v.1).natAbs = _; omega, dh_mk hab ?_⟩
            clear hu hv au av cnt lose tt h; simp only
            rcases big with ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r, r'] <;> omega
        refine Qg.new hab tt hz.2 fun y hy => ?_
        rw [hz.1]
        rcases dv' with q | q
        · have := cnt.1; rw [if_pos (show v.1.natAbs = (a : Int).natAbs from q)] at this
          have := (cn_zero (x := (a : Int).natAbs) (S := l.map Prod.fst)).1 (by omega) y.1 (List.mem_map_of_mem hy)
          rw [q]; exact this
        · have := cnt.2; rw [if_pos (show v.1.natAbs = (b : Int).natAbs from q)] at this
          have := (cn_zero (x := (b : Int).natAbs) (S := l.map Prod.fst)).1 (by omega) y.1 (List.mem_map_of_mem hy)
          rw [q]; exact this
      · exact .inr (lose _ dv' ne (.inr rfl) h1)
    · have ev : Eg a b v := by
        rcases hv with q | q | q
        · exact q
        · have := Ra.ne0 hab q; omega
        · have := Ra.ne0 hab q; unfold Sw at this; simp only at this; omega
      exact .inl (Qg.add hab tt (Eg.dv eu ev h0 (by omega)))
end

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
  · exact Dh.ag hab (H.qu.1 z hz)
  · exact (Pp.ag tb hab hcs h00 H.pp).1 z hz
theorem Iv.rng {t inp p} (H : Iv a b l0 y t0 cs K R I t inp p) : ∀ z ∈ p.sto p.sel, z.1.natAbs ≤ 57 ∧ z.2.natAbs ≤ 57 := fun z hz => by
  by_cases e : p.sel = 21 ∨ p.sel = 27
  · have := Iv.ag tb hab hcs h00 hI H e z hz; unfold Ag at this; omega
  · have := H.eq0 _ (fun q => e (.inl q)) (fun q => e (.inr q)) z hz; omega
theorem Iv.zero {t inp p z l} (H : Iv a b l0 y t0 cs K R I t inp p) (e : p.sto p.sel = z :: l) : z.1 = 0 ↔ z.2 = 0 := by
  by_cases h1 : p.sel = 21
  · have := H.qu; rw [← h1, e] at this; exact Dh.zero hab (this.1 z (by simp))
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
    have := H.qu; rw [← h1, e] at this; exact Qg.tail hab this
  by_cases h2 : p.sel = 27
  · have := H.pp; rw [← h2, e] at this
    refine (Pp.tail tb hab hcs h00 this).imp (fun q => Iv.put tb hab hcs h00 hI H (fun q => absurd q h1) (fun _ => q) (fun _ q => absurd h2 q)) fun ⟨c, a1, a2, a3, a4⟩ => ⟨c, a1, ?_, a3, fun _ => a4⟩
    rw [e]; exact a2.imp id fun q => ⟨h2, q⟩
  · exact .inl (Iv.put tb hab hcs h00 hI H (fun q => absurd q h1) (fun q => absurd q h2) fun _ _ y hy => H.eq0 _ h1 h2 y (by rw [e]; simp [hy]))
theorem Iv.dup {t inp p z l} (H : Iv a b l0 y t0 cs K R I t inp p) (e : p.sto p.sel = z :: l) : Iv a b l0 y t0 cs K R I t inp (p.put ((if p.sel = 27 then p.la else z) :: z :: l)) := by
  refine Iv.put tb hab hcs h00 hI H (fun h1 => ?_) (fun h2 => ?_) (fun h1 h2 => ?_)
  · have := H.qu; rw [← h1, e] at this; rw [if_neg (by omega)]; exact Qg.dup hab this
  · have := H.pp; rw [← h2, e] at this; rw [if_pos h2]; exact Pp.dup tb hab hcs h00 this
  · rw [if_neg h2]; intro y hy; exact H.eq0 _ h1 h2 y (by rw [e]; simpa using hy)
theorem Iv.op {t inp p u v l} (H : Iv a b l0 y t0 cs K R I t inp p) (e : p.sto p.sel = u :: v :: l) (h0 : u.1 ≠ 0) :
    Iv a b l0 y t0 cs K R I t inp (p.put (pins p.sel (dv v u) l)) ∨ Lz a b p (pins p.sel (dv v u) l) := by
  by_cases h1 : p.sel = 21
  · have := H.qu; rw [← h1, e] at this
    have E : pins p.sel (dv v u) l = l ++ [dv v u] := if_pos h1
    rw [E]
    refine (Qg.op hab this h0).imp (fun q => Iv.put tb hab hcs h00 hI H (fun _ => q) (fun q => by omega) (fun q => absurd h1 q)) fun ⟨c, a1, a2, a3⟩ => ⟨c, a1, .inl ?_, a3, fun q => by omega⟩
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
