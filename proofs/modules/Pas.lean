import PasD
/-! # 산술이 `나` 뿐이면 통로를 골라 써도 풀이가 아니다 -/
set_option linter.unusedSectionVars false
namespace Aheui.Quot
open Wall

section
variable {w : Int → Int} {g : List (List Char)} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osd 27 (fetch g k))
include hw hok
/-- 필요한 숫자를 버리면 끝낼 수 없다. -/
theorem loseP {m m1 : Mem} {o n k T c} (S : Sg m) (hm : Md 27 m o m1) (hc : isW c = true) (h1 : ∃ v, At m m.sel v ∧ v.natAbs = c) (h2 : ∀ v, At m1 m.sel v → v.natAbs ≠ c)
    (ev : eval w g n k m1 = some T) (hT : ∃ d ∈ T, d.toNat = c) : False := by
  obtain ⟨d, d1, rfl⟩ := hT
  obtain ⟨v0, a0, b0⟩ := h1
  have h48 : 48 ≤ d.toNat := by rw [isW_iff] at hc; omega
  have S1 := S.step hm
  refine goneP hw hok (z0 := 0) (by decide) (p := d) h48 _ _ _ _ S1.rg S1.ip (fun s v hv q => ?_) (fun hd => S.fr d (hm.inp d hd) hc _ v0 a0 b0) ev (by rw [isW_iff] at hc; omega) d1
  exfalso
  by_cases e : s = m.sel
  · subst e; exact h2 v hv q
  · rcases hm.at S.rg hv with ⟨v', a, b⟩ | a | ⟨c, _, _, _, a, _⟩
    · exact e (S.lc _ _ v' v0 a a0 (by rw [b, q]; exact hc) (by omega))
    · omega
    · exact e a

variable {a b l0 x y t0 : Nat} {cs : List (Nat × Int)} {K : Ky → Prop} {R : Ky → Ky → Prop} (tb : Tb a b l0 cs K R) (hab : a = 50 ∧ b = 52 ∨ a = 52 ∧ b = 54) (hcs : ∀ c ∈ cs, Eg a b (c.2, c.2))
variable (h00 : ∀ {u : Ky}, R (l0, a, b) u → u.1 ≤ l0 → u.2 = ((a : Int), (b : Int)) ∨ u.2.1 = u.2.2 ∧ 0 ≤ u.2.1 ∧ u.2.1 ≤ 1)
variable {I : List (Char × Char)} (hI : In2 a b l0 x y t0 cs I)
include tb hab hcs h00 hI

theorem pasG : ∀ n n' k t inp p m m' T T' v v', Iv a b l0 y t0 cs K R I t inp p → Pk Prod.fst Prod.fst inp p m → Pk Prod.snd Prod.snd inp p m' → Sg m → (('0', '0') ∈ inp → ∃ T0, T = '0' :: T0) →
    T ++ nlv v = T' ++ nlv v' → (∀ c ∈ T, c.toNat ≤ 57) → (∃ d ∈ T, d.toNat = a) → (∃ d ∈ T, d.toNat = b) → eval w g n k m = some T → eval w g n' k m' = some T' → t ≤ y ∧ Rs w g a b l0 x y t0 cs K R I k m T := by
  intro n; induction n with
  | zero => intro n' k t inp p m m' T T' v v' _ _ _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro n' k t inp p m m' T T' v v' H pj pj' S h0 hT hc hA hB h h'
    rcases n' with _ | n'
    · cases h'
    have wa : isW a = true := by rw [isW_iff]; omega
    have wb : isW b = true := by rw [isW_iff]; omega
    have xy := hI.xy
    have go : ∀ {op f t1 inp1 p1 m1 m1'}, fetch g k = op → exec w op m = .ok f [] m1 → exec w op m' = .ok f [] m1' → Md 27 m [] m1 → t ≤ t1 → (('0', '0') ∈ inp1 → ('0', '0') ∈ inp) → Iv a b l0 y t0 cs K R I t1 inp1 p1 →
        Pk Prod.fst Prod.fst inp1 p1 m1 → Pk Prod.snd Prod.snd inp1 p1 m1' → t ≤ y ∧ Rs w g a b l0 x y t0 cs K R I k m T :=
      fun {op f t1 inp1 p1 m1 m1'} e e1 e2 hm ht hz H1 q q' => by
        obtain ⟨z, r1, r2⟩ := evo e1 e h; obtain ⟨z', r1', r2'⟩ := evo e2 e h'
        rw [List.nil_append] at r2 r2'; subst r2; subst r2'
        obtain ⟨s1, n1, k1, m2, p2, t2, a1, a2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ H1 q q' (S.step hm) (fun h => h0 (hz h)) hT hc hA hB r1 r1'
        exact ⟨by omega, n1, k1, m2, p2, t2, .step (by rw [e]; exact e1) a1, a2⟩
    have same : ∀ {op f}, fetch g k = op → exec w op m = .ok f [] m → exec w op m' = .ok f [] m' → t ≤ y ∧ Rs w g a b l0 x y t0 cs K R I k m T := fun e e1 e2 => go e e1 e2 .id (Nat.le_refl _) id H pj pj'
    have a1 : ∀ {l}, p.sto p.sel = l → m.sto m.sel = l.map Prod.fst := fun e => by rw [pj.st, pj.sl, e]
    have a2 : ∀ {l}, p.sto p.sel = l → m'.sto m'.sel = l.map Prod.snd := fun e => by rw [pj'.st, pj'.sl, e]
    -- 숫자가 없어진 걸음
    have die : ∀ {l f}, Lz a b p l → exec w (fetch g k) m = .ok f [] (m.set m.sel (l.map Prod.fst)) → Md 27 m [] (m.set m.sel (l.map Prod.fst)) → False := fun {l f} hl e1 hm => by
      obtain ⟨z, r1, r2⟩ := evo e1 rfl h; rw [List.nil_append] at r2; subst r2
      obtain ⟨c, c1, c2, c3, c4⟩ := hl
      refine loseP hw hok (c := c) S hm (by rcases c1 with rfl | rfl; exact wa; exact wb) ?_ (fun v hv => ?_) r1 (by rcases c1 with rfl | rfl; exact hA; exact hB)
      · rcases c2 with ⟨z, z1, z2⟩ | ⟨z1, z2⟩
        · exact ⟨z.1, .inl (by rw [a1 rfl]; exact List.mem_map_of_mem z1), z2⟩
        · exact ⟨p.la.1, .inr ⟨pj.sl.trans z1, pj.la.symm⟩, z2⟩
      · rcases hv with hv | ⟨h27, hv⟩
        · rw [set_at, if_pos rfl] at hv; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv; exact c3 z hz
        · have hv' : v = m.last := hv
          rw [hv', pj.la]; exact c4 (pj.sl.symm.trans h27)
    have selj : ∀ s, s = 21 ∨ s = 27 → fetch g k = .sel s → t ≤ y ∧ Rs w g a b l0 x y t0 cs K R I k m T := fun s hs e =>
      go (f := true) (t1 := t) (p1 := { p with sel := s }) (m1 := { m with sel := s }) (m1' := { m' with sel := s }) e rfl rfl (.sel hs) (Nat.le_refl _) id ⟨H.t8, H.ip, H.eq0, .inr hs, H.pp, H.qu⟩ ⟨rfl, pj.st, pj.la, pj.ip⟩ ⟨rfl, pj'.st, pj'.la, pj'.ip⟩
    rcases hok k with e | e | e | e | e | e | e | e | e | e
    · exact same (f := true) e rfl rfl
    · simp only [eval, e, exec] at h; cases h; obtain ⟨_, q, _⟩ := hA; cases q
    · -- 맣
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · obtain ⟨r, r1, r2⟩ := evo (f := true) (o := [chr z.1]) (m1 := m.set m.sel (l.map Prod.fst)) (by simp only [exec, a1 hl]; rfl) e h
        obtain ⟨r', r1', r2'⟩ := evo (f := true) (o := [chr z.2]) (m1 := m'.set m'.sel (l.map Prod.snd)) (by simp only [exec, a2 hl]; rfl) e h'
        subst r2; subst r2'
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hT
        have rg := Iv.rng tb hab hcs h00 hI H z (by rw [hl]; simp)
        have c57 := hc (chr z.1) (by simp)
        have x1 : z.1 = (chr z.1).toNat := chr_code (by omega) rfl
        have x2 : z.2 = (chr z.1).toNat := chr_code (by omega) hT.1.symm
        have hm : Md 27 m [chr z.1] (m.set m.sel (l.map Prod.fst)) := .pr (a1 hl)
        have atz : At m m.sel z.1 := .inl (by rw [a1 hl]; simp)
        by_cases h00' : ('0', '0') ∈ inp
        · obtain ⟨T0, q⟩ := h0 h00'
          have q := (List.cons.inj q).1
          have : ('0' : Char) ∈ m.inp := by rw [pj.ip]; exact List.mem_map.2 ⟨_, h00', rfl⟩
          exact absurd (by rw [x1, q]; rfl) (S.fr '0' this (by decide) _ _ atz)
        have hty : ¬ t ≤ y := fun q => h00' (by
          obtain ⟨pre, e1, _⟩ := H.ip; rw [e1]; exact List.mem_append_right _ (hI.z0 t q))
        have hs : p.sel = 21 ∨ p.sel = 27 := by have := H.s0; omega
        have az := Iv.ag tb hab hcs h00 hI H hs z (by rw [hl]; simp)
        have nd : z.1.natAbs ≠ a ∧ z.1.natAbs ≠ b := by unfold Ag at az; omega
        have keep : ∀ {c}, z.1.natAbs ≠ c → (∃ d ∈ [chr z.1] ++ r, d.toNat = c) → ∃ d ∈ r, d.toNat = c := fun h1 ⟨d, h2, h3⟩ => by
          rcases List.mem_cons.1 h2 with rfl | h2
          · omega
          · exact ⟨d, h2, h3⟩
        rcases Iv.tail tb hab hcs h00 hI H hl with q | ⟨c, c1, c2, c3, c4⟩
        · exact absurd (ih _ _ _ _ _ _ _ _ _ _ _ q pj.set pj'.set (S.step hm) (fun h => absurd h h00') hT.2 (fun c h => hc c (by simp [h])) (keep nd.1 hA) (keep nd.2 hB) r1 r1').1 hty
        · rw [hl] at c2
          rcases c2 with ⟨u, u1, u2⟩ | ⟨u1, u2⟩
          · rcases List.mem_cons.1 u1 with rfl | u1
            · omega
            · exact absurd u2 (c3 u u1)
          · exact absurd u2 (c4 u1)
    · -- 마
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · have e1 : exec w .pop m = .ok true [] (m.set m.sel (l.map Prod.fst)) := by simp only [exec, a1 hl]; rfl
        rcases Iv.tail tb hab hcs h00 hI H hl with q | q
        · exact go e e1 (by simp only [exec, a2 hl]; rfl) (.pop (a1 hl)) (Nat.le_refl _) id q pj.set pj'.set
        · exact (die q (by rw [e]; exact e1) (.pop (a1 hl))).elim
    · -- ㅊ
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · have e1 : exec w .br m = .ok (decide (z.1 ≠ 0)) [] (m.set m.sel (l.map Prod.fst)) := by simp only [exec, a1 hl]; rfl
        have e2 : exec w .br m' = .ok (decide (z.1 ≠ 0)) [] (m'.set m'.sel (l.map Prod.snd)) := by
          rw [show decide (z.1 ≠ 0) = decide (z.2 ≠ 0) from decide_eq_decide.2 (not_congr (Iv.zero tb hab hcs h00 hI H hl))]; simp only [exec, a2 hl]; rfl
        rcases Iv.tail tb hab hcs h00 hI H hl with q | q
        · exact go e e1 e2 (.pop (a1 hl)) (Nat.le_refl _) id q pj.set pj'.set
        · exact (die q (by rw [e]; exact e1) (.pop (a1 hl))).elim
    · -- 밯
      obtain ⟨pre, ei, hpre⟩ := H.ip
      -- 짝 (c.1, c.2) 를 읽는 걸음
      have rdc : ∀ (c : Char × Char) r, inp = c :: r → ∀ z : Int × Int, z = ((c.1.toNat : Int), (c.2.toNat : Int)) →
          exec w .readChr m = .ok true [] ({ m with inp := r.map Prod.fst }.push m.sel z.1) ∧ exec w .readChr m' = .ok true [] ({ m' with inp := r.map Prod.snd }.push m'.sel z.2) ∧ Md 27 m [] ({ m with inp := r.map Prod.fst }.push m.sel z.1) := fun c r e1 z hz => by
        have i1 := pj.ip; have i2 := pj'.ip; rw [e1] at i1 i2
        refine ⟨by simp only [exec, i1, List.map_cons, hz], by simp only [exec, i2, List.map_cons, hz], ?_⟩
        rw [hz]; exact .rd i1
      -- 읽어서 통로의 숫자가 없어진 걸음
      have dieR : ∀ {z i0}, p.sel = 27 → Lq a b (p.sto 27) p.la (z :: p.sto 27) z → exec w .readChr m = .ok true [] (({ m with inp := i0 } : Mem).push m.sel z.1) → Md 27 m [] (({ m with inp := i0 } : Mem).push m.sel z.1) → False := fun {z i0} s27 hl e1 hm => by
        obtain ⟨r, r1, r2⟩ := evo e1 e h; rw [List.nil_append] at r2; subst r2
        obtain ⟨c, c1, c2, c3, c4⟩ := hl
        have m27 : m.sel = 27 := pj.sl.trans s27
        refine loseP hw hok (c := c) S hm (by rcases c1 with rfl | rfl; exact wa; exact wb) ?_ (fun v hv => ?_) r1 (by rcases c1 with rfl | rfl; exact hA; exact hB)
        · rcases c2 with ⟨u, u1, u2⟩ | u2
          · exact ⟨u.1, .inl (by rw [a1 rfl, s27]; exact List.mem_map_of_mem u1), u2⟩
          · exact ⟨p.la.1, .inr ⟨m27, pj.la.symm⟩, u2⟩
        · rcases hv with hv | ⟨_, hv⟩
          · rw [push_at, if_pos rfl] at hv
            rcases in_ins.1 hv with q | q
            · rw [q]; exact c4
            · have q' : v ∈ m.sto m.sel := q
              rw [a1 rfl, s27] at q'; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 q'; exact c3 u (by simp [hu])
          · have hv' : v = if m.sel = 27 then z.1 else m.last := hv
            rw [hv', if_pos m27]; exact c4
      -- 아직 읽지 않은 숫자는 없다
      have fresh : ∀ {c : Char}, c ∈ m.inp → isW c.toNat = true → (∀ s, ∀ u ∈ p.sto s, u.1.natAbs ≠ c.toNat) ∧ p.la.1.natAbs ≠ c.toNat := fun {c} h1 h2 =>
        ⟨fun s u hu => S.fr c h1 h2 s _ (.inl (by rw [pj.st]; exact List.mem_map_of_mem hu)), S.fr c h1 h2 27 _ (.inr ⟨rfl, pj.la.symm⟩)⟩
      have noU : ∀ {μ}, (∃ c ∈ m.inp, c.toNat = a) → Ps a b l0 cs K R μ (p.sto 27) p.la → False := fun ⟨c, h1, h2⟩ hP => by
        have f := fresh h1 (by rw [h2]; exact wa)
        rcases Ps.has tb hab hP with ⟨u, u1, u2⟩ | u2
        · exact f.1 _ u u1 (by rw [h2]; exact (Ra.ne0 (hd hab) u2).2.2.1)
        · exact f.2 (by rw [h2]; exact (Ra.ne0 (hd hab) u2).2.2.1)
      have t8 := H.t8
      rcases pre with _ | ⟨c, pre⟩
      · rw [List.nil_append] at ei
        by_cases h8 : t = 8
        · subst h8
          rw [hI.e8] at ei
          have i1 : m.inp = [] := by rw [pj.ip, ei]; rfl
          have i2 : m'.inp = [] := by rw [pj'.ip, ei]; rfl
          have hs : p.sel = 21 ∨ p.sel = 27 := by have := H.s0; omega
          have e1 : exec w .readChr m = .ok true [] (({ m with inp := m.inp } : Mem).push m.sel (-1)) := by simp only [exec, i1]
          have e2 : exec w .readChr m' = .ok true [] (({ m' with inp := m'.inp } : Mem).push m'.sel (-1)) := by simp only [exec, i2]
          have hm : Md 27 m [] (({ m with inp := m.inp } : Mem).push m.sel (-1)) := .eof i1
          have fin : (p.sel = 27 → Pp a b l0 y cs K R 8 ((-1, -1) :: p.sto 27) (-1, -1)) → t0 ≤ 8 → 8 ≤ y ∧ Rs w g a b l0 x y t0 cs K R I k m T := fun hP _ =>
            go (t1 := 8) (inp1 := inp) (p1 := p.push (-1, -1)) e e1 e2 hm (Nat.le_refl _) id
              (Iv.push tb hab hcs h00 hI H ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨[], by rw [ei, hI.e8]; rfl, .inl rfl⟩ (.inr hs) (fun _ => Qg.add (hd hab) H.qu (hcs _ hI.e9)) hP (fun q q' => by omega)) (pj.push pj.ip) (pj'.push pj'.ip)
          by_cases s27 : p.sel = 27
          · rcases Pp.rd (t' := 8) (μ' := 9) (c := -1) tb hab hcs h00 H.pp (.inr ⟨rfl, rfl, rfl⟩) (by omega) hI.e9 (fun q => by omega) with q | q
            · exact fin (fun _ => q) t8.1
            · exact (dieR (z := (-1, -1)) s27 q e1 hm).elim
          · exact fin (fun q => absurd q s27) t8.1
        · obtain ⟨c, c0, cs_⟩ := hI.at_ t t8.1 (by omega)
          rw [c0] at ei
          obtain ⟨e1, e2, hm⟩ := rdc c _ ei _ rfl
          have cin : c.1 ∈ m.inp := by rw [pj.ip, ei]; simp
          have fin : ∀ {z}, z = ((c.1.toNat : Int), (c.2.toNat : Int)) → (p.sel = 21 ∨ p.sel = 27) → (p.sel = 21 → Qg a b (p.sto 21 ++ [z])) → (p.sel = 27 → Pp a b l0 y cs K R (t+1) (z :: p.sto 27) z) → t ≤ y ∧ Rs w g a b l0 x y t0 cs K R I k m T := fun {z} hz hs h1 h2 => by
            subst hz
            exact go (t1 := t+1) (inp1 := I.drop (t+1)) (p1 := p.push _) e e1 e2 hm (by omega) (fun q => by rw [ei]; exact List.mem_cons_of_mem _ q)
              (Iv.push tb hab hcs h00 hI H ⟨by omega, by omega⟩ ⟨[], rfl, .inl rfl⟩ (.inr hs) h1 h2 (fun q q' => by omega)) (pj.push rfl) (pj'.push rfl)
          rcases cs_ with ⟨tx, ca, cb⟩ | ⟨ty, ca, cb⟩ | ⟨tx, ty, xt, ce, cE, cc⟩
          · -- 첫 숫자
            have fr := fresh cin (by rw [ca]; exact wa)
            rw [ca] at fr
            by_cases hs : p.sel = 21 ∨ p.sel = 27
            · refine fin (z := ((a : Int), (b : Int))) (by rw [ca, cb]) hs (fun _ => Qg.new (hd hab) H.qu (.inr (.inl (.inl rfl))) (fr.1 21)) fun _ => ?_
              rcases H.pp with ⟨q, _⟩ | ⟨μ, _, q⟩ | ⟨q, _⟩
              · refine .inr (.inl ⟨l0, by omega, .inl ⟨rfl, rfl, .inr ⟨l0, .base (Nat.le_refl _) (tb.rt tb.root rfl) (.inl rfl) fun d hd => (q d hd).2 (by omega)⟩⟩⟩)
              · exact (noU ⟨c.1, cin, ca⟩ q).elim
              · omega
            · refine ⟨by omega, n, k, m, p, t, .refl, h, e, ?_, ?_, S, .inl ⟨tx, fun q => hs (.inl q), fun q => hs (.inr q)⟩⟩
              · rw [c0, ← ei]; exact pj
              · rw [c0, ← ei]; exact H
          · -- 둘째 숫자
            have fr := fresh cin (by rw [ca]; exact wb)
            rw [ca] at fr
            have hs : p.sel = 21 ∨ p.sel = 27 := by have := H.s0; omega
            have go2 := fin (z := ((b : Int), (a : Int))) (by rw [ca, cb]) hs (fun _ => Qg.new (hd hab) H.qu (.inr (.inr (.inl rfl))) (fr.1 21))
            by_cases s27 : p.sel = 27
            · rcases H.pp with ⟨q, _⟩ | ⟨μ, m1, q⟩ | ⟨q, _⟩
              · refine go2 fun _ => .inr (.inr ⟨by omega, l0, by omega, .inl ⟨rfl, rfl, .inr ⟨l0, .base (Nat.le_refl _) (tb.rt tb.root rfl) (.inl rfl) fun d hd => ?_⟩⟩⟩)
                obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
                have := (q u hu).2 (by omega); unfold E1 at this ⊢; unfold Sw; simp only; omega
              · refine ⟨by omega, n, k, m, p, t, .refl, h, e, ?_, ?_, S, .inr ⟨ty, s27, μ, by omega, q⟩⟩
                · rw [c0, ← ei]; exact pj
                · rw [c0, ← ei]; exact H
              · omega
            · exact go2 fun q => absurd q s27
          · -- 같은 글자
            have hs : p.sel = 21 ∨ p.sel = 27 := by have := H.s0; omega
            have go2 := fin (z := ((c.1.toNat : Int), (c.1.toNat : Int))) (by rw [← ce]) hs (fun _ => Qg.add (hd hab) H.qu (hcs _ cc))
            by_cases s27 : p.sel = 27
            · rcases Pp.rd (t' := t+1) (μ' := t+1) tb hab hcs h00 H.pp (.inl ⟨by omega, rfl, rfl⟩) (by omega) cc (fun q => cE (by omega)) with q | q
              · exact go2 fun _ => q
              · exact (dieR (z := ((c.1.toNat : Int), (c.1.toNat : Int))) s27 q e1 hm).elim
            · exact go2 fun q => absurd q s27
      · -- 숫자보다 앞에 있는 글자
        rw [List.cons_append] at ei
        rcases hpre with q | ⟨rfl, hp⟩
        · cases q
        obtain ⟨p1, p2, p3⟩ := hp c (by simp)
        obtain ⟨e1, e2, hm⟩ := rdc c _ ei _ rfl
        have hE : Eg a b ((c.1.toNat : Int), (c.1.toNat : Int)) := E1.eg hab p2 p3
        have e2' : ((c.1.toNat : Int), (c.2.toNat : Int)) = ((c.1.toNat : Int), (c.1.toNat : Int)) := by rw [← p1]
        rw [e2'] at e1 e2 hm
        refine go (t1 := 0) (inp1 := pre ++ I.drop 0) (p1 := p.push ((c.1.toNat : Int), (c.1.toNat : Int))) e e1 e2 hm (Nat.le_refl _) (fun q => by rw [ei]; exact List.mem_cons_of_mem _ q)
          (Iv.push tb hab hcs h00 hI H ⟨Nat.le_refl _, by omega⟩ ⟨pre, rfl, .inr ⟨rfl, fun d hd => hp d (by simp [hd])⟩⟩ (.inl rfl) (fun _ => Qg.add (hd hab) H.qu hE) (fun _ => ?_) (fun _ _ => ⟨rfl, hE.2.1⟩)) (pj.push rfl) (pj'.push rfl)
        rcases H.pp with ⟨q, _⟩ | ⟨μ, m1, q⟩ | ⟨q, _⟩
        · refine .inl ⟨fun u hu => ?_, hE, fun _ => p2⟩
          rcases List.mem_cons.1 hu with rfl | hu
          · exact ⟨hE, fun _ => p2⟩
          · exact q u hu
        · have := Ps.low tb hab q; omega
        · omega
    · -- ㅃ
      rcases hl : p.sto p.sel with _ | ⟨z, l⟩
      · exact same (f := false) e (by simp only [exec, a1 hl]; rfl) (by simp only [exec, a2 hl]; rfl)
      · have E1 : m.set m.sel (((if p.sel = 27 then p.la else z) :: z :: l).map Prod.fst) = m.set m.sel ((if m.sel = 27 then m.last else z.1) :: z.1 :: l.map Prod.fst) := by rw [pj.sl, pj.la]; split <;> rfl
        have E2 : m'.set m'.sel (((if p.sel = 27 then p.la else z) :: z :: l).map Prod.snd) = m'.set m'.sel ((if m'.sel = 27 then m'.last else z.2) :: z.2 :: l.map Prod.snd) := by rw [pj'.sl, pj'.la]; split <;> rfl
        refine go (f := true) e ?_ ?_ ?_ (Nat.le_refl _) id (Iv.dup tb hab hcs h00 hI H hl) pj.set pj'.set
        · rw [E1]; simp only [exec, a1 hl, List.map_cons]
        · rw [E2]; simp only [exec, a2 hl, List.map_cons]
        · rw [E1]; exact .dup (a1 hl)
    · -- 나
      rcases hl : p.sto p.sel with _ | ⟨u, _ | ⟨q0, l⟩⟩
      · exact same (f := false) e (by simp only [exec, bin, a1 hl]; rfl) (by simp only [exec, bin, a2 hl]; rfl)
      · exact same (f := false) e (by simp only [exec, bin, a1 hl]; rfl) (by simp only [exec, bin, a2 hl]; rfl)
      · by_cases h0 : u.1 = 0
        · simp only [eval, e, exec, bin, a1 hl, List.map_cons, h0, if_true] at h; cases h
        have h0' : u.2 ≠ 0 := fun r => h0 ((Iv.zero tb hab hcs h00 hI H hl).2 r)
        have au := Iv.rng tb hab hcs h00 hI H u (by rw [hl]; simp); have ax := Iv.rng tb hab hcs h00 hI H q0 (by rw [hl]; simp)
        have d1 := div_small au.1 ax.1 h0; have d2 := div_small au.2 ax.2 h0'
        have E1 : m.set m.sel ((pins p.sel (dv q0 u) l).map Prod.fst) = m.set m.sel (ins m.sel (q0.1.fdiv u.1) (l.map Prod.fst)) := by rw [pins_map, pj.sl]
        have e1 : exec w .div m = .ok true [] (m.set m.sel ((pins p.sel (dv q0 u) l).map Prod.fst)) := by
          rw [E1]; simp only [exec, bin, a1 hl, List.map_cons, if_neg h0]; rw [hw _ (by omega) (by omega)]
        have e2 : exec w .div m' = .ok true [] (m'.set m'.sel ((pins p.sel (dv q0 u) l).map Prod.snd)) := by
          simp only [exec, bin, a2 hl, List.map_cons, if_neg h0']; rw [hw _ (by omega) (by omega), pins_map, pj'.sl]
        have hm : Md 27 m [] (m.set m.sel ((pins p.sel (dv q0 u) l).map Prod.fst)) := by rw [E1]; exact .div (a1 hl) h0
        rcases Iv.op tb hab hcs h00 hI H hl h0 with q | q
        · exact go e e1 e2 hm (Nat.le_refl _) id q pj.set pj'.set
        · exact (die q (by rw [e]; exact e1) hm).elim
    · exact selj 21 (.inl rfl) e
    · exact selj 27 (.inr rfl) e
end

/-! ### 다른 입력으로 옮기기 -/
section
variable {w : Int → Int} {g : List (List Char)} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osd 27 (fetch g k))

theorem exec_md (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) {op : Op} (ho : Osd 27 op) {m m1 : Mem} {f o} (hr : ∀ s v, At m s v → v.natAbs ≤ 57) (h : exec w op m = .ok f o m1) :
    Md 27 m o m1 ∧ (op ≠ .readChr → ∀ i, exec w op { m with inp := i } = .ok f o { m1 with inp := i }) := by
  rcases ho with e | e | e | e | e | e | e | e | e | e <;> subst e <;> simp only [exec, bin] at h
  · cases h; exact ⟨.id, fun _ i => rfl⟩
  · cases h
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩ <;> simp only [hs] at h <;> cases h
    · exact ⟨.id, fun _ i => by simp only [exec, hs]⟩
    · exact ⟨.pr hs, fun _ i => by simp only [exec, hs]; rfl⟩
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩ <;> simp only [hs] at h <;> cases h
    · exact ⟨.id, fun _ i => by simp only [exec, hs]⟩
    · exact ⟨.pop hs, fun _ i => by simp only [exec, hs]; rfl⟩
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩ <;> simp only [hs] at h <;> cases h
    · exact ⟨.id, fun _ i => by simp only [exec, hs]⟩
    · exact ⟨.pop hs, fun _ i => by simp only [exec, hs]; rfl⟩
  · rcases hs : m.inp with _ | ⟨a, l⟩ <;> simp only [hs] at h <;> cases h
    · exact ⟨.eof hs, fun q => absurd rfl q⟩
    · exact ⟨.rd hs, fun q => absurd rfl q⟩
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩ <;> simp only [hs] at h <;> cases h
    · exact ⟨.id, fun _ i => by simp only [exec, hs]⟩
    · exact ⟨.dup hs, fun _ i => by simp only [exec, hs]; rfl⟩
  · rcases hs : m.sto m.sel with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp only [hs] at h
    · cases h; exact ⟨.id, fun _ i => by simp only [exec, bin, hs]⟩
    · cases h; exact ⟨.id, fun _ i => by simp only [exec, bin, hs]⟩
    · by_cases h0 : a = 0
      · simp only [h0, if_true] at h; cases h
      · have := div_small (hr m.sel a (.inl (by rw [hs]; simp))) (hr m.sel b (.inl (by rw [hs]; simp))) h0
        simp only [if_neg h0] at h; cases h
        exact ⟨by rw [hw _ (by omega) (by omega)]; exact .div hs h0, fun _ i => by simp only [exec, bin, hs, if_neg h0]; rfl⟩
  · cases h; exact ⟨.sel (.inl rfl), fun _ i => rfl⟩
  · cases h; exact ⟨.sel (.inr rfl), fun _ i => rfl⟩

include hw hok
/-- 한 실행이 늘 지키는 것은 길 끝에서도 성립한다. -/
theorem Rch.keep {Q : Mem → Prop} (hQ : ∀ {m o m'}, Sg m → Q m → Md 27 m o m' → Q m') {k m k' m'} (h : Rch w g k m k' m') (S : Sg m) (q : Q m) : Q m' := by
  induction h with
  | refl => exact q
  | step e _ ih => have := (exec_md hw (hok _) S.rg e).1; exact ih (S.step this) (hQ S q this)
theorem Rch.ev {k m k' m'} (h : Rch w g k m k' m') : ∀ {n T}, eval w g n k m = some T → ∃ n', eval w g n' k' m' = some T := by
  induction h with
  | refl => exact fun h => ⟨_, h⟩
  | step e _ ih =>
    intro n T h
    rcases n with _ | n
    · cases h
    · obtain ⟨y, h1, h2⟩ := evo e rfl h
      rw [List.nil_append] at h2; subst h2; exact ih h1
/-- 아직 읽지 않은 부분을 바꾸어도 같은 길을 간다. -/
theorem Rch.swap {k m k' m'} (h : Rch w g k m k' m') (S : Sg m) (r' : List Char) : m'.inp ≠ [] → ∃ q, m.inp = q ++ m'.inp ∧ Rch w g k { m with inp := q ++ r' } k' { m' with inp := r' } := by
  induction h with
  | refl => exact fun _ => ⟨[], rfl, .refl⟩
  | @step k m f m1 k2 m2 e _ ih =>
    intro hne
    obtain ⟨hm, he⟩ := exec_md hw (hok _) S.rg e
    obtain ⟨q, q1, q2⟩ := ih (S.step hm) hne
    by_cases hop : fetch g k = .readChr
    · rw [hop] at e
      rcases hs : m.inp with _ | ⟨c, r⟩ <;> simp only [exec, hs] at e <;> cases e
      · have q1' : m.inp = q ++ m2.inp := q1
        rw [hs] at q1'; exact absurd (List.append_eq_nil_iff.1 q1'.symm).2 hne
      · have q1' : r = q ++ m2.inp := q1
        exact ⟨c :: q, by rw [q1']; rfl, .step (by rw [hop]; rfl) q2⟩
    · have hi : m1.inp = m.inp := by
        rcases hm.inp2 with h | ⟨c, h⟩
        · exact h
        · have := he hop m.inp
          have e2 : exec w (fetch g k) { m with inp := m.inp } = .ok f [] m1 := e
          have h3 := (Eff.ok.inj (e2.symm.trans this)).2.2
          exact (congrArg Mem.inp h3 : m1.inp = _)
      exact ⟨q, by rw [← hi]; exact q1, .step (he hop _) q2⟩

/-- 첫 숫자를 처음에 고른 곳(s)에 놓으면 끝낼 수 없다. -/
theorem zeroP {s : Nat} (hs : s ≠ 21 ∧ s ≠ 27) : ∀ n k m T, Sg m → m.sel = s → (m.inp = "\n4\n6\n0\n".toList ∨ m.inp = "4\n6\n0\n".toList) → (∀ s' v, At m s' v → v.natAbs = 50 → s' = s) → (∃ T0, T = '0' :: T0) → Bfr 50 52 T = true →
    eval w g n k m = some T → False := by
  intro n; induction n with
  | zero => intro k m T _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro k m T S hsel hi h5 h0 hT h
    have in4 : '4' ∈ m.inp := by rcases hi with e | e <;> rw [e] <;> decide
    have in0 : '0' ∈ m.inp := by rcases hi with e | e <;> rw [e] <;> decide
    have no2 : '2' ∉ m.inp := by rcases hi with e | e <;> rw [e] <;> decide
    rcases md_of hw hok (fun v hv => S.rg _ v (.inl hv)) h with rfl | ⟨o, m', k', T', hm, ev, rfl⟩
    · cases hT
    have S' := S.step hm
    have h5' : ∀ s' v, At m' s' v → v.natAbs = 50 → s' = s := fun s' v hv q => by
      rcases hm.at S.rg hv with ⟨v', a, b⟩ | a | ⟨c, _, a, b, _⟩
      · exact h5 s' v' a (by omega)
      · omega
      · exact absurd (show '2' ∈ m.inp by rw [show '2' = c from toNat_eq (show 50 = c.toNat by omega), a]; simp) no2
    cases hm with
    | id => exact ih _ _ _ S' hsel hi h5' h0 hT ev
    | pop e => exact ih _ _ _ S' hsel hi h5' h0 hT ev
    | dup e => exact ih _ _ _ S' hsel hi h5' h0 hT ev
    | div e h0' => exact ih _ _ _ S' hsel hi h5' h0 hT ev
    | eof e => rw [e] at in4; cases in4
    | @pr a l e =>
      obtain ⟨T0, q⟩ := h0
      have q := (List.cons.inj q).1
      have rg := S.rg m.sel a (.inl (by rw [e]; simp))
      have := chr_code (v := a) (c := '0') (by decide) q
      exact S.fr '0' in0 (by decide) m.sel a (.inl (by rw [e]; simp)) (by rw [this]; rfl)
    | @sel t ht =>
      obtain ⟨d, h1, h2⟩ := (bfr_mem hT).1
      refine goneP hw hok hs (p := d) (by omega) _ _ _ _ S'.rg S'.ip (fun s' v hv q => ⟨h5' s' v hv (by omega), show t ≠ s by omega⟩) (fun hd => ?_) ev (by omega) h1
      exact no2 (by rw [show '2' = d from toNat_eq (show 50 = d.toNat by omega)]; exact hd)
    | @rd c r e =>
      rcases hi with q | q
      · rw [e] at q
        exact ih _ _ _ S' hsel (.inr (List.cons.inj q).2) h5' h0 hT ev
      · rw [e] at q
        obtain ⟨rfl, rfl⟩ : c = '4' ∧ r = "\n6\n0\n".toList := List.cons.inj q
        have no4 := S.fr '4' in4 (by decide)
        refine stuckP hw hok (s := s) _ _ _ _ S'.rg S'.ip ⟨hs.1, fun q => absurd q hs.2, fun s' ne v hv => ⟨fun q => ne (h5' s' v hv q), fun q => ?_⟩, fun c hc => (by decide : ∀ c ∈ "\n6\n0\n".toList, c.toNat ≠ 50 ∧ c.toNat ≠ 52) c hc, [52], m.sto s, ?_, by decide, fun v hv => no4 s v (.inl hv)⟩ (fun q => absurd q hs.2) hT ev
        · rcases (Md.rd (j := 27) e).at S.rg hv with ⟨v', a, b⟩ | a | ⟨_, _, _, _, a, _⟩
          · exact no4 s' v' a (by rw [b, q]; rfl)
          · omega
          · exact ne (a.trans hsel)
        · rw [push_at, if_pos hsel.symm]; unfold ins; rw [hsel, if_neg hs.1]; rfl
end

def IA : List (Char × Char) := [('2', '4'), ('\n', '\n'), ('4', '2'), ('\n', '\n'), ('6', '6'), ('\n', '\n'), ('0', '0'), ('\n', '\n')]
def IB : List (Char × Char) := [('2', '2'), ('\n', '\n'), ('4', '6'), ('\n', '\n'), ('6', '4'), ('\n', '\n'), ('0', '0'), ('\n', '\n')]
instance {a z} : Decidable (E1 a z) := by unfold E1; infer_instance
theorem inA : In2 50 52 1 0 2 0 cA IA := by
  refine ⟨by decide, fun t _ h => ?_, rfl, by decide, fun t h => ?_⟩
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with e | e | e | e | e | e | e | e <;> subst e <;> exact ⟨_, rfl, by decide⟩
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with e | e | e <;> subst e <;> decide
theorem inB : In2 52 54 3 2 4 3 cB IB := by
  refine ⟨by decide, fun t _ h => ?_, rfl, by decide, fun t h => ?_⟩
  · rcases (by omega : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with e | e | e | e | e <;> subst e <;> exact ⟨_, rfl, by decide⟩
  · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with e | e | e | e | e <;> subst e <;> decide

def dg (l : List Int) : List (Int × Int) := l.map fun v => (v, v)
theorem dg_fst (l : List Int) : (dg l).map Prod.fst = l := by unfold dg; rw [List.map_map]; exact List.map_id _
theorem dg_snd (l : List Int) : (dg l).map Prod.snd = l := by unfold dg; rw [List.map_map]; exact List.map_id _

/-- 세 입력을 모두 풀 수는 없다. -/
theorem three {w : Int → Int} {g : List (List Char)} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osd 27 (fetch g k))
    (h : ∀ xs ∈ [[7, 8, 9, 2, 4, 6, 0], [7, 8, 9, 4, 2, 6, 0], [7, 8, 9, 2, 6, 4, 0]], ∃ n T, eval w g n start (mem0 xs) = some T ∧ Accept xs T) : False := by
  obtain ⟨n, T, e, a⟩ := h [7, 8, 9, 2, 4, 6, 0] (by simp)
  obtain ⟨n', T', e', a'⟩ := h [7, 8, 9, 4, 2, 6, 0] (by simp)
  obtain ⟨n3, T3, e3, a3⟩ := h [7, 8, 9, 2, 6, 4, 0] (by simp)
  obtain ⟨v, hv⟩ := acc a; obtain ⟨v', hv'⟩ := acc a'; obtain ⟨v3, hv3⟩ := acc a3
  have s1 : text (sort [7, 8, 9, 2, 4, 6, 0]) = "0\n2\n4\n6\n7\n8\n9".toList ++ ['\n'] := by decide
  have s2 : text (sort [7, 8, 9, 4, 2, 6, 0]) = "0\n2\n4\n6\n7\n8\n9".toList ++ ['\n'] := by decide
  have s3 : text (sort [7, 8, 9, 2, 6, 4, 0]) = "0\n2\n4\n6\n7\n8\n9".toList ++ ['\n'] := by decide
  have hT : T = "0\n2\n4\n6\n7\n8\n9".toList ∨ T = "0\n2\n4\n6\n7\n8\n9".toList ++ ['\n'] := by
    rw [s1] at hv; cases v
    · exact .inl (List.append_cancel_right (show T ++ ['\n'] = _ from hv))
    · exact .inr ((List.append_nil T).symm.trans hv)
  have hz : ∃ T0, T = '0' :: T0 := by rcases hT with rfl | rfl <;> exact ⟨_, rfl⟩
  have h57 : ∀ c ∈ T, c.toNat ≤ 57 := by rcases hT with rfl | rfl <;> decide
  have d2 : ∃ d ∈ T, d.toNat = 50 := by rcases hT with rfl | rfl <;> exact ⟨'2', by decide, by decide⟩
  have d4 : ∃ d ∈ T, d.toNat = 52 := by rcases hT with rfl | rfl <;> exact ⟨'4', by decide, by decide⟩
  have d6 : ∃ d ∈ T, d.toNat = 54 := by rcases hT with rfl | rfl <;> exact ⟨'6', by decide, by decide⟩
  have b24 : Bfr 50 52 T = true := by rcases hT with rfl | rfl <;> decide
  have at0 : ∀ xs s v, At (mem0 xs) s v → v = 0 := fun xs s v h => by
    rcases h with h | ⟨_, h⟩
    · cases h
    · exact h
  have hcA : ∀ c ∈ cA, Eg 50 52 (c.2, c.2) := by decide
  have hcB : ∀ c ∈ cB, Eg 52 54 (c.2, c.2) := by decide
  have S0 : Sg (mem0 [7, 8, 9, 2, 4, 6, 0]) := ⟨fun s v h => by rw [at0 _ s v h]; decide, by decide, by decide, fun c _ hc s v h => by rw [at0 _ s v h]; rw [isW_iff] at hc; simp; omega,
    fun s s' v v' h _ hc _ => by rw [at0 _ s v h] at hc; exact absurd hc (by decide)⟩
  -- 첫째와 둘째 입력
  obtain ⟨_, n1, k1, m1, p1, t1, r1, ev1, f1, pj1, H1, S1, ends⟩ := pasG hw hok TA (.inl ⟨rfl, rfl⟩) hcA (fun h => ch0_of A0 h) inA n n' start 0 ([('7', '7'), ('\n', '\n'), ('7', '7'), ('\n', '\n'), ('8', '8'), ('\n', '\n'), ('9', '9'), ('\n', '\n')] ++ IA) ⟨0, fun _ => [], (0, 0)⟩ _ _ T T' v v'
    ⟨by decide, ⟨_, rfl, .inr ⟨rfl, by decide⟩⟩, (fun s _ _ z hz => by cases hz), .inl rfl, .inl ⟨by simp, by decide, by decide⟩, ⟨by simp, .of (by decide) (by decide)⟩⟩
    ⟨rfl, fun _ => rfl, rfl, by decide⟩ ⟨rfl, fun _ => rfl, rfl, by decide⟩ S0 (fun _ => hz) (by rw [hv, hv', s1, s2]) h57 d2 d4 e e'
  rcases ends with ⟨rfl, q21, q27⟩ | ⟨rfl, q27, μ, hμ, hP⟩
  · -- 2 를 기본 스택에 놓는다
    have i1 : m1.inp = '2' :: "\n4\n6\n0\n".toList := pj1.ip
    have no2 := S1.fr '2' (by rw [i1]; decide) (by decide)
    obtain ⟨y, y1, y2⟩ := evo (f := true) (o := []) (m1 := ({ m1 with inp := "\n4\n6\n0\n".toList } : Mem).push m1.sel (('2' : Char).toNat : Int)) (by simp only [exec, i1]) f1 ev1
    rw [List.nil_append] at y2; subst y2
    have hm := Md.rd (j := 27) i1
    refine zeroP hw hok (s := m1.sel) (by rw [pj1.sl]; exact ⟨q21, q27⟩) _ _ _ _ (S1.step hm) rfl (.inl rfl) (fun s' v hv q => ?_) hz b24 y1
    rcases hm.at S1.rg hv with ⟨v', a, b⟩ | a | ⟨_, _, _, _, a, _⟩
    · exact absurd (by rw [b, q]; rfl) (no2 s' v' a)
    · omega
    · exact a
  · -- 2 와 4 를 모두 통로에 놓는다. 셋째 입력도 여기까지 똑같이 온다.
    have i1 : m1.inp = '4' :: "\n6\n0\n".toList := pj1.ip
    have s27 : m1.sel = 27 := pj1.sl.trans q27
    obtain ⟨q, q1, rc⟩ := Rch.swap hw hok r1 S0 ('6' :: "\n4\n0\n".toList) (by rw [i1]; simp)
    have hq : q = "7\n7\n8\n9\n2\n".toList := by
      rw [i1, show (mem0 [7, 8, 9, 2, 4, 6, 0]).inp = "7\n7\n8\n9\n2\n".toList ++ ('4' :: "\n6\n0\n".toList) by decide] at q1
      exact (List.append_cancel_right q1).symm
    have hC : ({ mem0 [7, 8, 9, 2, 4, 6, 0] with inp := q ++ ('6' :: "\n4\n0\n".toList) } : Mem) = mem0 [7, 8, 9, 2, 6, 4, 0] := by
      rw [hq]; unfold mem0; rw [show inputText [7, 8, 9, 2, 6, 4, 0] = "7\n7\n8\n9\n2\n".toList ++ ('6' :: "\n4\n0\n".toList) by decide]
    rw [hC] at rc
    obtain ⟨n4, ev4⟩ := rc.ev hw hok e3
    rcases n4 with _ | n4
    · cases ev4
    obtain ⟨y, y1, y2⟩ := evo (f := true) (o := []) (m1 := ({ m1 with inp := "\n6\n0\n".toList } : Mem).push m1.sel (('4' : Char).toNat : Int)) (by simp only [exec, i1]) f1 ev1
    obtain ⟨y', y1', y2'⟩ := evo (f := true) (o := []) (m1 := ({ m1 with inp := "\n4\n0\n".toList } : Mem).push m1.sel (('6' : Char).toNat : Int)) (by simp only [exec]) f1 ev4
    rw [List.nil_append] at y2 y2'; subst y2; subst y2'
    have hm := Md.rd (j := 27) i1
    have no4 := S1.fr '4' (by rw [i1]; decide) (by decide)
    have no6 := S1.fr '6' (by rw [i1]; decide) (by decide)
    have low : ∀ x ∈ m1.sto 27, E1 52 (x, x) := fun x hx => by
      have n4 := no4 27 x (.inl hx)
      have n4 : x.natAbs ≠ 52 := n4
      rw [pj1.st] at hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      have one : E1 50 z → E1 52 (z.1, z.1) := fun h => by
        have h2 : 0 ≤ z.1 ∧ z.1 < 50 ∨ 55 ≤ z.1 ∧ z.1 ≤ 57 := h.2
        refine ⟨rfl, ?_⟩; show 0 ≤ z.1 ∧ z.1 < 52 ∨ 55 ≤ z.1 ∧ z.1 ≤ 57; omega
      have two : (∃ τ, Cp 50 52 1 (Kt tA) (Rn tA) μ τ (p1.sto 27)) → E1 52 (z.1, z.1) := fun ⟨τ, h⟩ => by
        rcases (Cp.mem TA (.inl ⟨rfl, rfl⟩) h).2 z hz with q | ⟨_, q⟩
        · exact one q
        · have := q hμ; refine ⟨rfl, ?_⟩; show 0 ≤ z.1 ∧ z.1 < 52 ∨ 55 ≤ z.1 ∧ z.1 ≤ 57; omega
      rcases hP with ⟨_, _, h | h⟩ | ⟨_, _, h⟩
      · exact one (h z hz)
      · exact two h
      · exact two h
    have far : ∀ s, ∀ x ∈ m1.sto s, x.natAbs ≤ 57 ∧ x.natAbs ≠ 52 ∧ x.natAbs ≠ 54 := fun s x hx => ⟨S1.rg s x (.inl hx), no4 s x (.inl hx), no6 s x (.inl hx)⟩
    have pk1 : Pk Prod.fst Prod.fst (('4', '6') :: IB.drop 3) ⟨m1.sel, fun s => dg (m1.sto s), (m1.last, m1.last)⟩ m1 := ⟨rfl, fun s => (dg_fst _).symm, rfl, i1⟩
    have pk2 : Pk Prod.snd Prod.snd (('4', '6') :: IB.drop 3) ⟨m1.sel, fun s => dg (m1.sto s), (m1.last, m1.last)⟩ { m1 with inp := '6' :: "\n4\n0\n".toList } := ⟨rfl, fun s => (dg_snd _).symm, rfl, rfl⟩
    have st27 : ∀ s, (PL.push ⟨m1.sel, fun s => dg (m1.sto s), (m1.last, m1.last)⟩ (52, 54)).sto s = if s = 27 then (52, 54) :: dg (m1.sto 27) else dg (m1.sto s) := fun s => by
      show (if s = m1.sel then pins m1.sel _ (dg (m1.sto m1.sel)) else _) = _
      rw [s27]; rfl
    have cz : ∀ c : Nat, (c = 52 ∨ c = 54) → cn c (m1.sto 21) = 0 := fun c hc => cn_zero.2 fun x hx => by have := far 21 x hx; omega
    obtain ⟨_, n5, k5, m5, p5, t5, r5, ev5, f5, pj5, H5, S5, ends⟩ := pasG hw hok TB (.inr ⟨rfl, rfl⟩) hcB (fun h => ch0_of B0 h) inB _ _ _ 3 (IB.drop 3) (PL.push ⟨m1.sel, fun s => dg (m1.sto s), (m1.last, m1.last)⟩ (52, 54)) _ _ T T3 v v3
      ⟨by decide, ⟨[], rfl, .inl rfl⟩, (fun s h1 h2 z hz => by
          rw [st27, if_neg h2] at hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact ⟨rfl, (far s x hx).1⟩), .inr (.inr s27), (by
          rw [st27, if_pos rfl]
          have hla : (PL.push ⟨m1.sel, fun s => dg (m1.sto s), (m1.last, m1.last)⟩ (52, 54)).la = (52, 54) := if_pos s27
          rw [hla]
          exact .inr (.inl ⟨3, by omega, .inl ⟨rfl, rfl, .inr ⟨3, .base (Nat.le_refl _) (TB.rt TB.root rfl) (.inl rfl) fun d hd => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd; exact low x hx⟩⟩⟩)), (by
          rw [st27, if_neg (by decide)]
          refine ⟨fun z hz => ?_, ?_⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; have := far 21 x hx; exact .inl ⟨rfl, this.1, this.2.1, this.2.2⟩
          · rw [dg_fst]; exact .of (by rw [show ((52 : Nat) : Int).natAbs = 52 from rfl, cz 52 (.inl rfl)]; decide) (by rw [show ((54 : Nat) : Int).natAbs = 54 from rfl, cz 54 (.inr rfl)]; decide))⟩
      (pk1.push rfl) (pk2.push rfl) (S1.step hm) (fun _ => hz) (by rw [hv, hv3, s1, s3]) h57 d4 d6 y1 y1'
    rcases ends with ⟨rfl, _⟩ | ⟨rfl, q27', _⟩
    · exact absurd H5.t8.1 (by decide)
    · -- 6 도 통로에 놓는다. 첫째 입력에서 4 가 2 를 막는다.
      have p50 : ∃ x, At m1 27 x ∧ x.natAbs = 50 := by
        rcases Ps.has TA (.inl ⟨rfl, rfl⟩) hP with ⟨z, z1, z2⟩ | z2
        · exact ⟨z.1, .inl (by rw [pj1.st]; exact List.mem_map_of_mem z1), (Ra.ne0 (hd (.inl ⟨rfl, rfl⟩)) z2).2.2.1⟩
        · exact ⟨_, .inr ⟨rfl, pj1.la.symm⟩, (Ra.ne0 (hd (.inl ⟨rfl, rfl⟩)) z2).2.2.1⟩
      obtain ⟨x0, x1, x2⟩ := p50
      have B1 : Bo 27 (({ m1 with inp := "\n6\n0\n".toList } : Mem).push m1.sel (('4' : Char).toNat : Int)) := by
        refine ⟨by decide, fun _ => ?_, fun s' ne u hu => ⟨fun q => ?_, fun q => ?_⟩, fun c hc => (by decide : ∀ c ∈ "\n6\n0\n".toList, c.toNat ≠ 50 ∧ c.toNat ≠ 52) c hc, [52], m1.sto 27, ?_, by decide, fun u hu => no4 27 u (.inl hu)⟩
        · show (if m1.sel = 27 then ((('4' : Char).toNat : Nat) : Int) else m1.last).natAbs ≠ 50; rw [if_pos s27]; decide
        · rcases hm.at S1.rg hu with ⟨u', a, b⟩ | a | ⟨_, _, _, _, a, _⟩
          · exact ne (S1.lc s' 27 u' x0 a x1 (by rw [b, q]; decide) (by omega))
          · omega
          · exact ne (a.trans s27)
        · rcases hm.at S1.rg hu with ⟨u', a, b⟩ | a | ⟨_, _, _, _, a, _⟩
          · exact no4 s' u' a (by rw [b, q]; rfl)
          · omega
          · exact ne (a.trans s27)
        · rw [push_at, s27, if_pos rfl]; rfl
      have B5 := Rch.keep hw hok (Q := Bo 27) (fun S B hm => (B.step S.rg hm).1) r5 (S1.step hm) B1
      have i5 : m5.inp = '6' :: "\n0\n".toList := pj5.ip
      obtain ⟨y, z1, z2⟩ := evo (f := true) (o := []) (m1 := ({ m5 with inp := "\n0\n".toList } : Mem).push m5.sel (('6' : Char).toNat : Int)) (by simp only [exec, i5]) f5 ev5
      rw [List.nil_append] at z2; subst z2
      have hm5 := Md.rd (j := 27) i5
      have S6 := S5.step hm5
      refine stuckP hw hok (s := 27) _ _ _ _ S6.rg S6.ip (B5.step S5.rg hm5).1 (fun _ => ?_) b24 z1
      show (if m5.sel = 27 then ((('6' : Char).toNat : Nat) : Int) else m5.last).natAbs ≠ 52; rw [if_pos (pj5.sl.trans q27')]; decide
end Aheui.Quot

namespace Aheui
open Quot
/-- **산술이 `나` 뿐이고 `ㅆ` 이 없으면, 저장 공간을 하나 더 골라 써도 풀이가 아니다.** 통로도 된다. 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 이다. 글자가 몇 개든, 배치가 어떻든 그렇다. -/
theorem no_div_store {w : Int → Int} {j : Nat} {src : List Char} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osd j (fetch (rows src) k)) : ¬ Solves w src := fun h => by
  by_cases hj : j = 27
  · subst hj
    refine three hw hok fun xs hx => h xs ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> (unfold Valid; decide)
  · exact no_div_shelf hw hj hok h
end Aheui
#print axioms Aheui.no_div_store
