import Vals
/-! # 끝나지 않는 되풀이 찾기
  지나온 자리들을 새것부터 훑어, 같은 자리로 돌아왔을 때 앞으로도 같은 일이 되풀이될 까닭을 찾는다. 셋 가운데 하나이면 된다.
  1. 그동안 `ㅊ` 이 한 번도 값을 꺼내지 않았고 길이가 그대로이거나 모자란 적 없이 길어졌다.
  2. 읽은 글자가 없고 큐가 그대로이다.
  3. 맨 앞의 한 개에서 세 개까지의 값만으로 명령을 모두 할 수 있고, 하고 나면 그 값들이 다시 맨 앞에 있다. -/
namespace Aheui
noncomputable section

theorem not_t {b : Bool} (h : (!b) = true) : b = false := by cases b <;> first | rfl | cases h

/-- 맨 앞의 값들만으로 명령 하나를 한다. 뒤에 붙는 값은 버린다. -/
def lop (c : Nat) (F : List Nat) : Option (List Nat) := match c, F with
  | 0, _ :: t => some t
  | 1, F => some F
  | 2, _ :: _ :: t => some t
  | 3, a :: t => some (a :: a :: t)
  | _+4, F => some F
  | _, _ => none
def lopL : List Nat → List Nat → Option (List Nat)
  | [], F => some F
  | c :: l, F => match lop c F with | none => none | some F' => lopL l F'
def loc (l q : List Nat) (m : Nat) : Bool := Nat.ble m q.length && (match lopL l (q.take m) with | none => false | some F => eqL (F.take m) (q.take m))

def lps (key : Nat) (q : List Nat) (n : Nat) : List TE → List Nat → Bool → Bool → Bool → Bool
  | [], _, _, _, _ => false
  | (key', f, q') :: tr, l, uf, bb, rd =>
    let c := key' / 8
    let uf := uf || !f
    let bb := bb || (Nat.beq c 0 && !q'.isEmpty)
    let rd := rd || Nat.beq c 1
    (Nat.beq key' key && ((!bb && (Nat.beq q'.length n || (Nat.ble q'.length n && !uf))) || (!rd && eqL q' q) || loc (c :: l) q' 1 || loc (c :: l) q' 2 || loc (c :: l) q' 3)) ||
      lps key q n tr (c :: l) uf bb rd

/-- 명령마다 입력은 아무것이나 될 수 있다고 보고 큐만 적은 것 -/
inductive Sq : List (Nat × Bool) → List Int → List Int → Prop
  | nil {Q} : Sq [] Q Q
  | cons {c f L Q Q1 Q' I I'} : one c Q I = (Q1, I', f) → Sq L Q1 Q' → Sq ((c, f) :: L) Q Q'

theorem lop_ok {c F F1} (h : lop c F = some F1) : ∃ f, ∀ G I, ∃ G' I', one c (F.map val ++ G) I = (F1.map val ++ G', I', f) ∧ (c = 1 ∨ I' = I) := by
  match c, F with
  | 0, [] => cases h
  | 0, a :: t => cases h; exact ⟨decide (val a ≠ 0), fun G I => ⟨G, I, by simp [one], .inr rfl⟩⟩
  | 1, F => cases h; exact ⟨true, fun G I => by cases I with
    | nil => exact ⟨G ++ [-1], [], by simp [one], .inl rfl⟩
    | cons c I => exact ⟨G ++ [(c.toNat : Int)], I, by simp [one], .inl rfl⟩⟩
  | 2, [] => cases h
  | 2, [_] => cases h
  | 2, a :: b :: t => cases h; exact ⟨true, fun G I => ⟨G ++ [wrap64 (val b + val a)], I, by simp [one], .inr rfl⟩⟩
  | 3, [] => cases h
  | 3, a :: t => cases h; exact ⟨true, fun G I => ⟨G, I, by simp [one], .inr rfl⟩⟩
  | n+4, F => cases h; exact ⟨true, fun G I => ⟨G, I, rfl, .inr rfl⟩⟩
theorem lopL_ok : ∀ {L F F1 G Q}, lopL (L.map Prod.fst) F = some F1 → Sq L (F.map val ++ G) Q → ∀ G2 I, ∃ G' I', runL L (F.map val ++ G2) I = some (F1.map val ++ G', I') := by
  intro L; induction L with
  | nil => intro F F1 G Q h _ G2 I; cases h; exact ⟨G2, I, rfl⟩
  | cons a L ih =>
    intro F F1 G Q h hs G2 I; obtain ⟨c, f⟩ := a
    simp only [List.map_cons, lopL] at h
    cases e : lop c F with
    | none => rw [e] at h; cases h
    | some F2 =>
      rw [e] at h
      obtain ⟨f', hf⟩ := lop_ok e
      cases hs with
      | @cons _ _ _ _ Q1 _ I0 I1 h1 h2 =>
        obtain ⟨G3, _, e1, _⟩ := hf G I0
        rw [h1] at e1
        obtain ⟨rfl, _, rfl⟩ : Q1 = F2.map val ++ G3 ∧ _ ∧ f = f' := by simpa using e1
        obtain ⟨G4, I4, e2, _⟩ := hf G2 I
        obtain ⟨G5, I5, e3⟩ := ih h h2 G4 I4
        exact ⟨G5, I5, by unfold runL; rw [e2]; simp only [if_true]; exact e3⟩

variable {g : List (List Char)}
theorem rep_loop {G : Tile g} {V p n Q I T L} (hp : p.c < 5) (h0 : L ≠ []) (hc : G.CT V p L p) (P : List Int → Prop) (hQ : P Q) (hs : ∀ Q I, P Q → ∃ Q' I', runL L Q I = some (Q', I') ∧ P Q') (hr : G.Run V n p Q I T) : False := by
  refine G.loop V hp (fun m => ?_) hr
  have key : ∀ m Q I, P Q → ∃ s, runL (Rp m L) Q I = some s := by
    intro m; induction m with
    | zero => intro Q I _; exact ⟨_, rfl⟩
    | succ m ih =>
      intro Q I h
      obtain ⟨Q', I', h1, h2⟩ := hs Q I h
      obtain ⟨s, h3⟩ := ih Q' I' h2
      exact ⟨s, by rw [Rp_succ, runL_app, h1]; exact h3⟩
  obtain ⟨s, h⟩ := key m Q I hQ
  exact ⟨_, s, Rp_len h0 m, hc.rep m, h⟩

theorem loc_ok {G : Tile g} {V p n I T L} {q' q : List Nat} {m : Nat} (hp : p.c < 5) (h0 : L ≠ []) (hc : G.CT V p L p) (hs : Sq L (q'.map val) (q.map val)) (h : loc (L.map Prod.fst) q' m = true) (hr : G.Run V n p (q.map val) I T) : False := by
  unfold loc at h; rw [Bool.and_eq_true] at h
  have hm := Nat.le_of_ble_eq_true h.1
  cases e : lopL (L.map Prod.fst) (q'.take m) with
  | none => rw [e] at h; cases h.2
  | some F =>
    rw [e] at h
    have e2 := eqL_ok h.2
    have es : ∀ q : List Nat, q.map val = (q.take m).map val ++ (q.drop m).map val := fun q => by rw [← List.map_append, List.take_append_drop]
    have key := lopL_ok (G := (q'.drop m).map val) e (by rw [← es]; exact hs)
    have hF : F.map val = (q'.take m).map val ++ (F.drop m).map val := by rw [es F, e2]
    have step : ∀ Q I, (∃ G, Q = (q'.take m).map val ++ G) → ∃ Q' I', runL L Q I = some (Q', I') ∧ ∃ G, Q' = (q'.take m).map val ++ G := by
      rintro _ I ⟨G2, rfl⟩
      obtain ⟨G', I', h1⟩ := key G2 I
      exact ⟨_, _, h1, (F.drop m).map val ++ G', by rw [hF, List.append_assoc]⟩
    refine rep_loop hp h0 hc (fun Q => ∃ G, Q = (q'.take m).map val ++ G) ?_ step hr
    -- 지금의 큐도 맨 앞이 그대로이다
    have : ∀ {L F F1 G Q}, lopL (L.map Prod.fst) F = some F1 → Sq L (F.map val ++ G) Q → ∃ G', Q = F1.map val ++ G' := by
      intro L; induction L with
      | nil => intro F F1 G Q h hs; cases h; cases hs; exact ⟨G, rfl⟩
      | cons a L ih =>
        intro F F1 G Q h hs; obtain ⟨c, f⟩ := a
        simp only [List.map_cons, lopL] at h
        cases e : lop c F with
        | none => rw [e] at h; cases h
        | some F2 =>
          rw [e] at h
          obtain ⟨f', hf⟩ := lop_ok e
          cases hs with
          | @cons _ _ _ _ Q1 _ I0 I1 h1 h2 =>
            obtain ⟨G3, _, e1, _⟩ := hf G I0
            rw [h1] at e1
            obtain ⟨rfl, _, rfl⟩ : Q1 = F2.map val ++ G3 ∧ _ ∧ f = f' := by simpa using e1
            exact ih h h2
    obtain ⟨G', h3⟩ := this (G := (q'.drop m).map val) e (by rw [← es]; exact hs)
    exact ⟨_, by rw [h3, hF, List.append_assoc]⟩

theorem lps_ok {G : Tile g} {V p n I T} {q : List Nat} (hp : p.c < 5) (hr : G.Run V n p (q.map val) I T) : ∀ {tr p' q' L uf bb rd}, Tc G V tr p' q' → G.CT V p' L p → Sq L (q'.map val) (q.map val) →
    (uf = false → ∀ x ∈ L, x.2 = true) → (bb = false → L = fl (L.map Prod.fst) q'.length ∧ q.length = lnL (L.map Prod.fst) q'.length ∧ ∀ x ∈ L, x.1 = 0 → x.2 = false) → (rd = false → ∀ x ∈ L, x.1 ≠ 1) →
    lps (ky p) q q.length tr (L.map Prod.fst) uf bb rd = true → False := by
  intro tr p' q' L uf bb rd ht
  induction ht generalizing L uf bb rd with
  | nil => intro _ _ _ _ _ h; cases h
  | @cons tr p1 q1 f p' q' I0 I1 ht hp1 h1 hc0 ih =>
    intro hc hs hu hb hd h
    have hc1 : G.CT V p1 ((p1.c, f) :: L) p := .cons hc0 hc
    have hs1 : Sq ((p1.c, f) :: L) (q1.map val) (q.map val) := .cons h1 hs
    have e8 : ky p1 / 8 = p1.c := ky8 p1
    have h : ((Nat.beq (ky p1) (ky p) && ((!(bb || (Nat.beq (ky p1 / 8) 0 && !q1.isEmpty)) && (Nat.beq q1.length q.length || (Nat.ble q1.length q.length && !(uf || !f)))) || (!(rd || Nat.beq (ky p1 / 8) 1) && eqL q1 q) ||
      loc (ky p1 / 8 :: L.map Prod.fst) q1 1 || loc (ky p1 / 8 :: L.map Prod.fst) q1 2 || loc (ky p1 / 8 :: L.map Prod.fst) q1 3)) ||
      lps (ky p) q q.length tr (ky p1 / 8 :: L.map Prod.fst) (uf || !f) (bb || (Nat.beq (ky p1 / 8) 0 && !q1.isEmpty)) (rd || Nat.beq (ky p1 / 8) 1)) = true := h
    rw [e8] at h
    have hu1 : (uf || !f) = false → ∀ x ∈ (p1.c, f) :: L, x.2 = true := fun e x hx => by
      rw [Bool.or_eq_false_iff] at e
      rcases List.mem_cons.1 hx with rfl | hx
      · simpa using e.2
      · exact hu e.1 x hx
    have hd1 : (rd || Nat.beq p1.c 1) = false → ∀ x ∈ (p1.c, f) :: L, x.1 ≠ 1 := fun e x hx => by
      rw [Bool.or_eq_false_iff] at e
      rcases List.mem_cons.1 hx with rfl | hx
      · intro h; simp only at h; rw [h] at e; cases e.2
      · exact hd e.1 x hx
    have hb1 : (bb || (Nat.beq p1.c 0 && !q1.isEmpty)) = false → (p1.c, f) :: L = fl (((p1.c, f) :: L).map Prod.fst) q1.length ∧ q.length = lnL (((p1.c, f) :: L).map Prod.fst) q1.length ∧ ∀ x ∈ (p1.c, f) :: L, x.1 = 0 → x.2 = false := fun e => by
      rw [Bool.or_eq_false_iff] at e
      obtain ⟨b1, b2, b3⟩ := hb e.1
      have hq : p1.c = 0 → q1 = [] := fun h => by rw [h] at e; simpa using e.2
      obtain ⟨o1, o2⟩ := one_nz (c := p1.c) (Q := q1.map val) (I := I0) (fun h a t h' => by rw [hq h] at h'; cases h')
      rw [h1] at o1 o2; simp only [List.length_map] at o1 o2
      refine ⟨?_, ?_, fun x hx h => ?_⟩
      · simp only [List.map_cons, fl, ← o1, ← o2]; rw [← b1]
      · simp only [List.map_cons, lnL, ← o2]; exact b2
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp only at h ⊢; rw [o1, hq h, h]; rfl
        · exact b3 x hx h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true] at h
      have epp : p1 = p := ky_inj (Nat.eq_of_beq_eq_true h.1)
      subst epp
      have h := h.2
      simp only [Bool.or_eq_true, or_assoc] at h
      rcases h with h | h | h | h | h
      · rw [Bool.and_eq_true] at h
        have hbb := not_t h.1
        obtain ⟨b1, b2, b3⟩ := hb1 hbb
        generalize hv : ((p1.c, f) :: L).map Prod.fst = v at b1 b2
        have hst : Steady v q1.length := by
          have h2 := h.2
          rw [Bool.or_eq_true, Bool.and_eq_true] at h2
          rcases h2 with h2 | h2
          · exact .inl (b2.symm.trans (Nat.eq_of_beq_eq_true h2).symm)
          · refine .inr ⟨b2 ▸ Nat.le_of_ble_eq_true h2.1, ?_⟩
            rw [← b1]; exact hu1 (not_t h2.2)
        -- 지금 길이에서도 같은 길이 되풀이된다
        have hfl : fl v q.length = (p1.c, f) :: L := by
          rcases hst with e | ⟨e1, e2⟩
          · rw [b2, e, ← b1]
          · rw [(fl_shift e2 (b2 ▸ e1)).1, ← b1]
        have hst2 : Steady v q.length := by
          rcases hst with e | ⟨e1, e2⟩
          · rw [b2, e]; exact .inl e
          · obtain ⟨s1, s2⟩ := fl_shift e2 (b2 ▸ e1 : q1.length ≤ q.length)
            exact .inr ⟨by omega, by rw [s1]; exact e2⟩
        refine G.loop V hp (fun m => ?_) hr
        obtain ⟨r1, _⟩ := hst2.rep m
        obtain ⟨s, hs2⟩ := runL_noB (l := Rp m v) (Q := q.map val) (I := I) (by
          rw [List.length_map, r1, hfl]; exact fun x hx => b3 x (mem_Rp hx))
        rw [List.length_map, r1, hfl] at hs2
        exact ⟨_, s, Rp_len (by simp) m, hc1.rep m, hs2⟩
      · rw [Bool.and_eq_true] at h
        have hrd := hd1 (not_t h.1)
        have eq := eqL_ok h.2
        subst eq
        have key : ∀ {L Q Q'}, (∀ x ∈ L, x.1 ≠ 1) → Sq L Q Q' → ∀ I, runL L Q I = some (Q', I) := by
          intro L; induction L with
          | nil => intro Q Q' _ hs I; cases hs; rfl
          | cons a L ih =>
            intro Q Q' hn hs I
            cases hs with
            | @cons c f _ _ Q1 _ I0 I1 h1 h2 =>
              have hc1 : c ≠ 1 := hn (c, f) (List.mem_cons_self ..)
              have : one c Q I = (Q1, I, f) := by
                match c, hc1 with
                | 0, _ => cases Q <;> (cases h1; rfl)
                | 2, _ => rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> (cases h1; rfl)
                | 3, _ => cases Q <;> (cases h1; rfl)
                | n+4, _ => cases h1; rfl
              unfold runL; rw [this]; simp only [if_true]; exact ih (fun x hx => hn x (List.mem_cons_of_mem _ hx)) h2 I
        exact rep_loop hp (by simp) hc1 (fun Q => Q = q1.map val) rfl (fun Q I e => ⟨_, I, by rw [e]; exact key hrd hs1 I, rfl⟩) hr
      · exact loc_ok hp (by simp) hc1 hs1 h hr
      · exact loc_ok hp (by simp) hc1 hs1 h hr
      · exact loc_ok hp (by simp) hc1 hs1 h hr
    · exact ih hc1 hs1 hu1 hb1 hd1 h

end
end Aheui
#print axioms Aheui.lps_ok
