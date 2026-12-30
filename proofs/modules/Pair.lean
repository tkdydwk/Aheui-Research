import Side
/-! # 읽으면서 자라는 되풀이
  글자를 읽는 되풀이 가운데 몇 개는 이웃한 두 값의 합을 적어 두어서 두 입력을 같게 만들지 못한다. 그래서 입력의 수를 센다.
  이 되풀이가 0 을 만나 빠져나가도 닿는 자리는 몇 안 되고, 큐에 값이 둘 이상 있는 동안에는 그 안을 돌 뿐 아무것도 찍지 않는다. 그런 자리들의 모임을 `clz` 가 찾는다.
  맨 앞의 값에 대해서는 같은 값이 몇 개 이어지는지와 그것이 0 인지만 적는다. -/
namespace Aheui
noncomputable section
variable {g : List (List Char)}

def Lnk (G : Tile g) (V : View2) (p : Ps) (f : Bool) (p' : Ps) : Prop := G.Clr V p f p' ∧ Lnd G V p f p'
theorem edge2 (G : Tile g) (V) {p : Ps} (hp : p.c < 5) {f n l i T} (h : veval wrap64 g n (next g (G.k V p) f) 21 l i = some T) :
    (Stops wrap64 g (next g (G.k V p) f) ∧ ∃ k', Land g (next g (G.k V p) f) k' ∧ nmAt g k'.r k'.c = none ∧ Hg g k'.r k'.c) ∨ ∃ p', Lnk G V p f p' := by
  obtain ⟨k', hl⟩ := veval_land h
  cases e : nmAt g k'.r k'.c with
  | none =>
    left
    have hh := land_hg hl
    obtain ⟨ch, h1, h2⟩ := land_hg hl
    have hf : fetch g k' = opOf ch := by unfold fetch; rw [h1]
    refine ⟨?_, k', hl, e, hh⟩
    rcases G.rest _ _ _ h1 h2 e with e | e
    · exact (halt_stops (hf.trans e)).back (land_to hl)
    · exact (print_stops (hf.trans e)).back (land_to hl)
  | some y =>
    right
    obtain ⟨p', h1, h2, h3, h4⟩ := G.step V hp hl e
    refine ⟨p', ⟨h1, h2 ▸ h3, fun n l i T h => ?_⟩, k', hl, h2 ▸ e, h1⟩
    obtain ⟨n', a, b⟩ := land_to (w := wrap64) hl _ _ _ _ h
    exact ⟨n', a, by unfold Tile.Run; rw [← h4]; exact b⟩

/-! ### 옆 칸 규칙 -/

/-- 길의 표 E 에 x 에서 (v, s, d) 로 떠나 y 로 가는 길이 있는가 -/
def hasE (F : Nat) (E : List (Nat × Nat)) (v : Bool) (a : Bool × Bool × Nat × Nat) : Bool := E.any fun e =>
  Nat.beq (e.1 / 2 / 8) a.2.2.1 && Nat.beq (e.2 / 8) a.2.2.2 && outF F (Nat.div (e.1 / 2) 8) (Nat.testBit (e.1 / 2) 2) (Nat.testBit (e.1 / 2) 1) (Nat.testBit (e.1 / 2) 0) fun v1 s1 d1 =>
    v1 == v && s1 == a.1 && (d1 ^^ !(Nat.beq (e.1 % 2) 1)) == a.2.1
def adjB (F : Nat) (E : List (Nat × Nat)) (key : Nat) (f : Bool) : Bool := outF F (Nat.div key 8) (Nat.testBit key 2) (Nat.testBit key 1) (Nat.testBit key 0) fun v s d1 =>
  !s && [true, false].any fun δ => (eK δ).all (hasE F E v) && (eL δ).contains (d1 ^^ !f, Nat.div key 8)

def ELn (G : Tile g) (V : View2) (E : List (Nat × Nat)) : Prop := ∀ a ∈ E, ∃ p f p', p.c < 5 ∧ a = (ekey (ky p) f, ky p') ∧ Lnk G V p f p'

theorem ekey_dec (k : Nat) (f : Bool) : ekey k f / 2 = k ∧ Nat.beq (ekey k f % 2) 1 = f := by
  have e : ekey k f = 2 * k + f.toNat := by cases f <;> rfl
  rw [e]; cases f
  · refine ⟨by simp, ?_⟩; rw [show (2 * k + false.toNat) % 2 = 0 by simp]; rfl
  · refine ⟨by simp; omega, ?_⟩; rw [show (2 * k + true.toNat) % 2 = 1 by simp]; rfl

theorem out_f (t : Vw) (v s d f) : t.out v s d f = ((t.out v s d true).1, (t.out v s d true).2.1, (t.out v s d true).2.2 ^^ !f) := by cases t <;> cases f <;> simp [Vw.out]

variable {T : List (List Nat)} {N H : List Nat}
theorem adjB_ok (hT : TabOk T N H) (hS : SideOk T) {G : Tile g} {V XA XB Fm E p f} (h : Sv T N H (G.wd V) XA XB Fm) (hE : ELn G V E) (hp : p.c < 5) (ha : adjB Fm E (ky p) f = true)
    {k'} (hl : Land g (next g (G.k V p) f) k') (h0 : nmAt g k'.r k'.c = none) (hh : Hg g k'.r k'.c) : False := by
  unfold adjB at ha
  obtain ⟨b1, b2, b3⟩ := ky_bits p
  rw [ky8, b1, b2, b3] at ha
  have ha := outF_ok (h.f p.c hp) ha
  simp only [Bool.and_eq_true, List.any_eq_true] at ha
  obtain ⟨a1, δ, _, a2, a3⟩ := ha
  have a1 := not_t a1
  generalize hv : ((G.wd V).ty p.c).out p.v p.s p.d true = o at a1 a2 a3
  have ho : ((G.wd V).ty p.c).out p.v p.s p.d f = (o.1, false, o.2.2 ^^ !f) := by rw [out_f, hv, a1]
  obtain ⟨m1, m2, m3⟩ := G.hit V hp hl ho
  generalize hvv : (o.1 ^^ V.a) = v' at m1 m2 m3
  generalize hof : G.off v' p.c = of at m1 m3
  -- 아는 길 하나가 뜻하는 것
  have one : ∀ a ∈ eK δ, G.off v' a.2.2.1 = G.off v' a.2.2.2 ∧ Hit (lineOf g v' (G.off v' a.2.2.1)) (onLine g v' (G.off v' a.2.2.1)) (if a.1 then 2 else 1) (a.2.1 ^^ V.x o.1) (G.psn v' a.2.2.1) (G.psn v' a.2.2.2) := fun a ha => by
    have hh := List.all_eq_true.1 a2 a ha
    unfold hasE at hh
    obtain ⟨e, he, hh⟩ := List.any_eq_true.1 hh
    obtain ⟨p1, f1, p2, hp1, rfl, hc⟩ := hE e he
    obtain ⟨d1, d2⟩ := ekey_dec (ky p1) f1
    obtain ⟨c1, c2, c3⟩ := ky_bits p1
    simp only [Bool.and_eq_true] at hh
    rw [d1, d2, c1, c2, c3] at hh
    obtain ⟨⟨h1, h2⟩, h3⟩ := hh
    have h1 : p1.c = a.2.2.1 := (ky8 p1).symm.trans (Nat.eq_of_beq_eq_true h1)
    have h2 : p2.c = a.2.2.2 := (ky8 p2).symm.trans (Nat.eq_of_beq_eq_true h2)
    rw [ky8] at h3
    have h3 := outF_ok (h.f p1.c hp1) h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h3
    have ho1 : ((G.wd V).ty p1.c).out p1.v p1.s p1.d f1 = (o.1, a.1, a.2.1) := by rw [out_f, h3.1.1, h3.1.2, h3.2]
    obtain ⟨k1, l1, l2, _⟩ := hc.2
    obtain ⟨n1, n2, n3⟩ := G.hit V hp1 l1 ho1
    rw [hvv] at n1 n2 n3
    obtain ⟨r1, r2⟩ := G.lone _ _ _ _ _ l2 (G.name p2.c hc.1.2.1)
    have hpos : k1.pos = G.psn v' p2.c := by unfold Ctl.pos Tile.psn; rw [n2, dirOf_vert, r1, r2]
    have hoff : k1.oth = G.off v' p2.c := by unfold Ctl.oth Tile.off; rw [n2, dirOf_vert, r1, r2]
    rw [hpos] at n3
    rw [← h1, ← h2]; exact ⟨n1.symm.trans hoff, n3⟩
  -- 네 칸은 모두 한 줄에 있다
  have o12 := (one (true, δ, 1, 2) (by simp [eK])).1
  have o32 := (one (true, !δ, 3, 2) (by simp [eK])).1
  have o30 := (one (true, δ, 3, 0) (by simp [eK])).1
  simp only at o12 o32 o30
  have hpc : p.c = 1 ∨ p.c = 2 := by
    have := List.contains_iff_mem.1 a3
    simp only [eL, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    rcases this with h | h | h
    · exact .inr h.2
    · exact .inl h.2
    · exact .inr h.2
  have offs : ∀ x, x < 4 → G.off v' x = of := fun x hx => by
    have h1 : G.off v' 2 = of := by rcases hpc with e | e <;> rw [e] at hof <;> omega
    match x, hx with
    | 0, _ => omega
    | 1, _ => omega
    | 2, _ => exact h1
    | 3, _ => omega
  have hq : ∀ x, x < 4 → lnAt g v' of (G.psn v' x) = some x := fun x hx => by
    have := offs x hx
    unfold Tile.off at this; unfold lnAt Tile.psn
    cases v' with
    | true => simp only [if_true] at this ⊢; rw [← this]; exact G.name x (by omega)
    | false => simp only [Bool.false_eq_true, if_false] at this ⊢; rw [← this]; exact G.name x (by omega)
  have hpk : onLine g v' of k'.pos ∧ lnAt g v' of k'.pos = none := by
    rw [← m1]; unfold onLine lnAt Ctl.pos Ctl.oth; rw [m2, dirOf_vert]
    cases v' <;> exact ⟨hh, h0⟩
  refine side_line hT hS (d := δ ^^ V.x o.1) (line_in g v' of) (ln_names G v' of) hq (fun a ha => ?_) (a := (((o.2.2 ^^ !f) ^^ V.x o.1), p.c)) ?_ (m := k'.pos) m3 hpk.1 hpk.2
  · have conv : ∀ b ∈ eK δ, Hit (lineOf g v' of) (onLine g v' of) (if b.1 then 2 else 1) (b.2.1 ^^ V.x o.1) (G.psn v' b.2.2.1) (G.psn v' b.2.2.2) := fun b hb => by
      have := (one b hb).2
      rwa [offs _ (by have : ∀ δ, ∀ b ∈ eK δ, b.2.2.1 < 4 := by decide
                      exact this δ b hb)] at this
    have hx : (a.1, a.2.1 ^^ V.x o.1, a.2.2) ∈ eK δ := by
      revert ha; cases V.x o.1 <;> cases δ <;> simp [eK] <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    have := conv _ hx
    simpa using this
  · have := List.contains_iff_mem.1 a3
    revert this; cases V.x o.1 <;> cases δ <;> cases (o.2.2 ^^ !f) <;> simp [eL]

/-! ### 자리들의 모임 -/

/-- 맨 앞의 값이 h 개 이어지고(z 이면 0 이다) 큐에 값이 둘 이상일 때, 명령 c 가 보내는 쪽과 그 뒤의 맨 앞 -/
def nx3 (c h : Nat) (z : Bool) : List (Bool × Nat × Bool) := match c with
  | 0 => let r := fun z => if Nat.ble 2 h then (h - 1, z) else (1, false)
         if z then [(false, r true)] else [(true, r false), (false, r true)]
  | 2 => [(true, if Nat.ble 3 h then (h - 2, z) else (1, false))]
  | 3 => [(true, if Nat.ble 3 h then h else h + 1, z)]
  | _ => [(true, h, z)]
abbrev Z3 := Nat × Nat × Bool
/-- 갈 수 없는 길의 목록에 있는가. 둘째 항이 거짓이면 맨 앞이 0 일 때만이다. -/
def ddB (D : List (Nat × Bool)) (e : Nat) (z : Bool) : Bool := D.any fun a => Nat.beq a.1 e && (a.2 || z)
/-- 모르는 길을 만나면 배치를 살핀다. D 는 갈 수 없는 길이다. -/
def clz (T : List (List Nat)) (N : List Nat) : Nat → (XA XB : List Nat) → (F : Nat) → List (Nat × Nat) → List (Nat × Bool) → List Z3 → List Z3 → Bool
  | 0, _, _, _, _, _, _, _ => false
  | _+1, _, _, _, _, _, [], _ => true
  | n+1, XA, XB, F, E, D, (key, h, z) :: t, seen =>
    if seen.contains (key, h, z) then clz T N n XA XB F E D t seen else
    match (nx3 (key / 8) h z).find? fun o => (fnd (ekey key o.1) E).isNone && !(ddB D (ekey key o.1) o.2.2) with
    | some o => brn (fun XA XB Z m F y a v s d _ _ _ _ => svK N XA XB Z m a fun XA XB => clz T N n XA XB F ((ekey key o.1, kyK y v s d) :: E) D ((key, h, z) :: t) seen) T XA XB F key o.1 &&
        (o.2.2 || adjB F E key o.1) && clz T N n XA XB F E ((ekey key o.1, !o.2.2) :: D) ((key, h, z) :: t) seen
    | none => clz T N n XA XB F E D (((nx3 (key / 8) h z).filterMap fun o => (fnd (ekey key o.1) E).map fun k => (k, o.2)) ++ t) ((key, h, z) :: seen)

/-- 옳은 실행은 p 를 f 쪽으로 (z 이면 맨 앞에 0 을 두고) 떠나지 않는다 -/
def Nev (G : Tile g) (V : View2) (p : Ps) (f z : Bool) : Prop := ∀ n l i T, veval wrap64 g n (next g (G.k V p) f) 21 l i = some T → Sg T → (z = true → ∃ t, l = 0 :: t) → False
/-- 자리의 모임 S 는 큐에 값이 둘 이상인 동안 벗어날 수 없다 -/
def Cl3 (G : Tile g) (V : View2) (S : Z3 → Prop) : Prop := ∀ s, S s → ∃ p, p.c < 5 ∧ s.1 = ky p ∧ ∀ o ∈ nx3 p.c s.2.1 s.2.2, (∃ p', Lnk G V p o.1 p' ∧ S (ky p', o.2)) ∨ Nev G V p o.1 o.2.2

theorem ELn.get {G : Tile g} {V E p f b} (h : ELn G V E) (hm : (ekey (ky p) f, b) ∈ E) : ∃ p', b = ky p' ∧ Lnk G V p f p' := by
  obtain ⟨p1, f1, p', _, e, h2⟩ := h _ hm
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e3, rfl⟩ := ekey_inj e1
  rw [ky_inj e3]; exact ⟨p', e2, h2⟩

theorem clz_ok (hT : TabOk T N H) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) (hS : SideOk T) {G : Tile g} {V} : ∀ n {XA XB F E D todo seen}, Sv T N H (G.wd V) XA XB F → ELn G V E →
    (∀ e ∈ D, ∀ p f, p.c < 5 → e.1 = ekey (ky p) f → Nev G V p f (!e.2)) → (∀ s ∈ todo, ∃ p, p.c < 5 ∧ s.1 = ky p) →
    (∀ s ∈ seen, ∃ p, p.c < 5 ∧ s.1 = ky p ∧ ∀ o ∈ nx3 p.c s.2.1 s.2.2, (∃ p', Lnk G V p o.1 p' ∧ ((ky p', o.2) ∈ seen ∨ (ky p', o.2) ∈ todo)) ∨ Nev G V p o.1 o.2.2) →
    clz T N n XA XB F E D todo seen = true → ∃ S : Z3 → Prop, Cl3 G V S ∧ (∀ s ∈ todo, S s) ∧ ∀ s ∈ seen, S s := by
  intro n; induction n with
  | zero => intro XA XB F E D todo seen _ _ _ _ _ h; cases h
  | succ n ih =>
    intro XA XB F E D todo seen hW hE hD ht hs h
    cases todo with
    | nil =>
      refine ⟨fun s => s ∈ seen, fun s hm => ?_, fun _ h => (nomatch h), fun _ h => h⟩
      obtain ⟨p, h1, h2, h3⟩ := hs s hm
      refine ⟨p, h1, h2, fun o ho => ?_⟩
      rcases h3 o ho with ⟨p', a, b⟩ | h
      · exact .inl ⟨p', a, b.resolve_right (fun h => nomatch h)⟩
      · exact .inr h
    | cons s t =>
      obtain ⟨key, r, z⟩ := s
      obtain ⟨p, hp, hk⟩ := ht _ (List.mem_cons_self ..)
      have hk : key = ky p := hk
      subst hk
      unfold clz at h
      rw [show ky p / 8 = p.c from ky8 p] at h
      split at h
      · rename_i hm
        have hm : (ky p, r, z) ∈ seen := List.contains_iff_mem.1 hm
        obtain ⟨S, h1, h2, h3⟩ := ih hW hE hD (fun s h => ht s (List.mem_cons_of_mem _ h)) (fun s1 h1 => by
          obtain ⟨p1, a1, a2, a3⟩ := hs s1 h1
          refine ⟨p1, a1, a2, fun o ho => ?_⟩
          rcases a3 o ho with ⟨p', a, b⟩ | h
          · refine .inl ⟨p', a, ?_⟩
            rcases b with b | b
            · exact .inl b
            · rcases List.mem_cons.1 b with b | b
              · exact .inl (b ▸ hm)
              · exact .inr b
          · exact .inr h) h
        exact ⟨S, h1, fun s1 h' => by rcases List.mem_cons.1 h' with rfl | h'; exact h3 _ hm; exact h2 _ h', h3⟩
      · split at h
        · -- 모르는 길
          rename_i o hf
          rw [Bool.and_eq_true, Bool.and_eq_true] at h
          by_cases hx : ∃ p', Lnk G V p o.1 p'
          · obtain ⟨p', hc⟩ := hx
            obtain ⟨Z, m, F', a, first, o1, g1, g2⟩ := brn_ok hT hl hW hp hc.1.1 h.1.1
            obtain ⟨XA', XB', g3, g4⟩ := sv_ok hT hN g1 g2
            refine ih g3 (fun x hx => ?_) hD ht hs g4
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨p, o.1, p', hp, rfl, hc⟩
            · exact hE x hx
          · have h2 := h.1.2
            have nev : Nev G V p o.1 o.2.2 := fun n l i T e hs hz => by
              rcases edge2 G V hp e with ⟨a1, k', a2, a3, a4⟩ | h'
              · cases hz0 : o.2.2 with
                | true =>
                  obtain ⟨t, rfl⟩ := hz hz0
                  exact no_stop ⟨0, t, rfl, by decide, by decide⟩ a1 e hs
                | false => rw [hz0] at h2; exact adjB_ok hT hS hW hE hp (by simpa using h2) a2 a3 a4
              · exact hx h'
            refine ih hW hE (fun e he p1 f1 hp1 e1 => ?_) ht hs h.2
            rcases List.mem_cons.1 he with rfl | he
            · obtain ⟨e2, e3⟩ := ekey_inj e1
              rw [← ky_inj e2, ← e3, Bool.not_not]; exact nev
            · exact hD e he p1 f1 hp1 e1
        · rename_i hf
          have hf := List.find?_eq_none.1 hf
          have hstep : ∀ o ∈ nx3 p.c r z, (∃ p', Lnk G V p o.1 p' ∧ (ky p', o.2) ∈ ((nx3 p.c r z).filterMap fun o => (fnd (ekey (ky p) o.1) E).map fun k => (k, o.2))) ∨ Nev G V p o.1 o.2.2 := fun o ho => by
            have := hf o ho
            cases e : fnd (ekey (ky p) o.1) E with
            | some k =>
              obtain ⟨p', rfl, h1⟩ := hE.get (fnd_mem e)
              exact .inl ⟨p', h1, List.mem_filterMap.2 ⟨o, ho, by rw [e]; rfl⟩⟩
            | none =>
              rw [e] at this
              simp only [Option.isNone_none, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at this
              obtain ⟨a, ha, h2⟩ := List.any_eq_true.1 this
              rw [Bool.and_eq_true] at h2
              have h3 := hD a ha p o.1 hp (Nat.eq_of_beq_eq_true h2.1)
              refine .inr fun n l i T e hs hz => h3 n l i T e hs fun h4 => hz ?_
              have h5 := h2.2; revert h5 h4; cases a.2 <;> cases o.2.2 <;> simp
          obtain ⟨S, h1, h2, h3⟩ := ih hW hE hD (fun s hs' => by
            rcases List.mem_append.1 hs' with h | h
            · obtain ⟨o, ho, h⟩ := List.mem_filterMap.1 h
              cases e : fnd (ekey (ky p) o.1) E with
              | none => rw [e] at h; cases h
              | some k =>
                rw [e] at h; cases h
                obtain ⟨p', rfl, h1⟩ := hE.get (fnd_mem e)
                exact ⟨p', h1.1.2.1, rfl⟩
            · exact ht s (List.mem_cons_of_mem _ h)) (fun s1 h1 => by
            rcases List.mem_cons.1 h1 with rfl | h1
            · refine ⟨p, hp, rfl, fun o ho => ?_⟩
              rcases hstep o ho with ⟨p', a, b⟩ | h
              · exact .inl ⟨p', a, .inr (List.mem_append_left _ b)⟩
              · exact .inr h
            · obtain ⟨p1, a1, a2, a3⟩ := hs s1 h1
              refine ⟨p1, a1, a2, fun o ho => ?_⟩
              rcases a3 o ho with ⟨p', a, b⟩ | h
              · refine .inl ⟨p', a, ?_⟩
                rcases b with b | b
                · exact .inl (List.mem_cons_of_mem _ b)
                · rcases List.mem_cons.1 b with b | b
                  · exact .inl (b ▸ List.mem_cons_self ..)
                  · exact .inr (List.mem_append_right _ b)
              · exact .inr h) h
          exact ⟨S, h1, fun s1 h' => by
            rcases List.mem_cons.1 h' with rfl | h'
            · exact h3 _ (List.mem_cons_self ..)
            · exact h2 _ (List.mem_append_right _ h'), fun s1 h' => h3 _ (List.mem_cons_of_mem _ h')⟩


/-! ### 큐가 값 하나로 줄 때까지 -/

/-- 큐의 값이 모두 64비트 안에 있다 -/
def Wok (Q : List Int) : Prop := ∀ a ∈ Q, wrap64 a = a
theorem one_wok {c Q I} (h : Wok Q) (hI : ∀ x ∈ I, x.toNat < 2^63) : Wok (one c Q I).1 ∧ (one c Q I).2.1 <:+ I := by
  match c with
  | 0 => cases Q with
    | nil => exact ⟨h, List.suffix_refl _⟩
    | cons a t => exact ⟨fun x hx => h x (List.mem_cons_of_mem _ hx), List.suffix_refl _⟩
  | 1 => cases I with
    | nil => exact ⟨fun x hx => by rcases List.mem_append.1 hx with h' | h'; exact h x h'; rw [List.mem_singleton.1 h']; decide, List.suffix_refl _⟩
    | cons c I => exact ⟨fun x hx => by
        rcases List.mem_append.1 hx with h' | h'
        · exact h x h'
        · rw [List.mem_singleton.1 h']; have := hI c (List.mem_cons_self ..); unfold wrap64; omega, List.suffix_cons _ _⟩
  | 2 => rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩
         · exact ⟨h, List.suffix_refl _⟩
         · exact ⟨h, List.suffix_refl _⟩
         · exact ⟨fun x hx => by
             rcases List.mem_append.1 hx with h' | h'
             · exact h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
             · rw [List.mem_singleton.1 h']; exact wrap_wrap _, List.suffix_refl _⟩
  | 3 => cases Q with
    | nil => exact ⟨h, List.suffix_refl _⟩
    | cons a t => exact ⟨fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact h _ (List.mem_cons_self ..); exact h x hx, List.suffix_refl _⟩
  | n+4 => exact ⟨h, List.suffix_refl _⟩

/-- 맨 앞의 값이 h 개 이어지고, z 이면 0 이다 -/
def Fr (Q : List Int) (h : Nat) (z : Bool) : Prop := ∃ a t, Q = List.replicate h a ++ t ∧ 1 ≤ h ∧ h ≤ 3 ∧ (z = true → a = 0)
theorem Fr.one {Q : List Int} (h : Q ≠ []) : Fr Q 1 false := by
  cases Q with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, t, rfl, by decide, by decide, fun h => nomatch h⟩

/-- 한 걸음이 `nx3` 에 적혀 있다 -/
theorem nx3_ok {c h z Q I} (hc : c < 5) (hF : Fr Q h z) (h2 : 2 ≤ Q.length) : ∃ o ∈ nx3 c h z, (one c Q I).2.2 = o.1 ∧ Fr (one c Q I).1 o.2.1 o.2.2 := by
  obtain ⟨a, t, rfl, h1, h3, hz⟩ := hF
  match c, hc with
  | 0, _ =>
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have e1 : one 0 (List.replicate (k+1) a ++ t) I = (List.replicate k a ++ t, I, decide (a ≠ 0)) := by simp [one, List.replicate_succ]
    have hne : List.replicate k a ++ t ≠ [] := fun e => by have := congrArg List.length e; rw [List.length_append, List.length_replicate] at this h2; have : k + t.length = 0 := this; omega
    have fr : ∀ z', (z' = true → a = 0) → Fr (List.replicate k a ++ t) (if Nat.ble 2 (k+1) then (k+1-1, z') else (1, false) : Nat × Bool).1 (if Nat.ble 2 (k+1) then (k+1-1, z') else (1, false) : Nat × Bool).2 := fun z' hz' => by
      split
      · rename_i h; have := Nat.le_of_ble_eq_true h; exact ⟨a, t, rfl, by omega, by omega, hz'⟩
      · exact Fr.one hne
    rw [e1]
    cases z with
    | true => exact ⟨_, List.mem_cons_self .., by simp [hz rfl], fr true (fun _ => hz rfl)⟩
    | false =>
      by_cases ha : a = 0
      · exact ⟨(false, _), List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [ha], fr true (fun _ => ha)⟩
      · exact ⟨(true, _), List.mem_cons_self .., by simp [ha], fr false (fun h => nomatch h)⟩
  | 1, _ => exact ⟨_, List.mem_cons_self .., by cases I <;> rfl, by
      cases I with
      | nil => exact ⟨a, t ++ [-1], by simp [one], h1, h3, hz⟩
      | cons x I => exact ⟨a, t ++ [(x.toNat : Int)], by simp [one], h1, h3, hz⟩⟩
  | 2, _ =>
    by_cases h4 : 3 ≤ h
    · have : h = 3 := by omega
      subst this
      exact ⟨_, List.mem_cons_self .., rfl, ⟨a, t ++ [wrap64 (a + a)], by simp [one, List.replicate_succ], Nat.le_refl 1, (by decide : (1:Nat) ≤ 3), hz⟩⟩
    · refine ⟨(true, 1, false), by simp only [nx3]; rw [if_neg (fun h => h4 (Nat.le_of_ble_eq_true h))]; exact List.mem_cons_self .., ?_⟩
      generalize List.replicate h a ++ t = Q at h2
      rcases Q with _ | ⟨x, _ | ⟨y, r⟩⟩
      · simp at h2
      · simp at h2
      · exact ⟨rfl, Fr.one (by simp [one])⟩
  | 3, _ =>
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    have e1 : one 3 (List.replicate (k+1) a ++ t) I = (List.replicate (k+2) a ++ t, I, true) := by simp [one, List.replicate_succ]
    rw [e1]
    refine ⟨_, List.mem_cons_self .., rfl, ?_⟩
    simp only
    split
    · rename_i h; have := Nat.le_of_ble_eq_true h
      exact ⟨a, a :: t, by simp [List.replicate_succ'], by omega, by omega, hz⟩
    · rename_i h; exact ⟨a, t, rfl, by omega, by have : ¬ 3 ≤ k + 1 := fun h' => h (Nat.ble_eq_true_of_le h'); omega, hz⟩
  | 4, _ => exact ⟨_, List.mem_cons_self .., rfl, ⟨a, t, rfl, h1, h3, hz⟩⟩

/-- **모임 안에서는 큐가 값 하나 이하로 줄어야 끝날 수 있다.** 그동안 찍는 것은 없다. -/
theorem cl3_run {G : Tile g} {V} {S : Z3 → Prop} (hS : Cl3 G V S) : ∀ n {p h z Q I T}, p.c < 5 → S (ky p, h, z) → Fr Q h z → Wok Q → (∀ x ∈ I, x.toNat < 2^63) → Sg T → G.Run V n p Q I T →
    ∃ n' p' Q' I', p'.c < 5 ∧ Q'.length ≤ 1 ∧ Wok Q' ∧ I' <:+ I ∧ G.Run V n' p' Q' I' T := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p h z Q I T hp hs hF hw hI hT hr
    by_cases h2 : 2 ≤ Q.length
    · obtain ⟨p1, hp1, e1, hstep⟩ := hS _ hs
      have := ky_inj e1; subst this
      obtain ⟨o, ho, o1, o2⟩ := nx3_ok (I := I) hp hF h2
      obtain ⟨n1, a1, a2⟩ := G.run_one V hp hr
      obtain ⟨w1, w2⟩ := one_wok (c := p.c) hw hI
      rw [o1] at a2
      rcases hstep o ho with ⟨p', b1, b2⟩ | b
      · obtain ⟨n2, c1, c2⟩ := b1.1.2.2 _ _ _ _ a2
        obtain ⟨n3, p3, Q3, I3, d1, d2, d3, d4, d5⟩ := ih n2 (by omega) b1.1.2.1 b2 o2 w1 (fun x hx => hI x (w2.subset hx)) hT c2
        exact ⟨n3, p3, Q3, I3, d1, d2, d3, d4.trans w2, d5⟩
      · refine (b _ _ _ _ a2 hT fun hz => ?_).elim
        obtain ⟨a, t, e, l1, _, l3⟩ := o2
        obtain ⟨k, e2⟩ : ∃ k, o.2.1 = k + 1 := ⟨o.2.1 - 1, by omega⟩
        rw [e, e2, l3 hz]; exact ⟨List.replicate k 0 ++ t, by simp [List.replicate_succ]⟩
    · exact ⟨n, p, Q, I, hp, by omega, hw, List.suffix_refl _, hr⟩

end
end Aheui
#print axioms Aheui.clz_ok
#print axioms Aheui.cl3_run
