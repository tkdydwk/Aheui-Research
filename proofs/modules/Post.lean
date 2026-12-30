import Zeros
/-! # 0 이 나온 뒤의 배치 탐색
  상수만 두 배 하다가 넘쳐 0 이 된 뒤에는 `ㅊ` 이 아직 모르는 쪽으로 간다. `srch` 는 거기서부터 값을 계산하며 따라가다가, 모르는 데로 나갈 때마다 가능한 배치를 모두 살핀다.
  배치에 대해 아는 것은 `Scan` 과 같은 꼴(`XA`, `XB`, `F`)로 가지고 다닌다. -/
namespace Aheui
noncomputable section

/-! ### 함수 -/

/-- 줄 위의 칸 m 마다, 그 칸을 지나는 다른 축의 줄에는 m 의 다른 칸이 없다 -/
def cutA (N : List Nat) (m : Nat) (l : List Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (cut2 N m y x) fun x => bif' (emp x) true (ih (Nat.succ y) fun t => k (x :: t))) (ih (Nat.succ y) fun t => k (x :: t))) l 0 k
/-- 지금 줄에 대해 아는 것을 적어 둔다 -/
def svK (N : List Nat) (XA XB : List Nat) (Z m : Nat) (a : Bool) (k : List Nat → List Nat → Bool) : Bool :=
  put2 m Z (Bool.rec XA XB a) fun l => cutA N m (Bool.rec XB XA a) fun l' => Bool.rec (k l l') (k l' l) a
/-- 이미 아는 칸 c 에 (v, s, d) 로 왔을 때 떠나는 쪽 -/
def outF (F c : Nat) (v s d : Bool) (k : Bool → Bool → Bool → Bool) : Bool :=
  frc (fld F c) fun f => bif' (Nat.ble 16 f) (frc (Bool.rec (Nat.mod (Nat.div f 4) 4) (Nat.mod f 4) v) fun b => bif' (Nat.beq b 0) false (k v s (Bool.rec (!d) d (Nat.beq b 1))))
    (bif' (Nat.beq f 0) false (frc (Nat.sub f 2) fun u => k (Nat.testBit u 0) (Nat.testBit u 1) (Nat.testBit u 2)))
def brm (K : K2) (T : List (List Nat)) (XA XB : List Nat) (F c : Nat) (v s d : Bool) : Bool :=
  mv2 K XA XB (Nat.shiftLeft 1 c) F v s d (nth 0 (Bool.rec XA XB v) c) (nth [] T (Nat.add (Nat.add (Bool.rec 0 10 s) (Bool.rec 0 5 d)) c)) (Bool.rec XA XB v)
/-- 아는 칸(번호 key)에서 f 쪽으로 떠난다 -/
def brn (K : K2) (T : List (List Nat)) (XA XB : List Nat) (F key : Nat) (f : Bool) : Bool :=
  frc (Nat.div key 8) fun c => outF F c (Nat.testBit key 2) (Nat.testBit key 1) (Nat.testBit key 0) fun v s d => brm K T XA XB F c v s (Bool.rec (!d) d f)

def okhd (rs : List Run1) : Bool := List.rec false (fun r _ ih => bif' (okH r.1) true ih) rs
def ded (dig : Bool) (rs : List Run1) : Bool := Bool.rec false (lst2 rs) dig
abbrev S3 := (XA XB : List Nat) → (F : Nat) → List (Nat × Nat) → Nat → Bool → List Run1 → Bool
def arrK (ih : S3) (N : List Nat) (E : List (Nat × Nat)) (key : Nat) (f dig : Bool) (rs : List Run1) : K2 := fun XA XB Z m F y a v s d _ _ _ _ =>
  svK N XA XB Z m a fun XA XB => frc (kyK y v s d) fun key' => frc (ekey key f) fun e => ih XA XB F ((e, key') :: E) key' dig rs
def brk (ih : S3) (T : List (List Nat)) (N : List Nat) (XA XB : List Nat) (F : Nat) (E : List (Nat × Nat)) (key : Nat) (f dig : Bool) (rs : List Run1) : Bool :=
  bif' (ded dig rs) true (bif' (okhd rs) (brn (arrK ih N E key f dig rs) T XA XB F key f) false)
def emk (dig : Bool) (rs : List Run1) : Bool := Bool.rec true (lst2 rs) dig
def chk1 (E : List (Nat × Nat)) (key : Nat) (dig : Bool) (rs : List Run1) (tr : List TE) : Bool :=
  bif' (ded dig rs) true (bif' (lps key (hdq rs) (hdq rs).length tr [] false false false) true (Bool.rec false (absc E key rs) dig))
/-- 값을 2^m 배 한 큐 -/
def scl (m : Nat) (q : List Nat) : List Nat := q.map fun a => a * 2^m % 18446744073709551616
/-- 두 배만 하는 되풀이에서 넘치기 직전까지 남은 바퀴 수. 맞는지는 따로 확인한다. -/
def mjp (q : List Nat) : Nat := 62 - q.foldl (fun e x => if Nat.beq x 0 then e else Nat.max e (Nat.log2 (Nat.gcd x 18446744073709551616))) 0
/-- 한 바퀴 L 이 Q 를 정확히 두 배로 만들고, 2^m 배에서도 같은 길을 간다 -/
def jok (L : List (Nat × Bool)) (Q : List Nat) (m : Nat) : Bool :=
  (match runN L Q [] with | some (q, _) => eqL q (scl 1 Q) | none => false) && (runN L (scl m Q) []).isSome
/-- 두 배만 하는 되풀이를 찾으면 넘치기 직전으로 건너뛴다 -/
def jmp (key : Nat) (q : List Nat) (n : Bool) (k : List Nat → Bool) : List TE → List (Nat × Bool) → Bool
  | [], _ => n
  | (key', f, q') :: tr, L =>
    let L := (key' / 8, f) :: L
    if Nat.beq key' key && eqL q (scl 1 q') && jok L q' (mjp q') then k (scl (mjp q' + 1) q') else jmp key q n k tr L
def jp1 (key : Nat) (rs : List Run1) (tr : List TE) (n : Bool) (k : List Run1 → Bool) : Bool := match rs with
  | [(q, z)] => jmp key q n (fun q' => k [(q', z)]) tr []
  | _ => n
def laps (ih : S3) (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (XA XB : List Nat) (F : Nat) (E : List (Nat × Nat)) (n : Nat) : Nat → Bool → List Run1 → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool → List Run1 → Bool) (fun _ _ _ => false) (fun _ lih key dig rs =>
    kn XT E (brk ih T N XA XB F E) emk (fun key dig rs tr => bif' (chk1 E key dig rs tr) true
      ((fun n : Bool => Bool.rec (jp1 key rs tr n fun rs => lih key false rs) n dig) (kn XT E (brk ih T N XA XB F E) emk (fun key dig rs _ => lih key dig rs) 40 key dig rs []))) 14 key dig rs []) n
def srch (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (n : Nat) : S3 :=
  Nat.rec (motive := fun _ => S3) (fun _ _ _ _ _ _ _ => false) (fun _ ih XA XB F E key dig rs => laps ih T N XT XA XB F E 12 key dig rs) n

/-! ### 배치에 대해 아는 것 -/

variable {T : List (List Nat)} {N H : List Nat} {W : Wd}

/-- 배치 W 가 적어 둔 것과 맞는다 -/
structure Sv (T : List (List Nat)) (N H : List Nat) (W : Wd) (XA XB : List Nat) (F : Nat) : Prop where
  ok : W.Ok
  la : XA.length = 5
  lb : XB.length = 5
  xa : ∀ z, z < 5 → ∀ i, Rix T N H (W.J false z) i → (nth 0 XA z).testBit i = true
  xb : ∀ z, z < 5 → ∀ i, Rix T N H (W.J true z) i → (nth 0 XB z).testBit i = true
  f : ∀ z, z < 5 → Fok (W.ty z) (fld F z)

theorem cutA_eq {N m} : ∀ {l : List Nat} {j k}, (List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (cut2 N m y x) fun x => bif' (emp x) true (ih (Nat.succ y) fun t => k (x :: t))) (ih (Nat.succ y) fun t => k (x :: t))) l j k : Bool) = true →
    (∀ z, z < l.length → m.testBit (j + z) = true → emp (cut2 N m (j + z) (nth 0 l z)) = false) →
    ∃ l', k l' = true ∧ l'.length = l.length ∧ ∀ z, z < l.length → nth 0 l' z = if m.testBit (j + z) = true then cut2 N m (j + z) (nth 0 l z) else nth 0 l z := by
  intro l; induction l with
  | nil => intro j k h _; exact ⟨[], h, rfl, fun z hz => absurd hz (by simp)⟩
  | cons x l ih =>
    intro j k h he
    have he' : ∀ z, z < l.length → m.testBit (Nat.succ j + z) = true → emp (cut2 N m (Nat.succ j + z) (nth 0 l z)) = false := fun z hz hm => by
      have := he (z+1) (by simpa using hz); rw [show j + (z+1) = Nat.succ j + z by rw [Nat.succ_eq_add_one]; omega] at this; exact this hm
    have h : (bif' (Nat.testBit m j) (frc (cut2 N m j x) fun x => bif' (emp x) true (List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (cut2 N m y x) fun x => bif' (emp x) true (ih (Nat.succ y) fun t => k (x :: t))) (ih (Nat.succ y) fun t => k (x :: t))) l (Nat.succ j) fun t => k (x :: t) : Bool))
      (List.rec (motive := fun _ => Nat → (List Nat → Bool) → Bool) (fun _ k => k []) (fun x _ ih y k => bif' (Nat.testBit m y) (frc (cut2 N m y x) fun x => bif' (emp x) true (ih (Nat.succ y) fun t => k (x :: t))) (ih (Nat.succ y) fun t => k (x :: t))) l (Nat.succ j) fun t => k (x :: t))) = true := h
    cases e : Nat.testBit m j with
    | true =>
      have h0 : emp (cut2 N m j x) = false := he 0 (by simp) (by simpa using e)
      rw [e, frc_eq] at h
      have h : (bif' (emp (cut2 N m j x)) true _) = true := h
      rw [h0] at h
      obtain ⟨l', h1, h2, h3⟩ := ih h he'
      refine ⟨_, h1, by simp [h2], fun z hz => ?_⟩
      cases z with
      | zero => rw [if_pos (by simpa using e)]; rfl
      | succ z => show nth 0 l' z = _; rw [h3 z (by simpa using hz), show j + (z+1) = Nat.succ j + z by rw [Nat.succ_eq_add_one]; omega]; rfl
    | false =>
      rw [e] at h
      obtain ⟨l', h1, h2, h3⟩ := ih h he'
      refine ⟨_, h1, by simp [h2], fun z hz => ?_⟩
      cases z with
      | zero => rw [if_neg (by simp [e])]; rfl
      | succ z => show nth 0 l' z = _; rw [h3 z (by simpa using hz), show j + (z+1) = Nat.succ j + z by rw [Nat.succ_eq_add_one]; omega]; rfl

theorem sv_ok (hT : TabOk T N H) (hN : N.length = 5) {XA XB Z m F a c k} (h : Cs T N H W XA XB Z m F a c) (hk : svK N XA XB Z m a k = true) : ∃ XA' XB', Sv T N H W XA' XB' F ∧ k XA' XB' = true := by
  -- 두 축을 한꺼번에: l0 은 지금 줄의 축, l1 은 다른 축
  have key : ∀ (l0 l1 : List Nat) (k' : List Nat → List Nat → Bool), l0.length = 5 → l1.length = 5 → (∀ z, z < 5 → ∀ i, Rix T N H (W.J a z) i → (nth 0 l0 z).testBit i = true) → (∀ z, z < 5 → ∀ i, Rix T N H (W.J (!a) z) i → (nth 0 l1 z).testBit i = true) →
      (put2 m Z l0 fun l => cutA N m l1 fun l' => k' l l') = true → ∃ x y, k' x y = true ∧ x.length = 5 ∧ y.length = 5 ∧ (∀ z, z < 5 → ∀ i, Rix T N H (W.J a z) i → (nth 0 x z).testBit i = true) ∧ (∀ z, z < 5 → ∀ i, Rix T N H (W.J (!a) z) i → (nth 0 y z).testBit i = true) := by
    intro l0 l1 k' n0 n1 x0 x1 hk
    obtain ⟨x, h1, h2, h3⟩ := put_eq hk
    have hc : ∀ z, z < 5 → m.testBit z = true → ∀ i, Rix T N H (W.J (!a) z) i → (cut2 N m z (nth 0 l1 z)).testBit i = true := fun z hz hm i hi => by
      unfold cut2
      refine cut_bit (x1 z hz i hi) fun z' hz' hm' hne => ?_
      rw [hN] at hz'; rw [Nat.zero_add] at hm' hne
      refine hi.no z' hz' fun hmem => ?_
      have e1 := h.on z hz hm
      have e2 := h.on z' hz' hm'
      have hz1 : z' ∈ (W.J a z).l.map Prod.fst := by rw [e1, ← e2]; exact h.ok.self a z' hz'
      exact h.ok.cross a z z' hz (fun e => hne e.symm) hz1 hmem
    obtain ⟨y, g1, g2, g3⟩ := cutA_eq h1 (fun z hz hm => by
      rw [n1] at hz; rw [Nat.zero_add] at hm ⊢
      have hself := h.ok.self (!a) z hz
      obtain ⟨i, hi⟩ := rix_of hT (h.ok.ok (!a) z hz) (fun e => by rw [e] at hself; cases hself)
      exact emp_false hi.i0 (hc z hz hm i hi))
    refine ⟨x, y, g1, h2.trans n0, g2.trans n1, fun z hz i hi => ?_, fun z hz i hi => ?_⟩
    · rw [h3 z, Nat.zero_add]; split
      · rename_i hm
        rw [land_bit, x0 z hz i hi, h.cur i (by rw [← h.on z hz hm.1]; exact hi)]; rfl
      · exact x0 z hz i hi
    · rw [g3 z (by rw [n1]; exact hz), Nat.zero_add]; split
      · rename_i hm; exact hc z hz hm i hi
      · exact x1 z hz i hi
  cases a with
  | false =>
    obtain ⟨x, y, g1, g2, g3, g4, g5⟩ := key XA XB k h.la h.lb h.xa h.xb hk
    exact ⟨x, y, ⟨h.ok, g2, g3, g4, g5, h.f⟩, g1⟩
  | true =>
    obtain ⟨x, y, g1, g2, g3, g4, g5⟩ := key XB XA (fun x y => k y x) h.lb h.la h.xb h.xa hk
    exact ⟨y, x, ⟨h.ok, g3, g2, g5, g4, h.f⟩, g1⟩

theorem outF_ok {t : Vw} {F c v s d k} (h : Fok t (fld F c)) (hk : outF F c v s d k = true) : k (t.out v s d true).1 (t.out v s d true).2.1 (t.out v s d true).2.2 = true := by
  unfold outF at hk; rw [frc_eq] at hk
  rcases h with h | h
  · rw [h] at hk; cases hk
  · cases t with
    | firm v' s' d' =>
      simp only at h
      have hu : v'.toNat + 2 * s'.toNat + 4 * d'.toNat < 8 := by cases v' <;> cases s' <;> cases d' <;> decide
      rw [h, beq_ne (by omega), show Nat.ble 16 (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) = false by rw [ble_dec']; exact decide_eq_false (by omega)] at hk
      have b3 : Nat.testBit (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) 0 = v' ∧ Nat.testBit (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) 1 = s' ∧ Nat.testBit (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) 2 = d' := by
        cases v' <;> cases s' <;> cases d' <;> decide
      have hk : (frc (Nat.sub (2 + (v'.toNat + 2 * s'.toNat + 4 * d'.toNat)) 2) fun u => k (Nat.testBit u 0) (Nat.testBit u 1) (Nat.testBit u 2)) = true := hk
      rw [frc_eq, b3.1, b3.2.1, b3.2.2] at hk
      simpa [Vw.out] using hk
    | slide a b =>
      simp only at h
      obtain ⟨x, w, h, hx, hw⟩ := h
      have hx2 : x < 4 := by rcases hx with e | e <;> subst e <;> cases a <;> decide
      have hw2 : w < 4 := by rcases hw with e | e <;> subst e <;> cases b <;> decide
      have g1 : Nat.mod (Nat.div (16 + (4 * x + w)) 4) 4 = x := by show (16 + (4 * x + w)) / 4 % 4 = x; omega
      have g2 : Nat.mod (16 + (4 * x + w)) 4 = w := by show (16 + (4 * x + w)) % 4 = w; omega
      rw [h, show Nat.ble 16 (16 + (4 * x + w)) = true from Nat.ble_eq_true_of_le (by omega)] at hk
      have hk : (frc (Bool.rec (motive := fun _ => Nat) (Nat.mod (Nat.div (16 + (4 * x + w)) 4) 4) (Nat.mod (16 + (4 * x + w)) 4) v) fun b => bif' (Nat.beq b 0) false (k v s (Bool.rec (!d) d (Nat.beq b 1)))) = true := hk
      rw [frc_eq, g1, g2] at hk
      cases v with
      | false =>
        rcases hx with e | e
        · subst e; cases hk
        · subst e; cases a <;> simpa [Vw.out] using hk
      | true =>
        rcases hw with e | e
        · subst e; cases hk
        · subst e; cases b <;> simpa [Vw.out] using hk

theorem ky_bits (p : Ps) : Nat.testBit (ky p) 2 = p.v ∧ Nat.testBit (ky p) 1 = p.s ∧ Nat.testBit (ky p) 0 = p.d := by
  obtain ⟨c, v, s, d⟩ := p
  have e : ky ⟨c, v, s, d⟩ = 8 * c + (4 * v.toNat + (2 * s.toNat + d.toNat)) := by cases v <;> cases s <;> cases d <;> rfl
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Nat.testBit_eq_decide_div_mod_eq] <;> cases v <;> cases s <;> cases d <;> simp <;> omega

/-- 아는 칸에서 떠나는 한 걸음 -/
theorem brn_ok (hT : TabOk T N H) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) {K XA XB F p f p'} (h : Sv T N H W XA XB F) (hp : p.c < 5) (hm : W.mv p f = some p') (hk : brn K T XA XB F (ky p) f = true) :
    ∃ (Z m F' : Nat) (a first : Bool) (o : Bool × Bool × Bool), Cs T N H W XA XB Z m F' a p'.c ∧ K XA XB Z m F' p'.c a p'.v p'.s p'.d first o.1 o.2.1 o.2.2 = true := by
  unfold brn at hk
  obtain ⟨b1, b2, b3⟩ := ky_bits p
  rw [frc_eq, ky8, b1, b2, b3] at hk
  have hk := outF_ok (h.f p.c hp) hk
  have ho2 : (W.ty p.c).out p.v p.s p.d f = (((W.ty p.c).out p.v p.s p.d true).1, ((W.ty p.c).out p.v p.s p.d true).2.1, (Bool.rec (!((W.ty p.c).out p.v p.s p.d true).2.2) ((W.ty p.c).out p.v p.s p.d true).2.2 f : Bool)) := by
    cases W.ty p.c <;> cases f <;> simp [Vw.out]
  generalize (W.ty p.c).out p.v p.s p.d true = o at hk ho2
  unfold Wd.mv at hm
  rw [ho2] at hm; simp only at hm
  generalize hd : (Bool.rec (!o.2.2) o.2.2 f : Bool) = d at hk hm
  cases hy : (W.J o.1 p.c).nxt o.2.1 d p.c with
  | none => rw [hy] at hm; cases hm
  | some y =>
    rw [hy] at hm
    have hm : W.at' y o.1 o.2.1 d = p' := Option.some.inj hm
    have hC : Cs T N H W XA XB (nth 0 (Bool.rec XA XB o.1 : List Nat) p.c) (Nat.shiftLeft 1 p.c) F o.1 p.c :=
      ⟨h.ok, hp, h.la, h.lb, h.xa, h.xb, fun j hj => by
        cases e : o.1 with
        | false => rw [e] at hj; exact h.xa _ hp j hj
        | true => rw [e] at hj; exact h.xb _ hp j hj, fun z _ hm => by rw [one_bit] at hm; rw [of_decide_eq_true hm], h.f⟩
    have er : Nat.add (Nat.add (Bool.rec (motive := fun _ => Nat) 0 10 o.2.1) (Bool.rec (motive := fun _ => Nat) 0 5 d)) p.c = 10 * o.2.1.toNat + 5 * d.toNat + p.c := by cases o.2.1 <;> cases d <;> rfl
    unfold brm at hk
    rw [er] at hk
    obtain ⟨Z', m', F', first, q1, q2⟩ := mv_ok hT hC hy hk hl
    have hc' : p'.c = y := by rw [← hm]; exact at_c ..
    unfold K2.at' at q2
    rw [hm] at q2
    exact ⟨Z', m', F', o.1, first, _, by rw [hc']; exact q1, q2⟩

/-! ### 탐색이 참이면 모순이다 -/

variable {g : List (List Char)} {F : Fz} {Ok : List Nat → List Char → List Char → Prop} {X : List (List Nat)} {tl : List Nat} {R' : List Char} {z0 : List Nat}

theorem ded_ok {S : Sem} (hS : ∃ k, ∀ Q I T, S Q I T → ∃ n, veval wrap64 g n k 21 Q I = some T) (hB : Lb F Ok z0 X tl R') {dig rs} (h : Alv F Ok X R' z0 S dig rs) (hl : ded dig rs = true) : False := by
  cases dig with
  | false => cases hl
  | true => exact lst2_ok hS hB h hl
theorem at_k (G : Tile g) (V p) : ∃ k, ∀ Q I T, At G V p Q I T → ∃ n, veval wrap64 g n k 21 Q I = some T := ⟨_, fun _ _ _ h => h⟩
theorem af_k (G : Tile g) (V p f) : ∃ k, ∀ Q I T, Af G V p f Q I T → ∃ n, veval wrap64 g n k 21 Q I = some T := ⟨_, fun _ _ _ h => h⟩

/-- 맨 앞이 괜찮은 실행이 하나라도 있으면, 떠난 곳에 ㅎ 이나 맣 이 없다 -/
theorem okhd_ok {G : Tile g} {V p f dig rs} (hB : Lb F Ok z0 X tl R') (hp : p.c < 5) (h : Alv F Ok X R' z0 (Af G V p f) dig rs) (ho : okhd rs = true) : ∃ p', G.Clr V p f p' := by
  have one : ∀ {q I T}, Bd q → okH q = true → Af G V p f (q.map val) I T → Sg T → ∃ p', G.Clr V p f p' := fun hq h ⟨n, e⟩ hs => by
    rcases G.edge V hp e with h' | h'
    · exact (no_stop (okH_hd h hq) h' e hs).elim
    · exact h'
  have any : ∀ {l : List Run1}, okhd l = true → ∃ r ∈ l, okH r.1 = true := by
    intro l; induction l with
    | nil => intro h; cases h
    | cons r l ih =>
      intro h
      have h : (bif' (okH r.1) true (okhd l)) = true := h
      cases e : okH r.1 with
      | true => exact ⟨r, List.mem_cons_self .., e⟩
      | false => rw [e] at h; obtain ⟨r', h1, h2⟩ := ih h; exact ⟨r', List.mem_cons_of_mem _ h1, h2⟩
  obtain ⟨r, hr, h1⟩ := any ho
  cases dig with
  | false =>
    obtain ⟨q, z, rfl, b1, b2, b3⟩ := h
    rw [List.mem_singleton.1 hr] at h1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hB.ne
    obtain ⟨T, t0, t2⟩ := hB.pre hx b2.2
    exact one b1 h1 (b3 _ T t0) (F.sg _ _ (hB.z x hx) t2)
  | true =>
    obtain ⟨φ, rfl, b⟩ := h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨b1, _, T, t1, t2⟩ := b x hx
    exact one b1 h1 t1 (F.sg _ _ (hB.z x hx) t2)

theorem scl_op {c f Q Q' z' m t} (h : oneN c Q [] = some (Q', z', f)) (hm : (oneN c (scl m Q) []).map (fun x => x.2.2) = some f) (ht : t ≤ m) : oneN c (scl t Q) [] = some (scl t Q', [], f) := by
  have z0 : ∀ a : Nat, a = 0 → a * 2^t % 18446744073709551616 = 0 := fun a h => by subst h; simp
  match c with
  | 0 => cases Q with
    | nil => cases h; rfl
    | cons a l =>
      have h : some (l, [], !(Nat.beq a 0)) = some (Q', z', f) := h
      have hm : some (!(Nat.beq (a * 2^m % 18446744073709551616) 0)) = some f := hm
      cases h
      have hm : (!(Nat.beq (a * 2^m % 18446744073709551616) 0)) = !(Nat.beq a 0) := Option.some.inj hm
      show some (scl t _, [], !(Nat.beq (a * 2^t % 18446744073709551616) 0)) = _
      cases e : Nat.beq a 0 with
      | true => rw [Nat.eq_of_beq_eq_true e]; simp
      | false =>
        rw [e] at hm
        cases e2 : Nat.beq (a * 2^t % 18446744073709551616) 0 with
        | false => rfl
        | true =>
          have h2 := Nat.eq_of_beq_eq_true e2
          have : a * 2^m % 18446744073709551616 = 0 := by
            obtain ⟨d, rfl⟩ : ∃ d, m = t + d := ⟨m - t, by omega⟩
            rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod, h2, Nat.zero_mul]
          rw [this] at hm; cases hm
  | 1 => cases h
  | 2 => rcases Q with _ | ⟨a, _ | ⟨b, l⟩⟩
         · cases h; rfl
         · cases h; rfl
         · cases h
           show some (scl t l ++ [(a * 2^t % 18446744073709551616 + b * 2^t % 18446744073709551616) % 18446744073709551616], [], true) = some (scl t (l ++ [(a + b) % 18446744073709551616]), [], true)
           unfold scl
           rw [List.map_append]; simp only [List.map_cons, List.map_nil]
           congr 4
           rw [← Nat.add_mod, ← Nat.add_mul, Nat.mod_mul_mod]
  | 3 => cases Q with
    | nil => cases h; rfl
    | cons a l => cases h; rfl
  | n+4 => cases h; rfl
theorem oneN_z {c Q Q' z' f} (h : oneN c Q [] = some (Q', z', f)) : z' = [] := List.suffix_nil.1 (oneN_suf h)
theorem scl_run : ∀ {L Q Q' z' m t}, runN L Q [] = some (Q', z') → (runN L (scl m Q) []).isSome = true → t ≤ m → runN L (scl t Q) [] = some (scl t Q', []) := by
  intro L; induction L with
  | nil => intro Q Q' z' m t h _ _; cases h; rfl
  | cons a L ih =>
    intro Q Q' z' m t h hm ht; obtain ⟨c, f⟩ := a
    unfold runN at h hm ⊢
    cases e : oneN c Q [] with
    | none => rw [e] at h; cases h
    | some s =>
      obtain ⟨Q1, z1, f1⟩ := s
      have := oneN_z e; subst this
      rw [e] at h; simp only at h
      split at h
      · rename_i hf; subst hf
        cases em : oneN c (scl m Q) [] with
        | none => rw [em] at hm; cases hm
        | some s2 =>
          obtain ⟨Q2, z2, f2⟩ := s2
          rw [em] at hm; simp only at hm
          split at hm
          · rename_i hf2; subst hf2
            have e1 := scl_op e (m := m) (t := t) (by rw [em]; rfl) ht
            have e2 := scl_op e (m := m) (t := m) (by rw [em]; rfl) (Nat.le_refl _)
            rw [em] at e2; cases e2
            rw [e1]; simp only [if_true]
            exact ih h hm ht
          · cases hm
      · cases h
theorem scl_scl (Q : List Nat) (t) : scl t (scl 1 Q) = scl (t+1) Q := by
  unfold scl; rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  show a * 2^1 % 18446744073709551616 * 2^t % 18446744073709551616 = _
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm 1 t]
theorem scl_bd (m Q) : Bd (scl m Q) := fun a h => by
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 h; exact Nat.mod_lt _ (by decide)

theorem runN_app {L L' : List (Nat × Bool)} : ∀ {q z q1 z1}, runN L q z = some (q1, z1) → runN (L ++ L') q z = runN L' q1 z1 := by
  induction L with
  | nil => intro q z q1 z1 h; cases h; rfl
  | cons a L ih =>
    intro q z q1 z1 h; obtain ⟨c, f⟩ := a
    have un : ∀ l, runN ((c, f) :: l) q z = match oneN c q z with | none => none | some (q', z', f') => if f' = f then runN l q' z' else none := fun _ => rfl
    rw [un] at h
    rw [List.cons_append, un]
    cases e : oneN c q z with
    | none => rw [e] at h; cases h
    | some s =>
      obtain ⟨q2, z2, f2⟩ := s
      rw [e] at h; simp only at h ⊢
      split at h
      · rename_i hf; rw [if_pos hf]; exact ih h
      · cases h
theorem runN_z : ∀ {L q q'} , runN L q [] = some (q', []) → ∀ z, runN L q z = some (q', z) := by
  intro L; induction L with
  | nil => intro q q' h z; cases h; rfl
  | cons a L ih =>
    intro q q' h z; obtain ⟨c, f⟩ := a
    unfold runN at h ⊢
    cases e : oneN c q [] with
    | none => rw [e] at h; cases h
    | some s =>
      obtain ⟨q2, z2, f2⟩ := s
      have := oneN_z e; subst this
      have e2 := oneN_app e z
      simp only [List.nil_append] at e2
      rw [e] at h; rw [e2]; simp only at h ⊢
      split at h
      · rename_i hf; rw [if_pos hf]; exact ih h z
      · cases h

/-- m 바퀴를 한꺼번에 -/
theorem jok_ok {L Q m} (h : jok L Q m = true) : runN (Rp m L) (scl 1 Q) [] = some (scl (m+1) Q, []) := by
  unfold jok at h; rw [Bool.and_eq_true] at h
  cases e : runN L Q [] with
  | none => rw [e] at h; cases h.1
  | some s =>
    obtain ⟨q, z⟩ := s
    rw [e] at h
    have hq : q = scl 1 Q := eqL_ok h.1
    subst hq
    have key : ∀ t, t ≤ m → runN (Rp t L) (scl 1 Q) [] = some (scl (t+1) Q, []) := by
      have snoc : ∀ (t : Nat) (l : List (Nat × Bool)), Rp (t+1) l = Rp t l ++ l := fun t l => by
        induction t with
        | zero => simp [Rp]
        | succ t ih => rw [Rp_succ, ih, ← List.append_assoc, ← Rp_succ, ih]
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        rw [snoc, runN_app (ih (by omega)), scl_run e h.2 ht, scl_scl]
    exact key m (Nat.le_refl _)

theorem jmp_ok {G : Tile g} {V p q n k} (hq : n = true → False) : ∀ {tr p' q' L}, Tc G V tr p' q' → G.CT V p' L p → jmp (ky p) q n k tr L = true → ∃ L' q2, G.CT V p L' p ∧ runN L' q [] = some (q2, []) ∧ Bd q2 ∧ k q2 = true := by
  intro tr p' q' L ht
  induction ht generalizing L with
  | nil => intro _ h; exact (hq h).elim
  | @cons tr p1 q1 f p' q' I0 I1 ht hp1 h1 hc0 ih =>
    intro hc h
    have hc1 : G.CT V p1 ((p1.c, f) :: L) p := .cons hc0 hc
    unfold jmp at h
    rw [show ky p1 / 8 = p1.c from ky8 p1] at h
    simp only at h
    split at h
    · rename_i h2
      simp only [Bool.and_eq_true] at h2
      obtain ⟨⟨a1, a2⟩, a3⟩ := h2
      have := ky_inj (Nat.eq_of_beq_eq_true a1); subst this
      have := eqL_ok a2; subst this
      exact ⟨_, _, hc1.rep _, jok_ok a3, scl_bd _ _, h⟩
    · exact ih hc1 h

/-- **배치를 살피는 탐색이 참이면, 그런 옳은 실행들은 없다.** -/
theorem srch_ok (hT : TabOk T N H) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) {G : Tile g} {V} (hB : Lb F Ok z0 X tl R') (hemp : ∀ k z, z <:+ z0 → (k.s = 1 ∨ k.s = 2) → (∀ Y T, Ok z Y T → ∃ n, veval wrap64 g n k 21 [] Y = some T) → False) :
    ∀ n {XA XB Fm E p dig rs}, Sv T N H (G.wd V) XA XB Fm → EOk G V E → p.c < 5 → Alv F Ok X R' z0 (At G V p) dig rs → srch T N (X.map fun x => x ++ tl) n XA XB Fm E (ky p) dig rs = true → False := by
  intro n; induction n with
  | zero => intro XA XB Fm E p dig rs _ _ _ _ h; cases h
  | succ n ih =>
    intro XA XB Fm E p dig rs hS hE hp ha h
    have h : laps (srch T N (X.map fun x => x ++ tl) n) T N (X.map fun x => x ++ tl) XA XB Fm E 12 (ky p) dig rs = true := h
    have hbr : ∀ p f dig rs, p.c < 5 → Alv F Ok X R' z0 (Af G V p f) dig rs → hdq rs ≠ [] → brk (srch T N (X.map fun x => x ++ tl) n) T N XA XB Fm E (ky p) f dig rs = true → False := fun p f dig rs hp ha _ h => by
      unfold brk at h
      cases e : ded dig rs with
      | true => exact ded_ok (af_k G V p f) hB ha e
      | false =>
        rw [e] at h
        have h := bif_and h
        obtain ⟨p', hc⟩ := okhd_ok hB hp ha h.1
        obtain ⟨Z, m, F', a, first, o, h1, h2⟩ := brn_ok hT hl hS hp hc.1 h.2
        obtain ⟨XA', XB', h3, h4⟩ := sv_ok hT hN h1 h2
        rw [frc_eq, frc_eq] at h4
        refine ih h3 (fun x hx => ?_) hc.2.1 (ha.mono fun Q I T => by rintro ⟨n, hn⟩; obtain ⟨m, _, hm⟩ := hc.2.2 _ _ _ _ hn; exact ⟨m, hm⟩) h4
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨p, f, p', hp, rfl, hc⟩
        · exact hE x hx
    have hem : ∀ p f dig rs, p.c < 5 → Alv F Ok X R' z0 (Af G V p f) dig rs → hdq rs = [] → emk dig rs = true → False := fun p f dig rs hp ha h0 h => by
      cases dig with
      | true => exact lst2_ok (af_k G V p f) hB ha h
      | false =>
        obtain ⟨q, z, rfl, b1, b2, b3⟩ := ha
        have h0 : q = [] := h0
        subst h0
        refine hemp (next g (G.k V p) f) z b2.2 ?_ (fun Y T hY => b3 Y T hY)
        have : (G.k V p).s = 1 ∨ (G.k V p).s = 2 := by unfold Tile.k; simp only; split <;> simp
        have := next_s12 (g := g) (k := G.k V p) (f := f) (by omega) (by omega); omega
    have lp : ∀ m {p dig rs}, p.c < 5 → Alv F Ok X R' z0 (At G V p) dig rs → laps (srch T N (X.map fun x => x ++ tl) n) T N (X.map fun x => x ++ tl) XA XB Fm E m (ky p) dig rs = true → False := by
      intro m; induction m with
      | zero => intro p dig rs _ _ h; cases h
      | succ m im =>
        intro p dig rs hp ha h
        refine kn_ok hB hE hbr hem (fun p dig rs tr hp ha ht h => ?_) 14 hp ha .nil h
        have h : (bif' (chk1 E (ky p) dig rs tr) true _) = true := h
        cases e : chk1 E (ky p) dig rs tr with
        | false =>
          rw [e] at h
          have step : kn (X.map fun x => x ++ tl) E (brk (srch T N (X.map fun x => x ++ tl) n) T N XA XB Fm E) emk (fun key dig rs _ => laps (srch T N (X.map fun x => x ++ tl) n) T N (X.map fun x => x ++ tl) XA XB Fm E m key dig rs) 40 (ky p) dig rs [] = true → False :=
            kn_ok hB hE hbr hem (fun p dig rs tr hp ha _ h => im hp ha h) _ hp ha .nil
          cases dig with
          | true => exact step h
          | false =>
            obtain ⟨q, z, rfl, b1, b2, b3⟩ := ha
            have h : jmp (ky p) q _ (fun q' => laps (srch T N (X.map fun x => x ++ tl) n) T N (X.map fun x => x ++ tl) XA XB Fm E m (ky p) false [(q', z)]) tr [] = true := h
            obtain ⟨L, q2, c1, c2, c3, c4⟩ := jmp_ok step ht .nil h
            refine im (dig := false) hp ⟨q2, z, rfl, c3, b2, fun Y T hY => ?_⟩ c4
            obtain ⟨n1, t1⟩ := b3 Y T hY
            obtain ⟨n2, _, t3⟩ := c1.run hp (runN_ok c2 b1 (fun _ h => nomatch h) Y).1 t1
            exact ⟨n2, t3⟩
        | true =>
          unfold chk1 at e
          cases e1 : ded dig rs with
          | true => exact ded_ok (at_k G V p) hB ha e1
          | false =>
            rw [e1] at e
            have e : (bif' (lps (ky p) (hdq rs) (hdq rs).length tr [] false false false) true (Bool.rec false (absc E (ky p) rs) dig)) = true := e
            cases e2 : lps (ky p) (hdq rs) (hdq rs).length tr [] false false false with
            | true =>
              have run : ∃ n I T, G.Run V n p ((hdq rs).map val) I T := by
                obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hB.ne
                cases dig with
                | false =>
                  obtain ⟨q, z, rfl, _, b2, b3⟩ := ha
                  obtain ⟨T, t0, _⟩ := hB.pre hx b2.2
                  obtain ⟨n, t1⟩ := b3 _ T t0
                  exact ⟨n, _, T, t1⟩
                | true =>
                  obtain ⟨φ, rfl, b⟩ := ha
                  cases X with
                  | nil => cases hx
                  | cons x0 X =>
                    obtain ⟨_, _, T, ⟨n, t1⟩, _⟩ := b x0 (List.mem_cons_self ..)
                    exact ⟨n, _, T, t1⟩
              obtain ⟨n, I, T, hr⟩ := run
              exact lps_ok hp hr ht .nil .nil (fun _ _ h => nomatch h) (fun _ => ⟨rfl, rfl, fun _ h => nomatch h⟩) (fun _ _ h => nomatch h) e2
            | false =>
              rw [e2] at e
              cases dig with
              | false => cases e
              | true => exact absc_ok hE hp hB ha e
    exact lp 12 hp ha h

end
end Aheui
#print axioms Aheui.srch_ok
