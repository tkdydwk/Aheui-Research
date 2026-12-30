import Round
/-! # 명령 순서마다의 증명서
  되풀이하는 명령 순서(앞부분 u, 순환 v)마다 모순이 되는 까닭을 증명서 하나로 적고, 그것을 자연수 계산으로 확인한다(`Crt.chk`). 배치는 보지 않는다.
  - `lose a b k`: 두 입력 a, b 를 넣고 k 걸음 가면 같은 상태가 된다.
  - `dbl a b j h o M r`: 순환이 맨 앞 값의 두 배만 뒤로 보낸다. j 바퀴 뒤부터 두 입력이 나란하다.
  - `odd a j`: j 바퀴마다 큐의 나머지(32로 나눈)가 되풀이되고 그동안 `ㅊ` 이 0 을 보지 않는다. -/
namespace Aheui
variable {g : List (List Char)}

/-! ### 방향을 스스로 정하며 돌리기 -/

/-- 명령 하나. `ㅊ` 이 0 을 보거나 읽을 글자가 없으면 `none`. -/
def stp (c : Nat) (q z : List Nat) : Option (List Nat × List Nat) :=
  match c with
  | 0 => (match q with | [] => some ([], z) | a :: t => bif Nat.beq a 0 then none else some (t, z))
  | 1 => (match z with | [] => none | c :: z => some (q ++ [c], z))
  | 2 => (match q with | a :: b :: t => some (t ++ [(a + b) % 18446744073709551616], z) | _ => some (q, z))
  | 3 => (match q with | [] => some ([], z) | a :: t => some (a :: a :: t, z))
  | _ => some (q, z)
def rn : List Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | [], q, z => some (q, z)
  | c :: l, q, z => match stp c q z with | none => none | some (q', z') => rn l q' z'
/-- 맨 앞이 `-` 나 `1` 이 아니다 -/
def okH : List Nat → Bool | [] => false | a :: _ => !(Nat.beq a 45) && !(Nat.beq a 49)
def rnH : List Nat → List Nat → List Nat → Bool
  | [], _, _ => true
  | c :: l, q, z => match stp c q z with | none => false | some (q', z') => okH q' && rnH l q' z'

theorem stp_one {c q z q' z'} (h : stp c q z = some (q', z')) : oneN c q z = some (q', z', decide (nC c ≤ q.length)) ∧ q'.length = lnC c q.length := by
  match c with
  | 0 =>
    cases q with
    | nil => cases h; exact ⟨rfl, rfl⟩
    | cons a t =>
      have h : (bif Nat.beq a 0 then none else some (t, z)) = some (q', z') := h
      cases e : Nat.beq a 0 with
      | true => rw [e] at h; cases h
      | false => rw [e] at h; cases h; simp [oneN, nC, lnC, e]
  | 1 => cases z with
    | nil => cases h
    | cons a z => cases h; simp [oneN, nC, lnC]
  | 2 => rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases h <;> simp [oneN, nC, lnC]
  | 3 => cases q <;> cases h <;> simp [oneN, nC, lnC]
  | n+4 => cases h; simp [oneN, nC, lnC]

/-- `상` 을 뺀 명령열 -/
def str (l : List Nat) : List Nat := l.filter fun c => !(Nat.ble 4 c)
theorem str_app (a b) : str (a ++ b) = str a ++ str b := List.filter_append ..
theorem str_cons (c l) : str (c :: l) = if 4 ≤ c then str l else c :: str l := by
  unfold str; rw [List.filter_cons, ble_dec']
  by_cases h : 4 ≤ c <;> simp [h]
theorem stp4 {c q z} (h : 4 ≤ c) : stp c q z = some (q, z) := by
  match c, h with | n+4, _ => rfl

theorem rn_str : ∀ {l q z}, rn (str l) q z = rn l q z := by
  intro l; induction l with
  | nil => intros; rfl
  | cons c l ih =>
    intro q z; rw [str_cons]; split
    · rename_i h; rw [ih]; simp only [rn, stp4 h]
    · simp only [rn, ih]

theorem rn_app : ∀ {l l' q z}, rn (l ++ l') q z = (rn l q z).bind fun s => rn l' s.1 s.2 := by
  intro l; induction l with
  | nil => intros; rfl
  | cons c l ih => intro l' q z; simp only [List.cons_append, rn]; cases stp c q z with | none => rfl | some s => exact ih

theorem rn_run : ∀ {l q z q' z'}, rn l q z = some (q', z') → runN (fl l q.length) q z = some (q', z') ∧ q'.length = lnL l q.length := by
  intro l; induction l with
  | nil => intro q z q' z' h; cases h; exact ⟨rfl, rfl⟩
  | cons c l ih =>
    intro q z q' z' h
    unfold rn at h
    cases e : stp c q z with
    | none => rw [e] at h; cases h
    | some s =>
      obtain ⟨q1, z1⟩ := s
      rw [e] at h
      obtain ⟨e1, e2⟩ := stp_one e
      obtain ⟨h1, h2⟩ := ih h
      simp only [fl, runN, lnL, e1, if_true]
      rw [e2] at h1 h2; exact ⟨h1, h2⟩

theorem okH_hd {q : List Nat} (h : okH q = true) (hq : Bd q) : Hd (q.map val) := by
  cases q with
  | nil => cases h
  | cons a t =>
    simp only [okH, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ha := hq a (List.mem_cons_self ..)
    refine ⟨val a, _, rfl, fun e => ?_, fun e => ?_⟩
    · have : a = 45 := by unfold val wrap64 at e; omega
      subst this; exact absurd h.1 (by decide)
    · have : a = 49 := by unfold val wrap64 at e; omega
      subst this; exact absurd h.2 (by decide)

theorem rnH_fine (R : List Char) : ∀ {l q z}, rnH (str l) q z = true → Bd q → Ch z → (Hd (q.map val) ∨ ∀ c t, l = c :: t → c < 4) → Fine2 (fl l q.length) (q.map val) (txt z ++ R) := by
  intro l; induction l with
  | nil => intros; trivial
  | cons c l ih =>
    intro q z h hq hz h0
    rw [str_cons] at h
    split at h
    · rename_i hc
      have hd : Hd (q.map val) := by rcases h0 with h0 | h0; exact h0; have := h0 c l rfl; omega
      have e : one c (q.map val) (txt z ++ R) = (q.map val, txt z ++ R, true) := by match c, hc with | n+4, _ => rfl
      have e2 : lnC c q.length = q.length ∧ nC c ≤ q.length := by match c, hc with | n+4, _ => exact ⟨by unfold lnC; split <;> rfl, Nat.zero_le _⟩
      simp only [fl, Fine2, e, e2.1, e2.2, decide_true]
      exact ⟨trivial, hd, ih h hq hz (.inl hd)⟩
    · unfold rnH at h
      cases e : stp c q z with
      | none => rw [e] at h; cases h
      | some s =>
        obtain ⟨q1, z1⟩ := s
        rw [e] at h; simp only [Bool.and_eq_true] at h
        obtain ⟨e1, e2⟩ := stp_one e
        obtain ⟨e3, e4, e5⟩ := oneN_ok e1 hq hz R
        simp only [fl, Fine2, e3]
        have hd := okH_hd h.1 e4
        refine ⟨trivial, hd, ?_⟩
        rw [← e2]; exact ih h.2 e4 e5 (.inl hd)

/-! ### 증명서 -/

inductive Crt where
  | lose (a b : Nat) (m k : Nat)
  | dbl (a b : Nat) (j h : Nat) (o : Bool) (M r : Nat)
  | odd (a : Nat) (j : Nat)

/-- 2^M 배가 같고 2^(M-1) 배가 0 이 아니다 -/
def mtN (M x y : Nat) : Bool := Nat.beq (2^M * x % 18446744073709551616) (2^M * y % 18446744073709551616) &&
  (Nat.beq M 0 || (!(Nat.beq (2^(M-1) * x % 18446744073709551616) 0) && !(Nat.beq (2^(M-1) * y % 18446744073709551616) 0)))
/-- 앞의 것은 M+1, 끝의 r 개는 M -/
def mtL (M : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | n, x :: l, y :: l' => mtN (bif Nat.ble 1 n then M+1 else M) x y && mtL M (n-1) l l'
  | _, _, _ => false

/-- 32로 나눈 나머지로 돌린다. `ㅊ` 이 0 을 보면 `none`. -/
def st32 (c : Nat) (q : List Nat) : Option (List Nat) :=
  match c with
  | 0 => (match q with | [] => some [] | a :: t => bif Nat.beq a 0 then none else some t)
  | 1 => none
  | 2 => (match q with | a :: b :: t => some (t ++ [(a + b) % 32]) | _ => some q)
  | 3 => (match q with | [] => some [] | a :: t => some (a :: a :: t))
  | _ => some q
def rn32 : List Nat → List Nat → Option (List Nat)
  | [], q => some q
  | c :: l, q => match st32 c q with | none => none | some q' => rn32 l q'

/-- 증명서 확인. L 은 입력들의 목록, c 는 앞에 정해진 글자. -/
def Crt.chk (L : List (List Nat)) (c u v : List Nat) : Crt → Bool
  | .lose a b m k =>
    let x := L.getD a []; let y := L.getD b []; let w := (u ++ Rp m v).take k
    Nat.blt a L.length && Nat.blt b L.length && rnH (u ++ v) [] (c ++ x) && (match rn w [] (c ++ x), rn w [] (c ++ y) with | some s, some t => !(x == y) && s == t | _, _ => false)
  | .dbl a b j h o M r =>
    let x := L.getD a []; let y := L.getD b []; let w := u ++ Rp j v
    Nat.blt a L.length && Nat.blt b L.length && rnH (u ++ v) [] (c ++ x) && Nat.ble M 60 && Nat.ble 1 h && (hsL v h o == some (h, o)) && !(x == y) &&
    (match rn w [] (c ++ x), rn w [] (c ++ y) with
      | some (q, z), some (q', z') => (!o || Nat.ble 1 r) && z == z' && (z.all fun a => !(Nat.beq (a % 32) 0)) && Nat.ble (h + r) q.length && q.take h == List.replicate h (q.getD 0 0) && q'.take h == List.replicate h (q'.getD 0 0) && mtL M (q.length - r) q q' &&
          (fl v q.length).all fun x => x.2
      | _, _ => false)
  | .odd a j =>
    let x := L.getD a []
    Nat.blt a L.length && rnH (u ++ v) [] (c ++ x) && Nat.ble 1 j && (match rn u [] (c ++ x) with
      | some (q, _) => Nat.beq (lnL v q.length) q.length && (rn32 (Rp j v) (q.map (· % 32)) == some (q.map (· % 32)))
      | none => false)

/-- 목록 L 의 입력은 모두 F 에 있다 -/
structure Lib (F : Fz) (L : List (List Nat)) : Prop where
  z : ∀ x ∈ L, F.Z x
  okc : Okc F.R

theorem take_str : ∀ (l : List Nat) k, ∃ x y, l = x ++ y ∧ str x = (str l).take k := by
  intro l; induction l with
  | nil => intro k; exact ⟨[], [], rfl, by simp [str]⟩
  | cons c l ih =>
    intro k
    by_cases hc : 4 ≤ c
    · obtain ⟨x, y, e, h⟩ := ih k
      exact ⟨c :: x, y, by rw [e]; rfl, by rw [str_cons, str_cons, if_pos hc, if_pos hc]; exact h⟩
    · cases k with
      | zero => exact ⟨[], c :: l, rfl, by simp [str]⟩
      | succ k =>
        obtain ⟨x, y, e, h⟩ := ih k
        exact ⟨c :: x, y, by rw [e]; rfl, by rw [str_cons, str_cons, if_neg hc, if_neg hc, List.take_succ_cons, h]⟩

theorem str_Rp (m v) : str (Rp m v) = Rp m (str v) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Rp_succ, Rp_succ, str_app, ih]

theorem getD_mem {L : List (List Nat)} {a} (h : Nat.blt a L.length = true) : L.getD a [] ∈ L := by
  have h : a < L.length := Nat.le_of_ble_eq_true h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- 배치 위의 되풀이하는 길. 실제 명령열에는 `상` 이 끼어 있을 수 있다. -/
structure Lp (G : Tile g) (V : View2) (p0 p : Ps) (u' v' : List Nat) : Prop where
  h0 : p0.c < 5
  hd : ∀ c t, u' ++ v' = c :: t → c < 4
  p1 : (G.wd V).Path p0 (fl u' 0) p
  p2 : (G.wd V).Path p (fl v' (lnL u' 0)) p
  ne : v' ≠ []
  st : Steady v' (lnL u' 0)

/-- 옳은 실행 하나가 한 바퀴 돌고 나면 그 길에는 ㅎ 도 맣 도 없다 -/
theorem Lp.ct {G : Tile g} {V p0 p u' v'} (h : Lp G V p0 p u' v') {F : Fz} {c x : List Nat} (hc : Ch c) (hL : G.Live V F p0 c) (hx : F.Z x) (hr : rnH (str (u' ++ v')) [] (c ++ x) = true) :
    G.CT V p0 (fl u' 0) p ∧ G.CT V p (fl v' (lnL u' 0)) p := by
  obtain ⟨n, T, h1, h2⟩ := hL x hx
  have hf := rnH_fine F.R hr nil_sm (hc.app (F.ch x hx)) (.inr h.hd)
  have := G.ct_of V (h.p1.app h.p2) h.h0 (by rw [← fl_app]; exact hf) h1 (F.sg x T hx h2)
  obtain ⟨r, a, b⟩ := this.split
  -- 두 길의 끝이 같다
  have ue : ∀ {l p q q'}, (G.wd V).Path p l q → G.CT V p l q' → q = q' := by
    intro l p q q' a; induction a with
    | nil => intro b; cases b; rfl
    | cons hm _ ih => intro b; cases b with | cons c d => have := c.1; rw [hm] at this; cases this; exact ih d
  have := ue h.p1 a; subst this
  exact ⟨a, b⟩

/-- m 바퀴까지의 길 -/
theorem Lp.many {G : Tile g} {V p0 p u' v'} (h : Lp G V p0 p u' v') (h1 : G.CT V p0 (fl u' 0) p) (h2 : G.CT V p (fl v' (lnL u' 0)) p) (m) : G.CT V p0 (fl (u' ++ Rp m v') 0) p := by
  rw [fl_app, (h.st.rep m).1]; exact h1.app (h2.rep m)

theorem mtN_ok {M x y} (h : mtN M x y = true) : Mt M (val x) (val y) := by
  unfold mtN at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have cv : ∀ (k z : Nat), ((2:Int)^k * val z) % 2^64 = ((2^k * z % 18446744073709551616 : Nat) : Int) := fun k z => by
    unfold val; rw [mul_wrap]; norm_cast
  refine ⟨⟨wrap_wrap _, wrap_wrap _⟩, ?_, fun hM => ?_⟩
  · rw [Int.mul_sub, Int.sub_emod, cv, cv, Nat.eq_of_beq_eq_true h1]; simp
  · rcases h2 with h2 | h2
    · have := Nat.eq_of_beq_eq_true h2; omega
    · refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [cv] at e
        have e : 2^(M-1) * x % 18446744073709551616 = 0 := by exact_mod_cast e
        rw [e] at h2; exact absurd h2.1 (by decide)
      · rw [cv] at e
        have e : 2^(M-1) * y % 18446744073709551616 = 0 := by exact_mod_cast e
        rw [e] at h2; exact absurd h2.2 (by decide)

theorem lnL_str : ∀ {l n}, lnL (str l) n = lnL l n := by
  intro l; induction l with
  | nil => intros; rfl
  | cons c l ih =>
    intro n; rw [str_cons]; split
    · rename_i h
      have : lnC c n = n := by match c, h with | k+4, _ => unfold lnC; split <;> rfl
      rw [ih]; simp only [lnL, this]
    · simp only [lnL, ih]
theorem fl_str : ∀ {l n}, (∀ x ∈ fl (str l) n, x.2 = true) → ∀ x ∈ fl l n, x.2 = true := by
  intro l; induction l with
  | nil => intro n _ x hx; cases hx
  | cons c l ih =>
    intro n h x hx
    rw [str_cons] at h
    split at h
    · rename_i hc
      have : lnC c n = n ∧ nC c ≤ n := by match c, hc with | k+4, _ => exact ⟨by unfold lnC; split <;> rfl, Nat.zero_le _⟩
      simp only [fl, this.1] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact decide_eq_true this.2
      · exact ih h x hx
    · simp only [fl] at h hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h _ (List.mem_cons_self ..)
      · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx
theorem fl_true : ∀ {l n}, (∀ x ∈ fl l n, x.2 = true) → fl l n = l.map fun c => (c, true) := by
  intro l; induction l with
  | nil => intros; rfl
  | cons c l ih =>
    intro n h
    have h1 := h _ (List.mem_cons_self ..)
    simp only [fl, List.map_cons]
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp only at h1; rw [h1]
theorem hsL_str : ∀ {l h o}, hsL (str l) h o = hsL l h o := by
  intro l; induction l with
  | nil => intros; rfl
  | cons c l ih =>
    intro h o; rw [str_cons]; split
    · rename_i hc
      have : hs c h o = some (h, o) := by match c, hc with | k+4, _ => rfl
      rw [ih]; simp only [hsL, this]
    · simp only [hsL, ih]

/-- j 바퀴 뒤에도 순환의 길은 그대로다 -/
theorem Lp.fl_at {G : Tile g} {V p0 p u' v'} (h : Lp G V p0 p u' v') (j) : fl v' (lnL (u' ++ Rp j v') 0) = fl v' (lnL u' 0) := by
  rw [lnL_app]
  have key : ∀ j, lnL v' (lnL u' 0) = lnL u' 0 → lnL (Rp j v') (lnL u' 0) = lnL u' 0 := by
    intro j e; induction j with
    | zero => rfl
    | succ j ih => rw [Rp_succ, lnL_app, e]; exact ih
  rcases h.st with e | ⟨_, h2⟩
  · rw [key j e]
  · exact (fl_shift h2 (h.st.rep j).2).1

theorem mtL_spec : ∀ {M n q q'}, mtL M n q q' = true → ∃ P : List (Nat × Nat), P.map Prod.fst = q ∧ P.map Prod.snd = q' ∧ (∀ p ∈ P.take n, mtN (M+1) p.1 p.2 = true) ∧ ∀ p ∈ P.drop n, mtN M p.1 p.2 = true := by
  intro M n q; induction q generalizing n with
  | nil => intro q' h; cases q' with
    | nil => exact ⟨[], rfl, rfl, by simp, by simp⟩
    | cons => simp [mtL] at h
  | cons x q ih =>
    intro q' h
    cases q' with
    | nil => simp [mtL] at h
    | cons y q' =>
      unfold mtL at h; rw [Bool.and_eq_true] at h
      obtain ⟨P, h1, h2, h3, h4⟩ := ih h.2
      refine ⟨(x, y) :: P, by simp [h1], by simp [h2], ?_⟩
      cases n with
      | zero =>
        refine ⟨by simp, fun p hp => ?_⟩
        rcases List.mem_cons.1 (by simpa using hp) with e | e
        · subst e; exact h.1
        · exact h4 p (by simpa using e)
      | succ n =>
        refine ⟨fun p hp => ?_, fun p hp => h4 p (by simpa using hp)⟩
        rw [List.take_succ_cons] at hp
        rcases List.mem_cons.1 hp with e | e
        · subst e; exact h.1
        · exact h3 p (by simpa using e)

/-! 32로 나눈 나머지 -/
def r32 (Q : List Int) : List Nat := Q.map fun v => (v % 32).toNat
theorem st32_ok {c : Nat} {Q : List Int} {r : List Nat} (I : List Char) (h : st32 c (r32 Q) = some r) :
    (one c Q I).2.2 = decide (nC c ≤ Q.length) ∧ r32 (one c Q I).1 = r ∧ (one c Q I).2.1 = I ∧ (one c Q I).1.length = lnC c Q.length := by
  match c with
  | 0 =>
    cases Q with
    | nil => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons a t =>
      have h : (bif Nat.beq (a % 32).toNat 0 then none else some (r32 t)) = some r := h
      cases e : Nat.beq (a % 32).toNat 0 with
      | true => rw [e] at h; cases h
      | false =>
        rw [e] at h; cases h
        have : a ≠ 0 := by intro h; subst h; exact absurd e (by decide)
        exact ⟨by simp [one, nC, this], rfl, rfl, by simp [one, lnC, nC]⟩
  | 1 => cases h
  | 2 =>
    rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    · have h : some (r32 t ++ [((a % 32).toNat + (b % 32).toNat) % 32]) = some r := h
      cases h
      refine ⟨by simp [one, nC], ?_, rfl, by simp [one, lnC, nC]⟩
      show r32 (t ++ [wrap64 (b + a)]) = _
      unfold r32; rw [List.map_append]; congr 1
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      unfold wrap64; omega
  | 3 => cases Q with
    | nil => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons a t => cases h; exact ⟨by simp [one, nC], rfl, rfl, by simp [one, lnC, nC]⟩
  | n+4 => cases h; exact ⟨by simp [one, nC], rfl, rfl, by unfold lnC; split <;> rfl⟩

theorem rn32_ok : ∀ {l Q r} (I : List Char), rn32 (str l) (r32 Q) = some r → ∃ Q', runL (fl l Q.length) Q I = some (Q', I) ∧ r32 Q' = r ∧ Q'.length = lnL l Q.length := by
  intro l; induction l with
  | nil => intro Q r I h; cases h; exact ⟨Q, rfl, rfl, rfl⟩
  | cons c l ih =>
    intro Q r I h
    have step : ∀ r', st32 c (r32 Q) = some r' → rn32 (str l) r' = some r → ∃ Q', runL (fl (c :: l) Q.length) Q I = some (Q', I) ∧ r32 Q' = r ∧ Q'.length = lnL (c :: l) Q.length := by
      intro r' h1 h2
      obtain ⟨a1, a2, a3, a4⟩ := st32_ok I h1
      rw [← a2] at h2
      obtain ⟨Q', b1, b2, b3⟩ := ih I h2
      refine ⟨Q', ?_, b2, by simp only [lnL]; rw [← a4]; exact b3⟩
      simp only [fl, runL]; rw [if_pos a1, a3, ← a4]; exact b1
    rw [str_cons] at h
    split at h
    · rename_i hc; exact step (r32 Q) (by match c, hc with | n+4, _ => rfl) h
    · unfold rn32 at h
      cases e : st32 c (r32 Q) with
      | none => rw [e] at h; cases h
      | some r' => rw [e] at h; exact step r' e h

theorem r32_val (q : List Nat) : r32 (q.map val) = q.map (· % 32) := by
  have key : ∀ a : Nat, (val a % 32).toNat = a % 32 := fun a => by
    have h : ∀ x : Int, wrap64 x % 32 = x % 32 := fun x => by unfold wrap64; omega
    unfold val; rw [h]; omega
  unfold r32; rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  rw [Function.comp_apply, key]
theorem lnL_Rp {v n} (h : lnL v n = n) : ∀ j, lnL (Rp j v) n = n := by
  intro j; induction j with | zero => rfl | succ j ih => rw [Rp_succ, lnL_app, h]; exact ih
theorem beq_list {a b : List Nat} (h : (a == b) = true) : a = b := by simpa using h

theorem okc_txt {z : List Nat} {R : List Char} (hz : Ch z) (h : (z.all fun a => !(Nat.beq (a % 32) 0)) = true) (hR : Okc R) : Okc (txt z ++ R) := by
  intro ch hch
  rcases List.mem_append.1 hch with h' | h'
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h'
    have h1 := hz a ha
    have h2 := List.all_eq_true.1 h a ha
    have h3 : a % 32 ≠ 0 := fun e => by rw [e] at h2; cases h2
    have h4 := ofNat_toNat h1
    exact ⟨h4.symm ▸ h3, h4.symm ▸ h1⟩
  · exact hR ch h'

/-- 확인한 두 큐는 나란하다 -/
theorem twin_of' (f : Nat → Int) (hf : ∀ {M x y}, mtN M x y = true → Mt M (f x) (f y)) {M h' r : Nat} {o : Bool} {q q' : List Nat} (h5 : 1 ≤ h') (g3 : h' + r ≤ q.length) (g4 : q.take h' = List.replicate h' (q.getD 0 0)) (g5 : q'.take h' = List.replicate h' (q'.getD 0 0))
    (g6 : mtL M (q.length - r) q q' = true) (h7' : o = true → 1 ≤ r) : ∃ v L R, Twin M h' o v L R ∧ q.map f = (twq h' v L R).map Prod.fst ∧ q'.map f = (twq h' v L R).map Prod.snd := by
  obtain ⟨P, e1, e2, e3, e4⟩ := mtL_spec g6
  have hPl : P.length = q.length := by rw [← e1]; simp
  -- 나란한 두 큐를 세 토막으로 나눈다
  have f2 : ∀ (l : List (Nat × Nat)), (l.map fun x => (f x.1, f x.2)).map Prod.fst = (l.map Prod.fst).map f := by intro l; simp
  have f3 : ∀ (l : List (Nat × Nat)), (l.map fun x => (f x.1, f x.2)).map Prod.snd = (l.map Prod.snd).map f := by intro l; simp
  let v0 : Int × Int := (f (q.getD 0 0), f (q'.getD 0 0))
  let L0 : List (Int × Int) := ((P.take (q.length - r)).drop h').map fun x => (f x.1, f x.2)
  let R0 : List (Int × Int) := (P.drop (q.length - r)).map fun x => (f x.1, f x.2)
  have spl : P = P.take h' ++ ((P.take (q.length - r)).drop h' ++ P.drop (q.length - r)) := by
    rw [← List.append_assoc]
    have : P.take h' = (P.take (q.length - r)).take h' := by rw [List.take_take]; congr 1; omega
    rw [this, List.take_append_drop, List.take_append_drop]
  have k1 : q = (P.take h').map Prod.fst ++ (((P.take (q.length - r)).drop h').map Prod.fst ++ (P.drop (q.length - r)).map Prod.fst) := by
    have := congrArg (List.map Prod.fst) spl; rw [e1, List.map_append, List.map_append] at this; exact this
  have k2 : q' = (P.take h').map Prod.snd ++ (((P.take (q.length - r)).drop h').map Prod.snd ++ (P.drop (q.length - r)).map Prod.snd) := by
    have := congrArg (List.map Prod.snd) spl; rw [e2, List.map_append, List.map_append] at this; exact this
  have k3 : (P.take h').map Prod.fst = q.take h' := by rw [List.map_take, e1]
  have k4 : (P.take h').map Prod.snd = q'.take h' := by rw [List.map_take, e2]
  have q1 : q.map f = (twq h' v0 L0 R0).map Prod.fst := by
    refine (congrArg (List.map f) k1).trans ?_
    unfold twq
    rw [k3, g4, List.map_append, List.map_append, List.map_append, List.map_append, f2, f2, List.map_replicate, List.map_replicate]
  have q2 : q'.map f = (twq h' v0 L0 R0).map Prod.snd := by
    refine (congrArg (List.map f) k2).trans ?_
    unfold twq
    rw [k4, g5, List.map_append, List.map_append, List.map_append, List.map_append, f3, f3, List.map_replicate, List.map_replicate]
  have hTw : Twin M h' o v0 L0 R0 := by
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun ho => ?_⟩
    · obtain ⟨y, hy1, hy2⟩ : ∃ y ∈ P.take (q.length - r), y = (q.getD 0 0, q'.getD 0 0) := by
        cases P with
        | nil => simp at hPl; omega
        | cons y P =>
          refine ⟨y, ?_, ?_⟩
          · obtain ⟨k, hk⟩ : ∃ k, q.length - r = k + 1 := ⟨q.length - r - 1, by omega⟩
            rw [hk, List.take_succ_cons]; exact List.mem_cons_self ..
          · rw [← e1, ← e2]; rfl
      rw [hy2] at hy1; exact hf (e3 _ hy1)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hf (e3 y (List.mem_of_mem_drop hy))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hf (e4 y hy)
    · rw [ho] at h7'
      have h7' : 1 ≤ r := by simpa using Nat.le_of_ble_eq_true (by simpa using h7')
      intro e
      have := congrArg List.length e
      simp [R0] at this; omega
  exact ⟨v0, L0, R0, hTw, q1, q2⟩

theorem twin_of {M h' r : Nat} {o : Bool} {q q' : List Nat} (h5 : 1 ≤ h') (g3 : h' + r ≤ q.length) (g4 : q.take h' = List.replicate h' (q.getD 0 0)) (g5 : q'.take h' = List.replicate h' (q'.getD 0 0))
    (g6 : mtL M (q.length - r) q q' = true) (h7' : o = true → 1 ≤ r) : ∃ v L R, Twin M h' o v L R ∧ q.map val = (twq h' v L R).map Prod.fst ∧ q'.map val = (twq h' v L R).map Prod.snd :=
  twin_of' val mtN_ok h5 g3 g4 g5 g6 h7'

theorem lose_false {G : Tile g} {V p0 p u' v'} (hp : Lp G V p0 p u' v') {F : Fz} {L c} (hL : Lib F L) (hc : Ch c) (hlive : G.Live V F p0 c) {a b m k} (h : (Crt.lose a b m k).chk L c (str u') (str v') = true) : False := by
  simp only [Crt.chk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have za := hL.z _ (getD_mem h1); have zb := hL.z _ (getD_mem h2)
  rw [← str_app] at h3
  obtain ⟨c1, c2⟩ := hp.ct hc hlive za h3
  obtain ⟨x, y, e1, e2⟩ := take_str (u' ++ Rp m v') k
  rw [str_app, str_Rp] at e2
  rw [← e2, rn_str, rn_str] at h4
  have hct := hp.many c1 c2 m
  rw [e1, fl_app] at hct
  obtain ⟨r, d1, _⟩ := hct.split
  cases s1 : rn x [] (c ++ L.getD a []) with
  | none => rw [s1] at h4; cases h4
  | some s =>
    cases s2 : rn x [] (c ++ L.getD b []) with
    | none => rw [s1, s2] at h4; cases h4
    | some t =>
      rw [s1, s2] at h4; simp only [Bool.and_eq_true] at h4
      have he : s = t := by simpa using h4.2
      subst he
      obtain ⟨q, z⟩ := s
      refine G.merge V hp.h0 hc hlive d1 za zb (fun e => ?_) (rn_run s1).1 (rn_run s2).1
      have := h4.1
      rw [e] at this; simp at this

theorem dbl_false {G : Tile g} {V p0 p u' v'} (hp : Lp G V p0 p u' v') {F : Fz} {L c} (hL : Lib F L) (hc : Ch c) (hlive : G.Live V F p0 c) {a b j h' o M r} (h : (Crt.dbl a b j h' o M r).chk L c (str u') (str v') = true) : False := by
  simp only [Crt.chk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have za := hL.z _ (getD_mem h1); have zb := hL.z _ (getD_mem h2)
  rw [← str_app] at h3
  obtain ⟨c1, c2⟩ := hp.ct hc hlive za h3
  have hct := hp.many c1 c2 j
  rw [← str_Rp, ← str_app, rn_str, rn_str] at h8
  cases s1 : rn (u' ++ Rp j v') [] (c ++ L.getD a []) with
  | none => rw [s1] at h8; cases h8
  | some s =>
    cases s2 : rn (u' ++ Rp j v') [] (c ++ L.getD b []) with
    | none => rw [s1, s2] at h8; cases h8
    | some t =>
      obtain ⟨q, z⟩ := s; obtain ⟨q', z'⟩ := t
      rw [s1, s2] at h8; simp only [Bool.and_eq_true] at h8
      obtain ⟨⟨⟨⟨⟨⟨⟨h7', g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := h8
      have g1 := beq_list g1; subst g1
      have g3 := Nat.le_of_ble_eq_true g3
      have g4 := beq_list g4; have g5 := beq_list g5
      obtain ⟨n, T, r1, r2⟩ := hlive _ za
      obtain ⟨n', T', r1', r2'⟩ := hlive _ zb
      have w1 := runN_ok (rn_run s1).1 nil_sm (hc.app (F.ch _ za)) F.R
      have w2 := runN_ok (rn_run s2).1 nil_sm (hc.app (F.ch _ zb)) F.R
      obtain ⟨m1, _, t1⟩ := hct.run hp.h0 w1.1 r1
      obtain ⟨m2, _, t2⟩ := hct.run hp.h0 w2.1 r1'
      have h5 := Nat.le_of_ble_eq_true h5
      obtain ⟨v0, L0, R0, hTw, q1, q2⟩ := twin_of (o := o) h5 g3 g4 g5 g6 (fun ho => by rw [ho] at h7'; exact Nat.le_of_ble_eq_true (by simpa using h7'))
      have hok : Okc (txt z ++ F.R) := okc_txt w1.2.2 g2 hL.okc
      have hv : ∀ x ∈ fl v' q.length, x.2 = true := fl_str (fun x hx => List.all_eq_true.1 g7 x hx)
      have hq : q.length = lnL (u' ++ Rp j v') 0 := (rn_run s1).2
      have hcl : G.CT V p (v'.map fun c => (c, true)) p := by
        rw [← fl_true hv, hq, hp.fl_at]; exact c2
      rw [q1] at t1; rw [q2] at t2
      have hh : hsL v' h' o = some (h', o) := by rw [hsL_str] at h6; simpa using h6
      have := G.twice V hp.ne hcl (c1.lt hp.h0) hh _ (Nat.le_of_ble_eq_true h4) hok h5 hTw t1 t2
      subst this
      have hne : L.getD a [] ≠ L.getD b [] := fun e => by rw [e] at h7; simp at h7
      exact F.dif _ _ T za zb hne r2 r2'

theorem odd_false {G : Tile g} {V p0 p u' v'} (hp : Lp G V p0 p u' v') {F : Fz} {L c} (hL : Lib F L) (hc : Ch c) (hlive : G.Live V F p0 c) {a j} (h : (Crt.odd a j).chk L c (str u') (str v') = true) : False := by
  simp only [Crt.chk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have za := hL.z _ (getD_mem h1)
  rw [← str_app] at h2
  obtain ⟨c1, c2⟩ := hp.ct hc hlive za h2
  rw [rn_str] at h4
  cases s1 : rn u' [] (c ++ L.getD a []) with
  | none => rw [s1] at h4; cases h4
  | some s =>
    obtain ⟨q, z⟩ := s
    rw [s1] at h4; simp only [Bool.and_eq_true] at h4
    obtain ⟨g1, g2⟩ := h4
    have g1 := Nat.eq_of_beq_eq_true g1
    rw [lnL_str] at g1
    have g2 : rn32 (Rp j (str v')) (q.map (· % 32)) = some (q.map (· % 32)) := by simpa using g2
    obtain ⟨n, T, r1, _⟩ := hlive _ za
    have w1 := runN_ok (rn_run s1).1 nil_sm (hc.app (F.ch _ za)) F.R
    obtain ⟨m1, _, t1⟩ := c1.run hp.h0 w1.1 r1
    have hq : q.length = lnL u' 0 := (rn_run s1).2
    have hr : r32 (q.map val) = q.map (· % 32) := r32_val q
    rw [← str_Rp, ← hr] at g2
    refine G.loop V (c1.lt hp.h0) (fun m => ?_) t1
    -- j 바퀴를 m 번
    have key : ∀ m, ∃ Q', runL (Rp m (fl (Rp j v') q.length)) (q.map val) (txt z ++ F.R) = some (Q', txt z ++ F.R) ∧ r32 Q' = r32 (q.map val) ∧ Q'.length = q.length := by
      have ln : lnL (Rp j v') q.length = q.length := lnL_Rp g1 j
      intro m; induction m with
      | zero => exact ⟨_, rfl, rfl, by simp⟩
      | succ m ih =>
        obtain ⟨Q1, b1, b2, b3⟩ := rn32_ok (l := Rp j v') (Q := q.map val) (txt z ++ F.R) g2
        -- 같은 나머지에서 다시 m 번
        have again : ∀ m (Q : List Int), r32 Q = r32 (q.map val) → Q.length = q.length → ∃ Q', runL (Rp m (fl (Rp j v') q.length)) Q (txt z ++ F.R) = some (Q', txt z ++ F.R) ∧ r32 Q' = r32 (q.map val) ∧ Q'.length = q.length := by
          intro m; induction m with
          | zero => intro Q h1 h2; exact ⟨Q, rfl, h1, h2⟩
          | succ m ih =>
            intro Q h1 h2
            obtain ⟨Q1, b1, b2, b3⟩ := rn32_ok (l := Rp j v') (Q := Q) (txt z ++ F.R) (by rw [h1]; exact g2)
            rw [h2] at b1 b3
            obtain ⟨Q2, d1, d2, d3⟩ := ih Q1 b2 (by rw [b3, ln])
            exact ⟨Q2, by rw [Rp_succ, runL_app, b1]; exact d1, d2, d3⟩
        exact again (m+1) _ rfl (by simp)
    obtain ⟨Q', d1, _⟩ := key m
    refine ⟨_, _, ?_, ?_, d1⟩
    · refine Rp_len (fun e => ?_) m
      have h3 : 1 ≤ j := Nat.le_of_ble_eq_true h3
      have := congrArg List.length e
      rw [fl_len] at this
      have := Rp_len hp.ne j
      simp_all
    · refine Tile.CT.rep ?_ m
      rw [hq, (hp.st.rep j).1]; exact c2.rep j


/-- **확인된 증명서가 있으면 그런 길을 지나는 풀이는 없다.** -/
theorem chk_false {G : Tile g} {V p0 p u' v'} (hp : Lp G V p0 p u' v') {F : Fz} {L c} (hL : Lib F L) (hc : Ch c) (hlive : G.Live V F p0 c) {cr : Crt} (h : cr.chk L c (str u') (str v') = true) : False := by
  cases cr with
  | lose a b m k => exact lose_false hp hL hc hlive h
  | dbl a b j h' o M r => exact dbl_false hp hL hc hlive h
  | odd a j => exact odd_false hp hL hc hlive h

end Aheui
#print axioms Aheui.chk_false
