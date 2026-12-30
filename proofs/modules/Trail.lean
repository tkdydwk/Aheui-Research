import Rail
import NoSub
/-! # 명령 순서를 따라가기
  `상` 을 지난 뒤의 실행을 배치 위의 길(`Wd.Path`)과 큐의 값(`runL`)으로 나누어 본다.
  실제로 끝까지 가는 옳은 실행 하나가 그 길을 지나면, 길의 걸음마다 ㅎ 이나 맣 이 끼어들지 않는다(`CT`). 그다음부터는 어떤 입력이든 같은 길을 간다. -/
namespace Aheui
variable {g : List (List Char)}

def opA : Nat → Op | 0 => .br | 1 => .readChr | 2 => .add | 3 => .dup | _ => .sel 21

theorem nmA_op {o x} (h : nmA o = some x) : o = opA x := by
  unfold nmA at h; split at h <;> cases h <;> rfl
theorem Tile.fetch_k (G : Tile g) (V) {p : Ps} (hp : p.c < 5) : fetch g (G.k V p) = opA p.c := by
  have h1 := G.cell p.c hp
  have h2 := G.name p.c hp
  unfold nmAt at h2; rw [h1] at h2
  unfold fetch Tile.k; rw [h1]; exact nmA_op h2

/-- 명령 하나: 새 큐, 남은 입력, 모음 방향으로 가는가 -/
def one (c : Nat) (Q : List Int) (I : List Char) : List Int × List Char × Bool :=
  match c with
  | 0 => (match Q with | [] => ([], I, false) | a :: t => (t, I, decide (a ≠ 0)))
  | 1 => (match I with | [] => (Q ++ [-1], [], true) | c :: I => (Q ++ [(c.toNat : Int)], I, true))
  | 2 => (match Q with | a :: b :: t => (t ++ [wrap64 (b + a)], I, true) | _ => (Q, I, false))
  | 3 => (match Q with | [] => ([], I, false) | a :: t => (a :: a :: t, I, true))
  | _ => (Q, I, true)

theorem vexec_one (c Q I) : vexec wrap64 (opA c) 21 Q I = .ok (one c Q I).2.2 [] 21 (one c Q I).1 (one c Q I).2.1 := by
  match c with
  | 0 => cases Q <;> rfl
  | 1 => cases I <;> simp [opA, vexec, one, ins]
  | 2 => rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [opA, vexec, binFun, vbin, one, ins]
  | 3 => cases Q <;> simp [opA, vexec, one]
  | n+4 => rfl

/-- 자리 p 에서 큐 Q, 입력 I 로 시작한 실행이 n 걸음 안에 T 를 찍고 끝난다 -/
def Tile.Run (G : Tile g) (V : View2) (n : Nat) (p : Ps) (Q : List Int) (I : List Char) (T : List Char) : Prop :=
  veval wrap64 g n (G.k V p) 21 Q I = some T

/-- p 를 f 쪽으로 떠나면 ㅎ 이나 맣 을 만나지 않고 p' 으로 간다 -/
def Tile.Clr (G : Tile g) (V : View2) (p : Ps) (f : Bool) (p' : Ps) : Prop :=
  (G.wd V).mv p f = some p' ∧ p'.c < 5 ∧ ∀ n l i T, veval wrap64 g n (next g (G.k V p) f) 21 l i = some T → ∃ n', n' ≤ n ∧ G.Run V n' p' l i T

theorem Tile.edge (G : Tile g) (V) {p : Ps} (hp : p.c < 5) {f n l i T} (h : veval wrap64 g n (next g (G.k V p) f) 21 l i = some T) :
    Stops wrap64 g (next g (G.k V p) f) ∨ ∃ p', G.Clr V p f p' := by
  obtain ⟨k', hl⟩ := veval_land h
  cases e : nmAt g k'.r k'.c with
  | none =>
    left
    obtain ⟨ch, h1, h2⟩ := land_hg hl
    have hf : fetch g k' = opOf ch := by unfold fetch; rw [h1]
    rcases G.rest _ _ _ h1 h2 e with e | e
    · exact (halt_stops (hf.trans e)).back (land_to hl)
    · exact (print_stops (hf.trans e)).back (land_to hl)
  | some y =>
    right
    obtain ⟨p', h1, h2, h3, h4⟩ := G.step V hp hl e
    refine ⟨p', h1, h2 ▸ h3, fun n l i T h => ?_⟩
    obtain ⟨n', a, b⟩ := land_to (w := wrap64) hl _ _ _ _ h
    exact ⟨n', a, by unfold Tile.Run; rw [← h4]; exact b⟩

theorem Tile.run_one (G : Tile g) (V) {p : Ps} (hp : p.c < 5) {n Q I T} (h : G.Run V n p Q I T) :
    ∃ n', n' + 1 ≤ n ∧ veval wrap64 g n' (next g (G.k V p) (one p.c Q I).2.2) 21 (one p.c Q I).1 (one p.c Q I).2.1 = some T :=
  vstep' h (by rw [G.fetch_k V hp]; exact vexec_one _ _ _)

/-! ### 길 -/

/-- 배치 위의 길. 지나는 칸과, 명령이 모음 방향으로 보내는지를 차례로 적는다. -/
inductive Wd.Path (W : Wd) : Ps → List (Nat × Bool) → Ps → Prop where
  | nil {p} : Path W p [] p
  | cons {p p' q f l} : W.mv p f = some p' → Path W p' l q → Path W p ((p.c, f) :: l) q
/-- ㅎ 도 맣 도 끼어들지 않는 길 -/
inductive Tile.CT (G : Tile g) (V : View2) : Ps → List (Nat × Bool) → Ps → Prop where
  | nil {p} : CT G V p [] p
  | cons {p p' q f l} : G.Clr V p f p' → CT G V p' l q → CT G V p ((p.c, f) :: l) q

theorem Wd.Path.app {W : Wd} {p l q l' r} (h : W.Path p l q) (h' : W.Path q l' r) : W.Path p (l ++ l') r := by
  induction h with | nil => exact h' | cons a _ ih => exact .cons a (ih h')
theorem Tile.CT.app {G : Tile g} {V p l q l' r} (h : G.CT V p l q) (h' : G.CT V q l' r) : G.CT V p (l ++ l') r := by
  induction h with | nil => exact h' | cons a _ ih => exact .cons a (ih h')
theorem Tile.CT.split {G : Tile g} {V} : ∀ {l l' p q}, G.CT V p (l ++ l') q → ∃ r, G.CT V p l r ∧ G.CT V r l' q := by
  intro l; induction l with
  | nil => intro l' p q h; exact ⟨p, .nil, h⟩
  | cons a l ih =>
    intro l' p q h
    cases h with
    | cons h1 h2 => obtain ⟨r, h3, h4⟩ := ih h2; exact ⟨r, .cons h1 h3, h4⟩
theorem Tile.CT.lt {G : Tile g} {V p l q} (h : G.CT V p l q) (hp : p.c < 5) : q.c < 5 := by
  induction h with | nil => exact hp | cons a _ ih => exact ih a.2.1

/-- l 을 차례로 하면서 방향이 모두 맞을 때의 큐와 입력 -/
def runL : List (Nat × Bool) → List Int → List Char → Option (List Int × List Char)
  | [], Q, I => some (Q, I)
  | (c, f) :: l, Q, I => if (one c Q I).2.2 = f then runL l (one c Q I).1 (one c Q I).2.1 else none

theorem runL_app : ∀ {l l' Q I}, runL (l ++ l') Q I = (runL l Q I).bind fun s => runL l' s.1 s.2 := by
  intro l; induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro l' Q I; obtain ⟨c, f⟩ := a
    simp only [List.cons_append, runL]; split
    · exact ih
    · rfl

theorem Tile.CT.run {G : Tile g} {V p l q} (h : G.CT V p l q) (hp : p.c < 5) {n Q I Q' I' T} (hr : runL l Q I = some (Q', I')) (hn : G.Run V n p Q I T) :
    ∃ n', n' + l.length ≤ n ∧ G.Run V n' q Q' I' T := by
  induction h generalizing n Q I with
  | nil => cases hr; exact ⟨n, Nat.le_refl _, hn⟩
  | @cons p p' q f l a _ ih =>
    unfold runL at hr
    split at hr
    · rename_i hf
      obtain ⟨n1, h1, h2⟩ := G.run_one V hp hn
      rw [hf] at h2
      obtain ⟨n2, h3, h4⟩ := a.2.2 _ _ _ _ h2
      obtain ⟨n3, h5, h6⟩ := ih a.2.1 hr h4
      exact ⟨n3, by simp only [List.length_cons]; omega, h6⟩
    · cases hr

/-- 옳은 출력의 첫 글자 -/
def Sg (T : List Char) : Prop := ∃ c r, T = c :: r ∧ (c = '-' ∨ c = '1')
/-- 큐가 비지 않았고, 맨 앞을 찍어도 옳은 첫 글자가 아니다 -/
def Hd (Q : List Int) : Prop := ∃ v t, Q = v :: t ∧ v ≠ 45 ∧ v ≠ 49

theorem no_stop {k Q n I T} (hq : Hd Q) (hs : Stops wrap64 g k) (h : veval wrap64 g n k 21 Q I = some T) (hT : Sg T) : False := by
  obtain ⟨v, t, rfl, h1, h2⟩ := hq
  obtain ⟨c, r, rfl, hc⟩ := hT
  rcases hs n _ _ _ (by simp) h with e | ⟨a, t', T', e, e'⟩
  · cases e
  · cases e
    have e' := (List.cons.inj e').1
    rcases hc with rfl | rfl
    · exact h1 (chr_eq (by decide) e'.symm)
    · exact h2 (chr_eq (by decide) e'.symm)

/-- l 을 하는 동안 방향이 맞고, 명령마다 끝난 큐가 `Hd` 이다 -/
def Fine2 : List (Nat × Bool) → List Int → List Char → Prop
  | [], _, _ => True
  | (c, f) :: l, Q, I => (one c Q I).2.2 = f ∧ Hd (one c Q I).1 ∧ Fine2 l (one c Q I).1 (one c Q I).2.1

theorem Fine2.run : ∀ {l Q I}, Fine2 l Q I → ∃ s, runL l Q I = some s := by
  intro l; induction l with
  | nil => intro Q I _; exact ⟨_, rfl⟩
  | cons a l ih =>
    intro Q I h; obtain ⟨c, f⟩ := a
    obtain ⟨h1, _, h3⟩ := h
    unfold runL; rw [if_pos h1]; exact ih h3

/-- **옳은 실행이 지나는 길에는 ㅎ 도 맣 도 끼어들지 않는다.** -/
theorem Tile.ct_of (G : Tile g) (V) {p l q} (h : (G.wd V).Path p l q) (hp : p.c < 5) {n Q I T} (hg : Fine2 l Q I) (hn : G.Run V n p Q I T) (hT : Sg T) : G.CT V p l q := by
  induction h generalizing n Q I with
  | nil => exact .nil
  | @cons p p' q f l hm _ ih =>
    obtain ⟨h1, h2, h3⟩ := hg
    obtain ⟨n1, _, h5⟩ := G.run_one V hp hn
    rw [h1] at h5
    rcases G.edge V hp h5 with hs | ⟨p2, hc⟩
    · exact (no_stop h2 hs h5 hT).elim
    · have : p2 = p' := Option.some.inj (hc.1.symm.trans hm)
      subst this
      obtain ⟨n2, _, h6⟩ := hc.2.2 _ _ _ _ h5
      exact .cons hc (ih hc.2.1 h3 h6)

/-- 갈 칸이 없는 길로는 옳은 실행이 끝나지 못한다 -/
theorem Tile.dead (G : Tile g) (V) {p : Ps} (hp : p.c < 5) {f n Q I T} (h0 : (G.wd V).mv p f = none) (h1 : (one p.c Q I).2.2 = f) (h2 : Hd (one p.c Q I).1)
    (hn : G.Run V n p Q I T) (hT : Sg T) : False := by
  obtain ⟨n1, _, h5⟩ := G.run_one V hp hn
  rw [h1] at h5
  rcases G.edge V hp h5 with hs | ⟨p2, hc⟩
  · exact no_stop h2 hs h5 hT
  · have := hc.1; rw [h0] at this; cases this

/-- 끝없이 되풀이할 수 있는 길에 들면 끝나지 않는다 -/
theorem Tile.loop (G : Tile g) (V) {p : Ps} (hp : p.c < 5) {n Q I T} (h : ∀ m, ∃ l s, m ≤ l.length ∧ G.CT V p l p ∧ runL l Q I = some s) (hn : G.Run V n p Q I T) : False := by
  obtain ⟨l, s, h1, h2, h3⟩ := h (n+1)
  obtain ⟨n', h4, _⟩ := h2.run hp h3 hn
  omega

/-! ### 0 을 보지 않는 동안의 길: 방향은 큐의 길이만으로 정해진다 -/

/-- 명령 c 가 앞으로 가려면 있어야 하는 원소 수 -/
def nC : Nat → Nat | 0 => 1 | 2 => 2 | 3 => 1 | _ => 0
/-- 길이 n 에서 명령 c 를 마친 뒤의 길이 -/
def lnC (c n : Nat) : Nat := if nC c ≤ n then (match c with | 0 => n - 1 | 1 => n + 1 | 2 => n - 1 | 3 => n + 1 | _ => n) else n
def lnL : List Nat → Nat → Nat
  | [], n => n
  | c :: l, n => lnL l (lnC c n)
/-- 방향을 붙인 명령열 -/
def fl : List Nat → Nat → List (Nat × Bool)
  | [], _ => []
  | c :: l, n => (c, decide (nC c ≤ n)) :: fl l (lnC c n)

theorem fl_app : ∀ {l l' n}, fl (l ++ l') n = fl l n ++ fl l' (lnL l n) := by
  intro l; induction l with | nil => intros; rfl | cons c l ih => intro l' n; simp only [List.cons_append, fl, lnL, ih]
theorem lnL_app : ∀ {l l' n}, lnL (l ++ l') n = lnL l' (lnL l n) := by
  intro l; induction l with | nil => intros; rfl | cons c l ih => intro l' n; simp only [List.cons_append, lnL, ih]
theorem fl_len : ∀ {l n}, (fl l n).length = l.length := by
  intro l; induction l with | nil => intros; rfl | cons c l ih => intro n; simp only [fl, List.length_cons, ih]

/-- 0 이 아닌 값만 있으면 방향과 길이가 `fl` 대로다 -/
theorem one_nz {c Q I} (h : c = 0 → ∀ a t, Q = a :: t → a ≠ 0) : (one c Q I).2.2 = decide (nC c ≤ Q.length) ∧ (one c Q I).1.length = lnC c Q.length := by
  match c with
  | 0 =>
    cases Q with
    | nil => simp [one, nC, lnC]
    | cons a t => have := h rfl a t rfl; simp [one, nC, lnC, this]
  | 1 => cases I <;> simp [one, nC, lnC]
  | 2 => rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [one, nC, lnC]
  | 3 => cases Q <;> simp [one, nC, lnC]
  | n+4 => simp [one, nC, lnC]

/-! ### 자연수로 적은 큐 -/

/-- 2⁶⁴ 보다 작은 자연수로 적은 값 -/
def val (a : Nat) : Int := wrap64 a
theorem val_zero {a : Nat} (h : a < 2^64) : val a = 0 ↔ a = 0 := by unfold val wrap64; omega
theorem val_add (a b : Nat) : wrap64 (val b + val a) = val ((a + b) % 2^64) := by unfold val wrap64; omega
theorem val_small {a : Nat} (h : a < 2^63) : val a = a := by unfold val wrap64; omega
theorem val_inj2 {a b : Nat} (h : a < 2^64) (h' : b < 2^64) (e : val a = val b) : a = b := by unfold val wrap64 at e; omega

/-- 글자 번호의 목록을 입력으로 -/
def txt (z : List Nat) : List Char := z.map Char.ofNat

/-- `one` 을 자연수로. 정해 둔 글자 z 를 다 읽었으면 `none`. -/
def oneN (c : Nat) (q z : List Nat) : Option (List Nat × List Nat × Bool) :=
  match c with
  | 0 => (match q with | [] => some ([], z, false) | a :: t => some (t, z, !(Nat.beq a 0)))
  | 1 => (match z with | [] => none | c :: z => some (q ++ [c], z, true))
  | 2 => (match q with | a :: b :: t => some (t ++ [(a + b) % 18446744073709551616], z, true) | _ => some (q, z, false))
  | 3 => (match q with | [] => some ([], z, false) | a :: t => some (a :: a :: t, z, true))
  | _ => some (q, z, true)

def Bd (l : List Nat) : Prop := ∀ a ∈ l, a < 2^64
def Ch (l : List Nat) : Prop := ∀ a ∈ l, a < 1000

theorem ofNat_toNat {a : Nat} (h : a < 1000) : (Char.ofNat a).toNat = a := by
  unfold Char.ofNat
  rw [dif_pos (show a.isValidChar from .inl (by omega))]
  show (UInt32.ofNatLT a _).toNat = a
  simp

theorem oneN_ok {c q z q' z' f} (h : oneN c q z = some (q', z', f)) (hq : Bd q) (hz : Ch z) (R : List Char) :
    one c (q.map val) (txt z ++ R) = (q'.map val, txt z' ++ R, f) ∧ Bd q' ∧ Ch z' := by
  match c with
  | 0 =>
    cases q with
    | nil => cases h; exact ⟨rfl, hq, hz⟩
    | cons a t =>
      cases h
      refine ⟨?_, fun x hx => hq x (List.mem_cons_of_mem _ hx), hz⟩
      have := val_zero (hq a (List.mem_cons_self ..))
      simp only [one, List.map_cons, Prod.mk.injEq, true_and]
      cases e : Nat.beq a 0 with
      | true => have := this.2 (Nat.eq_of_beq_eq_true e); simp [this]
      | false => have : val a ≠ 0 := fun h => by rw [this.1 h] at e; cases e
                 simp [this]
  | 1 =>
    cases z with
    | nil => cases h
    | cons a z =>
      cases h
      have ha := hz a (List.mem_cons_self ..)
      refine ⟨?_, fun x hx => ?_, fun x hx => hz x (List.mem_cons_of_mem _ hx)⟩
      · simp only [one, txt, List.map_cons, List.cons_append, ofNat_toNat ha, List.map_append, List.map_nil, val_small (show a < 2^63 by omega)]
      · rcases List.mem_append.1 hx with h | h
        · exact hq x h
        · rw [List.mem_singleton.1 h]; omega
  | 2 =>
    rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩
    · cases h; exact ⟨rfl, hq, hz⟩
    · cases h; exact ⟨rfl, hq, hz⟩
    · cases h
      refine ⟨?_, fun x hx => ?_, hz⟩
      · simp only [one, List.map_cons, List.map_append, List.map_nil, val_add]
      · rcases List.mem_append.1 hx with h | h
        · exact hq x (by simp [h])
        · rw [List.mem_singleton.1 h]; exact Nat.mod_lt _ (by decide)
  | 3 =>
    cases q with
    | nil => cases h; exact ⟨rfl, hq, hz⟩
    | cons a t => cases h; exact ⟨rfl, fun x hx => hq x (by simpa using hx), hz⟩
  | n+4 => cases h; exact ⟨rfl, hq, hz⟩

/-- 방향까지 맞는지 보며 자연수로 돌린다 -/
def runN : List (Nat × Bool) → List Nat → List Nat → Option (List Nat × List Nat)
  | [], q, z => some (q, z)
  | (c, f) :: l, q, z => match oneN c q z with
    | none => none
    | some (q', z', f') => if f' = f then runN l q' z' else none

theorem runN_ok : ∀ {l q z q' z'}, runN l q z = some (q', z') → Bd q → Ch z → ∀ R, runL l (q.map val) (txt z ++ R) = some (q'.map val, txt z' ++ R) ∧ Bd q' ∧ Ch z' := by
  intro l; induction l with
  | nil => intro q z q' z' h h1 h2 R; cases h; exact ⟨rfl, h1, h2⟩
  | cons a l ih =>
    intro q z q' z' h h1 h2 R; obtain ⟨c, f⟩ := a
    unfold runN at h
    cases e : oneN c q z with
    | none => rw [e] at h; cases h
    | some s =>
      obtain ⟨q1, z1, f1⟩ := s
      rw [e] at h; simp only at h
      split at h
      · rename_i hf
        obtain ⟨e1, e2, e3⟩ := oneN_ok e h1 h2 R
        unfold runL; rw [e1]; simp only [if_pos hf]; exact ih h e2 e3 R
      · cases h

/-! ### 입력들 -/

/-- 옳은 실행을 가진 입력들. 정해 둔 글자 z 뒤에 언제나 같은 R 이 온다. `Ans z T` 는 T 가 그 입력의 (앞에서 찍은 것을 뺀) 옳은 출력이라는 뜻이다. -/
structure Fz where
  Z : List Nat → Prop
  R : List Char
  Ans : List Nat → List Char → Prop
  ch : ∀ z, Z z → Ch z
  sg : ∀ z T, Z z → Ans z T → Sg T
  dif : ∀ z z' T, Z z → Z z' → z ≠ z' → Ans z T → Ans z' T → False

/-- p 에서 큐 Q 로, 앞에 정해진 글자 c 를 두고 시작한 실행이 모든 입력에서 옳게 끝난다 -/
def Tile.Live (G : Tile g) (V : View2) (F : Fz) (p : Ps) (c : List Nat) : Prop := ∀ z, F.Z z → ∃ n T, G.Run V n p [] (txt (c ++ z) ++ F.R) T ∧ F.Ans z T

theorem nil_sm : Bd [] := fun _ h => by cases h
theorem Ch.app {a b} (h : Ch a) (h' : Ch b) : Ch (a ++ b) := fun x hx => by rcases List.mem_append.1 hx with e | e; exact h x e; exact h' x e

/-- **두 입력이 같은 길을 지나 같은 상태가 되면 모순이다.** -/
theorem Tile.merge (G : Tile g) (V) {F : Fz} {p c l r a b s} (hp : p.c < 5) (hc : Ch c) (hL : G.Live V F p c) (hct : G.CT V p l r) (ha : F.Z a) (hb : F.Z b) (hne : a ≠ b)
    (h1 : runN l [] (c ++ a) = some s) (h2 : runN l [] (c ++ b) = some s) : False := by
  obtain ⟨n, T, a1, a2⟩ := hL a ha
  obtain ⟨n', T', b1, b2⟩ := hL b hb
  obtain ⟨q, z⟩ := s
  obtain ⟨_, _, a3⟩ := hct.run hp (runN_ok h1 nil_sm (hc.app (F.ch a ha)) F.R).1 a1
  obtain ⟨_, _, b3⟩ := hct.run hp (runN_ok h2 nil_sm (hc.app (F.ch b hb)) F.R).1 b1
  have := veval_det _ _ _ _ _ _ _ _ a3 b3
  subst this
  exact F.dif a b T ha hb hne a2 b2

end Aheui
#print axioms Aheui.Tile.ct_of
#print axioms Aheui.Tile.merge
