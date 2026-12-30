import Cert
import Round
/-! # 값을 따라가기
  상수만 두 배 하는 되풀이에서는 값이 언젠가 2⁶⁴ 을 넘어 0 이 되고, 그때부터 `ㅊ` 이 다른 쪽으로 간다. 거기서부터는 값을 실제로 계산하며 따라간다.
  상태는 두 가지이다. 숫자를 읽기 전(`dig = false`)에는 모든 입력이 같은 큐를 가지고, 읽은 뒤에는 정해 둔 입력 X 마다 큐를 하나씩 가진다.
  이미 아는 길(E)은 배치를 다시 살피지 않고 따라간다. 되풀이가 끝나지 않는 까닭 셋을 `lps` 가 찾는다. -/
namespace Aheui
noncomputable section

abbrev Run1 := List Nat × List Nat

/-! ### 함수 -/

def snc (q : List Nat) (a : Nat) (k : List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [a]) (fun x _ ih k => ih fun t => k (x :: t)) q k
/-- 명령 하나를 한 실행에 -/
def st1 (c : Nat) (r : Run1) (k : Bool → Run1 → Bool) : Bool :=
  Prod.rec (fun q z => Nat.rec (List.rec (k false ([], z)) (fun a t _ => Nat.rec (k false (t, z)) (fun _ _ => k true (t, z)) a) q)
    (fun c _ => Nat.rec (List.rec false (fun a z' _ => snc q a fun q' => k true (q', z')) z)
      (fun c _ => Nat.rec (List.rec (k false (q, z)) (fun a t _ => List.rec (k false (q, z)) (fun b t' _ => frc (Nat.mod (Nat.add a b) 18446744073709551616) fun s => snc t' s fun q' => k true (q', z)) t) q)
        (fun c _ => Nat.rec (List.rec (k false ([], z)) (fun a t _ => k true (a :: a :: t, z)) q) (fun _ _ => k true (q, z)) c) c) c) c) r
def bxr (a b : Bool) : Bool := Bool.rec (Bool.rec true false b) b a
/-- 첫 실행의 방향이 f 일 때 나머지도 모두 f 여야 한다 -/
def stB (c : Nat) (f : Bool) (rs : List Run1) (k : List Run1 → Bool) : Bool :=
  List.rec (motive := fun _ => (List Run1 → Bool) → Bool) (fun k => k []) (fun r _ ih k => st1 c r fun f' r' => bif' (bxr f' f) (ih fun t => k (r' :: t)) false) rs k
def stA (c : Nat) (rs : List Run1) (k : Bool → List Run1 → Bool) : Bool :=
  List.rec false (fun r t _ => st1 c r fun f r' => stB c f t fun t' => k f (r' :: t')) rs
/-- 숫자를 처음 읽을 때 입력마다의 실행으로 나눈다 -/
def stS (XT : List (List Nat)) (c : Nat) (dig : Bool) (rs : List Run1) (k : Bool → Bool → List Run1 → Bool) : Bool :=
  Bool.rec (bif' (Nat.beq c 1) (List.rec false (fun r _ _ => Prod.rec (fun q z => List.rec (stA c (List.map (fun t => (q, t)) XT) fun f rs' => k f true rs') (fun _ _ _ => stA c rs fun f rs' => k f false rs') z) r) rs)
    (stA c rs fun f rs' => k f false rs')) (stA c rs fun f rs' => k f true rs') dig

/-- 길의 표에서 찾는다 -/
def look (e : Nat) (E : List (Nat × Nat)) (n : Bool) (k : Nat → Bool) : Bool :=
  List.rec n (fun p _ ih => Prod.rec (fun a b => bif' (Nat.beq a e) (k b) ih) p) E
def ekey (key : Nat) (f : Bool) : Nat := Nat.add (Nat.mul 2 key) (Bool.rec 0 1 f)
/-- 지나온 자리: 번호, 방향, 그때 첫 실행의 큐 -/
abbrev TE := Nat × Bool × List Nat
def kn1 (E : List (Nat × Nat)) (br : Nat → Bool → Bool → List Run1 → Bool) (em : Bool → List Run1 → Bool) (ih : Nat → Bool → List Run1 → List TE → Bool) (key : Nat) (rs : List Run1) (tr : List TE) (f dig' : Bool) (rs' : List Run1) : Bool :=
  List.rec false (fun r _ _ => Prod.rec (fun q _ => List.rec (em dig' rs') (fun _ _ _ => look (ekey key f) E (br key f dig' rs') fun key' => ih key' dig' rs' ((key, f, (List.rec [] (fun r _ _ => r.1) rs : List Nat)) :: tr)) q) r) rs'
/-- 아는 길을 n 걸음까지 따라간다. 모르는 데로 나가면 br, 큐가 비면 em, 다 가면 en 이다. -/
def kn (XT : List (List Nat)) (E : List (Nat × Nat)) (br : Nat → Bool → Bool → List Run1 → Bool) (em : Bool → List Run1 → Bool) (en : Nat → Bool → List Run1 → List TE → Bool) (n : Nat) :
    Nat → Bool → List Run1 → List TE → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool → List Run1 → List TE → Bool) en (fun _ ih key dig rs tr => stS XT (Nat.div key 8) dig rs (kn1 E br em ih key rs tr)) n

def eqL (a b : List Nat) : Bool := List.rec (motive := fun _ => List Nat → Bool) (fun b => List.rec true (fun _ _ _ => false) b) (fun x _ ih b => List.rec false (fun y b _ => bif' (Nat.beq x y) (ih b) false) b) a b
def eqR (r r' : Run1) : Bool := bif' (eqL r.1 r'.1) (eqL r.2 r'.2) false
/-- 두 실행이 같아졌는가 -/
def lst2 (rs : List Run1) : Bool := List.rec false (fun r t ih => bif' (List.rec false (fun r' _ ih => bif' (eqR r r') true ih) t) true ih) rs

/-! ### 뜻 -/

variable {g : List (List Char)}

/-- 어디서 시작하든: S Q I T 는 큐 Q 와 입력 I 로 T 를 찍고 끝난다는 뜻이다 -/
abbrev Sem := List Int → List Char → List Char → Prop
def At (G : Tile g) (V : View2) (p : Ps) : Sem := fun Q I T => ∃ n, G.Run V n p Q I T
def Af (G : Tile g) (V : View2) (p : Ps) (f : Bool) : Sem := fun Q I T => ∃ n, veval wrap64 g n (next g (G.k V p) f) 21 Q I = some T

/-- 정해 둔 입력들: 앞부분 x 뒤에 tl, 그 뒤에 아무거나. `Ok z Y T` 는 앞에 정해진 글자 가운데 z 를 아직 읽지 않았고
  남은 글자가 Y 일 때(Y 는 z 로 시작하지 않아도 된다) T 를 찍는 실행이 있다는 뜻이다. -/
structure Lb (F : Fz) (Ok : List Nat → List Char → List Char → Prop) (z0 : List Nat) (X : List (List Nat)) (tl : List Nat) (R' : List Char) : Prop where
  ok : ∀ x ∈ X, ∃ T, Ok [] (txt x ++ F.R) T ∧ F.Ans x T
  mv : ∀ a z Y T, (a :: z) <:+ z0 → Ok z Y T → Ok (a :: z) (Char.ofNat a :: Y) T
  z : ∀ x ∈ X, F.Z x
  nd : X.Nodup
  ne : X ≠ []
  r : F.R = txt tl ++ R'
  ch : Ch tl
  okc : Okc F.R

variable {F : Fz} {Ok : List Nat → List Char → List Char → Prop} {X : List (List Nat)} {tl : List Nat} {R' : List Char} {z0 : List Nat}

/-- 상태가 옳은 실행들을 적고 있다 -/
def Alv (F : Fz) (Ok : List Nat → List Char → List Char → Prop) (X : List (List Nat)) (R' : List Char) (z0 : List Nat) (S : Sem) : Bool → List Run1 → Prop
  | false, rs => ∃ q z, rs = [(q, z)] ∧ Bd q ∧ (Ch z ∧ z <:+ z0) ∧ ∀ Y T, Ok z Y T → S (q.map val) Y T
  | true, rs => ∃ φ : List Nat → Run1, rs = X.map φ ∧ ∀ x ∈ X, Bd (φ x).1 ∧ Ch (φ x).2 ∧ ∃ T, S ((φ x).1.map val) (txt (φ x).2 ++ R') T ∧ F.Ans x T

theorem Lb.pre (h : Lb F Ok z0 X tl R') {x} (hx : x ∈ X) : ∀ {z}, z <:+ z0 → ∃ T, Ok z (txt z ++ (txt x ++ F.R)) T ∧ F.Ans x T := by
  obtain ⟨T, t1, t2⟩ := h.ok x hx
  intro z hz
  refine ⟨T, ?_, t2⟩
  induction z with
  | nil => exact t1
  | cons a z ih => exact h.mv a z _ T hz (ih ((List.suffix_cons a z).trans hz))
theorem Alv.mono {S S' : Sem} (h : ∀ Q I T, S Q I T → S' Q I T) : ∀ {dig rs}, Alv F Ok X R' z0 S dig rs → Alv F Ok X R' z0 S' dig rs := by
  intro dig rs a; cases dig with
  | false => obtain ⟨q, z, e, b1, b2, b3⟩ := a; exact ⟨q, z, e, b1, b2, fun Y T hY => h _ _ _ (b3 Y T hY)⟩
  | true => obtain ⟨φ, e, b⟩ := a; exact ⟨φ, e, fun x hx => by obtain ⟨b1, b2, T, t1, t2⟩ := b x hx; exact ⟨b1, b2, T, h _ _ _ t1, t2⟩⟩

theorem snc_eq {q a k} : snc q a k = k (q ++ [a]) := by
  unfold snc; induction q generalizing k with
  | nil => rfl
  | cons x q ih => show (List.rec (motive := fun _ => (List Nat → Bool) → Bool) _ _ q fun t => k (x :: t) : Bool) = _; rw [ih]; rfl
theorem st1_ok {c r k} (h : st1 c r k = true) : ∃ q' z' f, oneN c r.1 r.2 = some (q', z', f) ∧ k f (q', z') = true := by
  obtain ⟨q, z⟩ := r
  match c with
  | 0 =>
    cases q with
    | nil => exact ⟨_, _, _, rfl, h⟩
    | cons a t => cases a with
      | zero => exact ⟨_, _, _, rfl, h⟩
      | succ a => exact ⟨_, _, _, rfl, h⟩
  | 1 =>
    cases z with
    | nil => cases h
    | cons a z => exact ⟨_, _, _, rfl, by have h : snc q a (fun q' => k true (q', z)) = true := h; rwa [snc_eq] at h⟩
  | 2 =>
    rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩
    · exact ⟨_, _, _, rfl, h⟩
    · exact ⟨_, _, _, rfl, h⟩
    · have h : (frc (Nat.mod (Nat.add a b) 18446744073709551616) fun s => snc t s fun q' => k true (q', z)) = true := h
      rw [frc_eq, snc_eq] at h; exact ⟨_, _, _, rfl, h⟩
  | 3 => cases q <;> exact ⟨_, _, _, rfl, h⟩
  | n+4 => exact ⟨_, _, _, rfl, h⟩

/-- 한 걸음 뒤의 실행들 -/
def nx1 (c : Nat) (r : Run1) : Run1 := match oneN c r.1 r.2 with | some (q, z, _) => (q, z) | none => r
theorem bxr_eq {a b} (h : bxr a b = true) : a = b := by cases a <;> cases b <;> first | rfl | cases h
theorem stB_ok {c f} {α : Type} {φ : α → Run1} : ∀ {l : List α} {k}, stB c f (l.map φ) k = true → (∀ x ∈ l, ∃ q z, oneN c (φ x).1 (φ x).2 = some (q, z, f)) ∧ k (l.map fun x => nx1 c (φ x)) = true := by
  intro l; induction l with
  | nil => intro k h; exact ⟨fun _ h => (nomatch h), h⟩
  | cons a l ih =>
    intro k h
    have h : st1 c (φ a) (fun f' r' => bif' (bxr f' f) (stB c f (l.map φ) fun t => k (r' :: t)) false) = true := h
    obtain ⟨q, z, f', e, h⟩ := st1_ok h
    have h := bif_and h
    have := bxr_eq h.1; subst this
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨q, z, e⟩
      · exact h1 x hx
    · have : nx1 c (φ a) = (q, z) := by unfold nx1; rw [e]
      rw [List.map_cons, this]; exact h2
theorem stA_ok {c} {α : Type} {φ : α → Run1} {l : List α} {k} (h : stA c (l.map φ) k = true) : ∃ f, (∀ x ∈ l, ∃ q z, oneN c (φ x).1 (φ x).2 = some (q, z, f)) ∧ k f (l.map fun x => nx1 c (φ x)) = true := by
  cases l with
  | nil => cases h
  | cons a l =>
    have h : st1 c (φ a) (fun f r' => stB c f (l.map φ) fun t' => k f (r' :: t')) = true := h
    obtain ⟨q, z, f, e, h⟩ := st1_ok h
    obtain ⟨h1, h2⟩ := stB_ok h
    have e2 : nx1 c (φ a) = (q, z) := by unfold nx1; rw [e]
    refine ⟨f, fun x hx => ?_, by rw [List.map_cons, e2]; exact h2⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨q, z, e⟩
    · exact h1 x hx

theorem nx1_run {G : Tile g} {V p r f q z} {S : List Char} (hp : p.c < 5) (e : oneN p.c r.1 r.2 = some (q, z, f)) (h1 : Bd r.1) (h2 : Ch r.2) {T} (h : At G V p (r.1.map val) (txt r.2 ++ S) T) :
    nx1 p.c r = (q, z) ∧ Bd q ∧ Ch z ∧ Af G V p f (q.map val) (txt z ++ S) T ∧ one p.c (r.1.map val) (txt r.2 ++ S) = (q.map val, txt z ++ S, f) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨g1, g2, g3⟩ := oneN_ok e h1 h2 S
  obtain ⟨n', _, h4⟩ := G.run_one V hp h
  rw [g1] at h4
  exact ⟨by unfold nx1; rw [e], g2, g3, ⟨n', h4⟩, g1⟩

/-- 첫 실행의 큐 -/
def hdq (rs : List Run1) : List Nat := List.rec [] (fun r _ _ => r.1) rs
theorem oneN_suf {c q z q' z' f} (h : oneN c q z = some (q', z', f)) : z' <:+ z := by
  match c with
  | 0 => cases q <;> (cases h; exact List.suffix_refl _)
  | 1 => cases z with
    | nil => cases h
    | cons a z => cases h; exact List.suffix_cons _ _
  | 2 => rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> (cases h; exact List.suffix_refl _)
  | 3 => cases q <;> (cases h; exact List.suffix_refl _)
  | n+4 => cases h; exact List.suffix_refl _
theorem oneN_app {c q z q' z' f} (h : oneN c q z = some (q', z', f)) (y) : oneN c q (z ++ y) = some (q', z' ++ y, f) := by
  match c with
  | 0 => cases q <;> (cases h; rfl)
  | 1 => cases z with
    | nil => cases h
    | cons a z => cases h; rfl
  | 2 => rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> (cases h; rfl)
  | 3 => cases q <;> (cases h; rfl)
  | n+4 => cases h; rfl

/-- **한 걸음.** 모든 실행이 같은 쪽 f 로 떠나고, 첫 실행의 큐는 명령대로 바뀐다. -/
theorem stS_ok {G : Tile g} {V p dig rs k} (hB : Lb F Ok z0 X tl R') (hp : p.c < 5) (ha : Alv F Ok X R' z0 (At G V p) dig rs) (h : stS (X.map fun x => x ++ tl) p.c dig rs k = true) :
    ∃ f dig' rs', k f dig' rs' = true ∧ Alv F Ok X R' z0 (Af G V p f) dig' rs' ∧ ∃ I I', one p.c ((hdq rs).map val) I = ((hdq rs').map val, I', f) := by
  have many : ∀ {φ : List Nat → Run1} {k : Bool → List Run1 → Bool}, (∀ x ∈ X, Bd (φ x).1 ∧ Ch (φ x).2 ∧ ∃ T, At G V p ((φ x).1.map val) (txt (φ x).2 ++ R') T ∧ F.Ans x T) → stA p.c (X.map φ) k = true →
      ∃ f rs', k f rs' = true ∧ Alv F Ok X R' z0 (Af G V p f) true rs' ∧ ∃ I I', one p.c ((hdq (X.map φ)).map val) I = ((hdq rs').map val, I', f) := fun {φ k} b h => by
    obtain ⟨f, h1, h2⟩ := stA_ok h
    refine ⟨f, _, h2, ⟨fun x => nx1 p.c (φ x), rfl, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨b1, b2, T, b3, b4⟩ := b x hx
      obtain ⟨q, z, e⟩ := h1 x hx
      obtain ⟨c1, c2, c3, c4, _⟩ := nx1_run hp e b1 b2 b3
      show Bd (nx1 p.c (φ x)).1 ∧ _
      simp only [c1]; exact ⟨c2, c3, T, c4, b4⟩
    · cases X with
      | nil => exact absurd rfl hB.ne
      | cons x X =>
        obtain ⟨b1, b2, T, b3, _⟩ := b x (List.mem_cons_self ..)
        obtain ⟨q, z, e⟩ := h1 x (List.mem_cons_self ..)
        obtain ⟨c1, _, _, _, c5⟩ := nx1_run hp e b1 b2 b3
        exact ⟨_, _, by show one p.c ((φ x).1.map val) _ = ((nx1 p.c (φ x)).1.map val, _, f); rw [c1]; exact c5⟩
  cases dig with
  | true =>
    obtain ⟨φ, rfl, b⟩ := ha
    obtain ⟨f, rs', h1, h2, h3⟩ := many b h
    exact ⟨f, true, rs', h1, h2, h3⟩
  | false =>
    obtain ⟨q, z, rfl, b1, b2, b3⟩ := ha
    have single : stA p.c [(q, z)] (fun f rs' => k f false rs') = true → ∃ f dig' rs', k f dig' rs' = true ∧ Alv F Ok X R' z0 (Af G V p f) dig' rs' ∧ ∃ I I', one p.c ((hdq [(q, z)]).map val) I = ((hdq rs').map val, I', f) := fun h => by
      obtain ⟨f, h1, h2⟩ := stA_ok (φ := fun r : Run1 => r) (l := [(q, z)]) h
      obtain ⟨q', z', e⟩ := h1 (q, z) (List.mem_cons_self ..)
      have e0 : nx1 p.c (q, z) = (q', z') := by unfold nx1; rw [e]
      obtain ⟨g1, g2, g3⟩ := oneN_ok e b1 b2.1 []
      refine ⟨f, false, _, h2, ⟨q', z', by simp [e0], g2, ⟨g3, (oneN_suf e).trans b2.2⟩, fun Y T hY => ?_⟩, ?_⟩
      · by_cases h1c : p.c = 1
        · cases z with
          | nil => rw [h1c] at e; cases e
          | cons a z =>
            have ez : z' = z := by rw [h1c] at e; cases e; rfl
            subst ez
            have hb := b3 _ T (hB.mv a z' Y T b2.2 hY)
            have e2 : oneN p.c q [a] = some (q', [], f) := by rw [h1c] at e ⊢; cases e; rfl
            exact (nx1_run (r := (q, [a])) (S := Y) hp e2 b1 (fun x hx => b2.1 x (by rw [List.mem_singleton.1 hx]; exact List.mem_cons_self ..)) hb).2.2.2.1
        · have e' : z' = z ∧ oneN p.c q [] = some (q', [], f) := by
            generalize p.c = c at e h1c
            match c, h1c with
            | 0, _ => cases q <;> (cases e; exact ⟨rfl, rfl⟩)
            | 2, _ => rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> (cases e; exact ⟨rfl, rfl⟩)
            | 3, _ => cases q <;> (cases e; exact ⟨rfl, rfl⟩)
            | n+4, _ => cases e; exact ⟨rfl, rfl⟩
          obtain ⟨rfl, e'⟩ := e'
          exact (nx1_run (r := (q, [])) (S := Y) hp e' b1 (fun _ h => nomatch h) (b3 Y T hY)).2.2.2.1
      · exact ⟨_, _, by show one p.c (q.map val) _ = ((nx1 p.c (q, z)).1.map val, _, f); rw [e0]; exact g1⟩
    have h : (bif' (Nat.beq p.c 1) (List.rec (stA p.c (List.map (fun t => (q, t)) (X.map fun x => x ++ tl)) fun f rs' => k f true rs') (fun _ _ _ => stA p.c [(q, z)] fun f rs' => k f false rs') z : Bool) (stA p.c [(q, z)] fun f rs' => k f false rs')) = true := h
    cases e : Nat.beq p.c 1 with
    | false => rw [e] at h; exact single h
    | true =>
      rw [e] at h
      cases z with
      | cons a z => exact single h
      | nil =>
        have h : stA p.c (List.map (fun t => (q, t)) (X.map fun x => x ++ tl)) (fun f rs' => k f true rs') = true := h
        rw [List.map_map] at h
        obtain ⟨f, rs', h1, h2, h3⟩ := many (φ := (fun t => (q, t)) ∘ fun x => x ++ tl) (fun x hx => by
          obtain ⟨T, t0, t2⟩ := hB.ok x hx
          have t1 := b3 _ T t0
          refine ⟨b1, (F.ch x (hB.z x hx)).app hB.ch, T, ?_, t2⟩
          have : txt x ++ F.R = txt (x ++ tl) ++ R' := by rw [hB.r]; simp [txt]
          show At G V p (q.map val) (txt (x ++ tl) ++ R') T
          rw [← this]; exact t1) h
        refine ⟨f, true, rs', h1, h2, ?_⟩
        cases X with
        | nil => exact absurd rfl hB.ne
        | cons x X => exact h3

theorem ky8 (p : Ps) : Nat.div (ky p) 8 = p.c := by
  obtain ⟨c, v, s, d⟩ := p
  cases v <;> cases s <;> cases d <;> show (8 * c + _) / 8 = c <;> simp <;> omega

/-- 표 E 에 적힌 길은 모두 실제로 있는 길이다 -/
def EOk (G : Tile g) (V : View2) (E : List (Nat × Nat)) : Prop := ∀ a ∈ E, ∃ p f p', p.c < 5 ∧ a = (ekey (ky p) f, ky p') ∧ G.Clr V p f p'
theorem ekey_inj {k k' f f'} (h : ekey k f = ekey k' f') : k = k' ∧ f = f' := by
  have e : ∀ k (f : Bool), ekey k f = 2 * k + f.toNat := fun k f => by cases f <;> rfl
  rw [e, e] at h
  cases f <;> cases f' <;> simp at h ⊢ <;> omega
theorem look_ok {e E n k} (h : look e E n k = true) : n = true ∨ ∃ b, (e, b) ∈ E ∧ k b = true := by
  unfold look at h; induction E with
  | nil => exact .inl h
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    have h : (bif' (Nat.beq a e) (k b) (List.rec n (fun p _ ih => Prod.rec (fun a b => bif' (Nat.beq a e) (k b) ih) p) E : Bool)) = true := h
    cases e1 : Nat.beq a e with
    | true => rw [e1] at h; rw [Nat.eq_of_beq_eq_true e1]; exact .inr ⟨b, List.mem_cons_self .., h⟩
    | false =>
      rw [e1] at h
      rcases ih h with h | ⟨b, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨b, List.mem_cons_of_mem _ h1, h2⟩
theorem EOk.get {G : Tile g} {V E p f b} (h : EOk G V E) (hm : (ekey (ky p) f, b) ∈ E) : ∃ p', b = ky p' ∧ G.Clr V p f p' := by
  obtain ⟨p1, f1, p', _, e, h2⟩ := h _ hm
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e3, rfl⟩ := ekey_inj e1
  rw [ky_inj e3]; exact ⟨p', e2, h2⟩

/-- 지나온 자리들 tr 를 거쳐 지금 p 에 큐 Q 로 있다 -/
inductive Tc (G : Tile g) (V : View2) : List TE → Ps → List Nat → Prop
  | nil {p q} : Tc G V [] p q
  | cons {tr p q f p' q' I I'} : Tc G V tr p q → p.c < 5 → one p.c (q.map val) I = (q'.map val, I', f) → G.Clr V p f p' → Tc G V ((ky p, f, q) :: tr) p' q'

theorem hdq_ne {G : Tile g} {V p f dig rs} (hB : Lb F Ok z0 X tl R') (h : Alv F Ok X R' z0 (Af G V p f) dig rs) : ∃ q z t, rs = (q, z) :: t := by
  cases dig with
  | false => obtain ⟨q, z, e, _⟩ := h; exact ⟨q, z, [], e⟩
  | true =>
    obtain ⟨φ, e, _⟩ := h
    cases X with
    | nil => exact absurd rfl hB.ne
    | cons x X => exact ⟨(φ x).1, (φ x).2, _, e⟩

/-- **아는 길 따라가기** -/
theorem kn_ok {G : Tile g} {V E br em en} (hB : Lb F Ok z0 X tl R') (hE : EOk G V E)
    (hbr : ∀ p f dig rs, p.c < 5 → Alv F Ok X R' z0 (Af G V p f) dig rs → hdq rs ≠ [] → br (ky p) f dig rs = true → False)
    (hem : ∀ p f dig rs, p.c < 5 → Alv F Ok X R' z0 (Af G V p f) dig rs → hdq rs = [] → em dig rs = true → False)
    (hen : ∀ p dig rs tr, p.c < 5 → Alv F Ok X R' z0 (At G V p) dig rs → Tc G V tr p (hdq rs) → en (ky p) dig rs tr = true → False) :
    ∀ n {p dig rs tr}, p.c < 5 → Alv F Ok X R' z0 (At G V p) dig rs → Tc G V tr p (hdq rs) → kn (X.map fun x => x ++ tl) E br em en n (ky p) dig rs tr = true → False := by
  intro n; induction n with
  | zero => intro p dig rs tr hp ha ht h; exact hen p dig rs tr hp ha ht h
  | succ n ih =>
    intro p dig rs tr hp ha ht h
    have h : stS (X.map fun x => x ++ tl) (Nat.div (ky p) 8) dig rs (kn1 E br em (kn (X.map fun x => x ++ tl) E br em en n) (ky p) rs tr) = true := h
    rw [ky8] at h
    obtain ⟨f, dig', rs', h1, h2, I, I', h3⟩ := stS_ok hB hp ha h
    obtain ⟨q, z, t, rfl⟩ := hdq_ne hB h2
    cases q with
    | nil => exact hem p f dig' _ hp h2 rfl h1
    | cons a q =>
      have h1 : look (ekey (ky p) f) E (br (ky p) f dig' ((a :: q, z) :: t)) (fun key' => kn (X.map fun x => x ++ tl) E br em en n key' dig' ((a :: q, z) :: t) ((ky p, f, hdq rs) :: tr)) = true := h1
      rcases look_ok h1 with h1 | ⟨b, h4, h5⟩
      · exact hbr p f dig' _ hp h2 (by simp [hdq]) h1
      · obtain ⟨p', rfl, hc⟩ := hE.get h4
        exact ih hc.2.1 (h2.mono fun Q I T => by rintro ⟨n, hn⟩; obtain ⟨m, _, hm⟩ := hc.2.2 _ _ _ _ hn; exact ⟨m, hm⟩) (.cons ht hp h3 hc) h5

theorem eqL_ok : ∀ {a b}, eqL a b = true → a = b := by
  intro a; induction a with
  | nil => intro b h; cases b with | nil => rfl | cons _ _ => cases h
  | cons x a ih => intro b h; cases b with
    | nil => cases h
    | cons y b => have h := bif_and h; rw [Nat.eq_of_beq_eq_true h.1, ih h.2]
theorem eqR_ok {r r'} (h : eqR r r' = true) : r = r' := by have h := bif_and h; exact Prod.ext (eqL_ok h.1) (eqL_ok h.2)
/-- **두 입력의 상태가 같으면 모순이다.** -/
theorem lst2_ok {S : Sem} (hS : ∃ k, ∀ Q I T, S Q I T → ∃ n, veval wrap64 g n k 21 Q I = some T) (hB : Lb F Ok z0 X tl R') {rs} (h : Alv F Ok X R' z0 S true rs) (hl : lst2 rs = true) : False := by
  obtain ⟨k, hS⟩ := hS
  obtain ⟨φ, rfl, b⟩ := h
  have two : ∀ x y, x ∈ X → y ∈ X → x ≠ y → φ x = φ y → False := fun x y hx hy hne e => by
    obtain ⟨_, _, T, t1, t2⟩ := b x hx
    obtain ⟨_, _, T', t1', t2'⟩ := b y hy
    rw [e] at t1
    obtain ⟨n, t1⟩ := hS _ _ _ t1
    obtain ⟨n', t1'⟩ := hS _ _ _ t1'
    have := veval_det _ _ _ _ _ _ _ _ t1 t1'
    subst this
    exact F.dif x y T (hB.z x hx) (hB.z y hy) hne t2 t2'
  have key : ∀ l : List (List Nat), (∀ x ∈ l, x ∈ X) → l.Nodup → lst2 (l.map φ) = true → False := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons x l ih =>
      intro h1 h2 h
      have h : (bif' (List.rec false (fun r' _ ih => bif' (eqR (φ x) r') true ih) (l.map φ) : Bool) true (lst2 (l.map φ))) = true := h
      have hn := List.nodup_cons.1 h2
      have any : ∀ m : List (List Nat), (List.rec false (fun r' _ ih => bif' (eqR (φ x) r') true ih) (m.map φ) : Bool) = true → ∃ y ∈ m, φ x = φ y := by
        intro m; induction m with
        | nil => intro h; cases h
        | cons y m im =>
          intro h
          have h : (bif' (eqR (φ x) (φ y)) true (List.rec false (fun r' _ ih => bif' (eqR (φ x) r') true ih) (m.map φ) : Bool)) = true := h
          cases e : eqR (φ x) (φ y) with
          | true => exact ⟨y, List.mem_cons_self .., eqR_ok e⟩
          | false => rw [e] at h; obtain ⟨y, h1, h2⟩ := im h; exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩
      cases e : (List.rec false (fun r' _ ih => bif' (eqR (φ x) r') true ih) (l.map φ) : Bool) with
      | true =>
        obtain ⟨y, h3, h4⟩ := any l e
        exact two x y (h1 x (List.mem_cons_self ..)) (h1 y (List.mem_cons_of_mem _ h3)) (fun e => hn.1 (e ▸ h3)) h4
      | false => rw [e] at h; exact ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) hn.2 h
  exact key X (fun _ h => h) hB.nd hl

end
end Aheui
#print axioms Aheui.kn_ok
#print axioms Aheui.lst2_ok
