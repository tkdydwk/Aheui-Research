import Table
import Rail
/-! # ㅃ 타 ㅃ 규칙
  정해진 모음 칸 c 에서 앞으로 떠나 ㅃ, 타, ㅃ 를 차례로 만나고 다음 글자 t 로 간다고 하자. 같은 줄에서 그렇게 가는 두 칸 c, c' 이 저마다 자기가 아닌 t, t' 로 갔다면 t = t' 이다.
  한 칸 걸음이면 늘 자기에게 돌아오고, 두 칸 걸음이면 어느 칸에서 떠나든 한 모양이므로 모든 모양에서 확인하면 된다. -/
namespace Aheui

/-- c 에서 d 쪽으로 떠나 ㅃ 타 ㅃ 를 지나 t 로 간다 -/
def Shape.Dad (S : Shape) (con w : Bool) (b : Nat → Bool) (d : Bool) (c t : Nat) : Prop :=
  ∃ d1 d2 d3 d4, S.mv con w d c = some (3, d1) ∧ S.mv con w (d1 ^^ b 3) 3 = some (2, d2) ∧ S.mv con w (d2 ^^ b 2) 2 = some (3, d3) ∧ S.mv con w (d3 ^^ b 3) 3 = some (t, d4)

/-! ### 유한한 확인 -/

/-- 첫 ㅃ 에 d 쪽으로 온 뒤 타 ㅃ 를 마치고 가는 칸 -/
def Shape.dad3 (S : Shape) (con w b2 b3 d : Bool) : Option Nat :=
  match S.mv con w (d ^^ b3) 3 with
  | some (2, d) => match S.mv con w (d ^^ b2) 2 with
    | some (3, d) => (S.mv con w (d ^^ b3) 3).map Prod.fst
    | _ => none
  | _ => none

theorem dad3_of {S : Shape} {con w b d c t} (h : S.Dad con w b d c t) : ∃ d1, S.mv con w d c = some (3, d1) ∧ S.dad3 con w (b 2) (b 3) d1 = some t := by
  obtain ⟨d1, d2, d3, d4, h1, h2, h3, h4⟩ := h
  refine ⟨d1, h1, ?_⟩
  unfold Shape.dad3; rw [h2]; simp only; rw [h3]; simp only; rw [h4]; rfl

def bools (P : Bool → Bool) : Bool := P false && P true
theorem bools_ok {P} (h : bools P = true) (b : Bool) : P b = true := by
  unfold bools at h; rw [Bool.and_eq_true] at h; cases b; exact h.1; exact h.2

/-- 두 쪽에서 온 결과가 다르면 둘 가운데 하나는 자기에게 돌아온 것이다 -/
def dadOk (S : Shape) : Bool :=
  !(S.E ++ S.O).contains 2 || bools fun con => bools fun w => bools fun b2 => bools fun b3 =>
    match S.dad3 con w b2 b3 false with
    | none => true
    | some t => match S.dad3 con w b2 b3 true with
      | none => true
      | some t' => t == t' || [0, 1, 4].all fun c => (con && c == 4) || t == c || [0, 1, 4].all fun c' => (con && c' == 4) || c == c' || t' == c' ||
          bools fun d => bools fun d' => !(S.mv con w d c == some (3, false) && S.mv con w d' c' == some (3, true))

/-- 한 칸 걸음의 모양에서는 자기에게 돌아온다 -/
def selfOk (S : Shape) : Bool :=
  !(S.O.isEmpty && S.pf && S.pb) || bools fun con => bools fun w => bools fun b2 => bools fun b3 => bools fun d => [0, 1, 4].all fun c => (con && c == 4) || !S.E.contains c ||
    match S.mv con w d c with
    | some (3, d) => (match S.dad3 con w b2 b3 d with | some t => t == c | none => true)
    | _ => true

theorem dad_all : allShapes 3 dadOk = true := by decide +kernel
theorem self_all : allShapes 3 selfOk = true := by decide +kernel

theorem cell3 {c : Nat} (h : c < 5) (h2 : c ≠ 2) (h3 : c ≠ 3) : c ∈ [0, 1, 4] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem self_ok {S : Shape} (hS : S.Ok) (hO : S.O = []) (hf : S.pf = true) (hb : S.pb = true) {con w b d c t} (hc : c ∈ [0, 1, 4]) (hE : c ∈ S.E) (h4 : con = true → c ≠ 4)
    (h : S.Dad con w b d c t) : t = c := by
  obtain ⟨d1, h1, h2⟩ := dad3_of h
  have h3 : 3 ∈ S.E := by have := hop_mem h1; rw [hO, List.append_nil] at this; exact this
  have k := all_shapes self_all hS h3
  unfold selfOk at k
  rw [hO, hf, hb] at k
  simp only [List.isEmpty_nil, Bool.true_and, Bool.not_true, Bool.false_or] at k
  have k := List.all_eq_true.1 (bools_ok (bools_ok (bools_ok (bools_ok (bools_ok k con) w) (b 2)) (b 3)) d) c hc
  rw [h1, show S.E.contains c = true by simpa using hE] at k; simp only [h2] at k
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at k
  rcases k with (⟨k1, k2⟩ | k) | k
  · exact absurd (beq_iff_eq.1 k2) (h4 k1)
  · cases k
  · exact beq_iff_eq.1 k

theorem two_ok {S : Shape} (hS : S.Ok) (h3 : 3 ∈ S.E) {con w b d d' c c' t t'} (hc : c ∈ [0, 1, 4]) (hc' : c' ∈ [0, 1, 4]) (h4 : con = true → c ≠ 4 ∧ c' ≠ 4) (hne : c ≠ c')
    (h : S.Dad con w b d c t) (h' : S.Dad con w b d' c' t') (ht : t ≠ c) (ht' : t' ≠ c') : t = t' := by
  have main : ∀ {d d' c c' t t'}, c ∈ [0, 1, 4] → c' ∈ [0, 1, 4] → (con = true → c ≠ 4 ∧ c' ≠ 4) → c ≠ c' → t ≠ c → t' ≠ c' → 2 ∈ S.E ++ S.O →
      S.mv con w d c = some (3, false) → S.mv con w d' c' = some (3, true) → S.dad3 con w (b 2) (b 3) false = some t → S.dad3 con w (b 2) (b 3) true = some t' → t = t' := by
    intro d d' c c' t t' hc hc' h4 hne ht ht' h2 m1 m2 e1 e2
    have k := all_shapes dad_all hS h3
    unfold dadOk at k
    rw [show (S.E ++ S.O).contains 2 = true by simpa using h2] at k
    rw [Bool.not_true, Bool.false_or] at k
    have k := bools_ok (bools_ok (bools_ok (bools_ok k con) w) (b 2)) (b 3)
    simp only [e1, e2] at k
    rw [Bool.or_eq_true] at k
    rcases k with k | k
    · exact beq_iff_eq.1 k
    · exfalso
      have k := List.all_eq_true.1 k c hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at k
      rcases k with (⟨k1, k2⟩ | k) | k
      · exact (h4 k1).1 k2
      · exact ht k
      · have k := List.all_eq_true.1 k c' hc'
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at k
        rcases k with ((⟨k1, k2⟩ | k) | k) | k
        · exact (h4 k1).2 k2
        · exact hne k
        · exact ht' k
        · have k := bools_ok (bools_ok k d) d'
          rw [m1, m2] at k; exact absurd k (by decide)
  have h2 : 2 ∈ S.E ++ S.O := by obtain ⟨_, _, _, _, _, e, _⟩ := h; exact hop_mem e
  obtain ⟨d1, m1, e1⟩ := dad3_of h
  obtain ⟨d2, m2, e2⟩ := dad3_of h'
  cases d1 <;> cases d2
  · rw [e1] at e2; exact Option.some.inj e2
  · exact main hc hc' h4 hne ht ht' h2 m1 m2 e1 e2
  · exact (main hc' hc (fun h => ⟨(h4 h).2, (h4 h).1⟩) hne.symm ht' ht h2 m2 m1 e2 e1).symm
  · rw [e1] at e2; exact Option.some.inj e2

/-! ### 같은 줄의 두 비행은 한 모양을 쓴다 -/

/-- S' 은 S 를 r 만큼 뒤집어 본 것이다 -/
def SameWay (S S' : Shape) (r : Bool) : Prop := ∀ f x, S'.nxt f x = S.nxt (f ^^ r) x

theorem same_hop {S S' : Shape} {r con w} (h : SameWay S S' r) : ∀ n d x, S'.hop con w n d x = (S.hop con w n (d ^^ r) x).map fun p => (p.1, p.2 ^^ r) := by
  intro n; induction n with
  | zero => intro d x; rfl
  | succ n ih =>
    intro d x
    unfold Shape.hop
    rw [h d x]
    cases S.nxt (d ^^ r) x with
    | none => rfl
    | some t =>
      simp only
      cases con && Nat.beq t 4 with
      | true => rw [cond_true, cond_true, ih]; congr 2; cases d <;> cases w <;> cases r <;> rfl
      | false => rw [cond_false, cond_false]; cases d <;> cases r <;> rfl

theorem same_dad {S S' : Shape} {r con w b d c t} (h : SameWay S S' r) (hd : S'.Dad con w b d c t) : S.Dad con w b (d ^^ r) c t := by
  have key : ∀ {d x y e}, S'.mv con w d x = some (y, e) → S.mv con w (d ^^ r) x = some (y, e ^^ r) := by
    intro d x y e he
    unfold Shape.mv at he ⊢
    rw [same_hop h] at he
    cases g : S.hop con w 3 (d ^^ r) x with
    | none => rw [g] at he; cases he
    | some p =>
      rw [g] at he
      obtain ⟨p1, p2⟩ := p
      have he := Option.some.inj he
      have h1 : p1 = y := congrArg Prod.fst he
      have h2 : (p2 ^^ r) = e := congrArg Prod.snd he
      subst h1; subst h2; cases p2 <;> cases r <;> rfl
  have sw : ∀ a b' : Bool, ((a ^^ b') ^^ r) = ((a ^^ r) ^^ b') := by intro a b'; cases a <;> cases b' <;> cases r <;> rfl
  obtain ⟨d1, d2, d3, d4, h1, h2, h3, h4⟩ := hd
  have h2 := key h2; have h3 := key h3; have h4 := key h4
  rw [sw] at h2 h3 h4
  exact ⟨_, _, _, _, key h1, h2, h3, h4⟩

/-- 두 목록의 이름을 바꾼 모양 -/
def Shape.swap (S : Shape) : Shape := ⟨S.O, S.E, !S.pf, !S.pb⟩
theorem aft_out {x : Nat} : ∀ {l : List Nat}, x ∉ l → aft x l = none := fun {l} h => ((aftK_eq x l).2 h).2
theorem swap_nxt {S : Shape} (hS : S.Ok) : SameWay S S.swap false := by
  intro f x
  have dj : ∀ {x}, x ∈ S.E → x ∈ S.O → False := fun h1 h2 => (List.nodup_append.1 hS.nd).2.2 _ h1 _ h2 rfl
  have key : ∀ (E O : List Nat) (p : Bool), (x ∈ E → x ∈ O → False) →
      (if x ∈ O then (aft x O).or (if (!p) = true then O.head? else E.head?) else (aft x E).or (if (!p) = true then O.head? else E.head?)) =
      (if x ∈ E then (aft x E).or (if p = true then E.head? else O.head?) else (aft x O).or (if p = true then E.head? else O.head?)) := by
    intro E O p dj
    by_cases h1 : x ∈ E <;> by_cases h2 : x ∈ O
    · exact (dj h1 h2).elim
    · rw [if_neg h2, if_pos h1]; cases p <;> rfl
    · rw [if_pos h2, if_neg h1]; cases p <;> rfl
    · rw [if_neg h2, if_neg h1, aft_out h1, aft_out h2]; cases p <;> rfl
  cases f with
  | true => exact key S.E S.O S.pf dj
  | false => exact key S.E.reverse S.O.reverse S.pb fun h1 h2 => dj (List.mem_reverse.1 h1) (List.mem_reverse.1 h2)

theorem Shape.Ok.swap {S : Shape} (h : S.Ok) : S.swap.Ok := by
  refine ⟨?_, fun x hx => h.lt x (by have := List.mem_append.1 hx; exact List.mem_append.2 this.symm)⟩
  have := List.nodup_append.1 h.nd
  exact List.nodup_append.2 ⟨this.2.1, this.1, fun a ha b hb e => this.2.2 b hb a ha e.symm⟩

theorem same_refl (S : Shape) : SameWay S S false := fun f x => by cases f <;> rfl

/-- 모양에 있는 번호는 줄 위의 번호 그대로이다 -/
theorem Rail.shape_perm (J : Rail) (s x) : ((J.shape s x).E ++ (J.shape s x).O).Perm (J.l.map Prod.fst) := by
  unfold Rail.shape
  cases s with
  | false => simp
  | true =>
    simp only [if_true]
    rw [← List.map_append]
    exact (List.filter_append_perm (fun a : Nat × Bool => a.2 == parOf x J.l) J.l).map _
theorem Rail.Ok.shape {J : Rail} (h : J.Ok) (s x) : (J.shape s x).Ok :=
  ⟨(J.shape_perm s x).nodup_iff.2 h.nd, fun y hy => h.lt y ((J.shape_perm s x).mem_iff.1 hy)⟩
/-- 떠난 칸은 `E` 에 있다 -/
theorem Rail.Ok.self {J : Rail} (h : J.Ok) (s) {x} (hx : x ∈ J.l.map Prod.fst) : x ∈ (J.shape s x).E := by
  unfold Rail.shape
  cases s with
  | false => exact hx
  | true =>
    obtain ⟨⟨y, b⟩, h1, h2⟩ := List.mem_map.1 hx
    have h2 : y = x := h2
    subst h2
    exact List.mem_map.2 ⟨(y, b), List.mem_filter.2 ⟨h1, by rw [parOf_mem h.nd h1]; simp⟩, rfl⟩
/-- 어느 칸에서 떠나든 한 모양이다 -/
theorem Rail.Ok.way {J : Rail} (h : J.Ok) (s x y) : SameWay (J.shape s x) (J.shape s y) false := by
  cases s with
  | false => exact same_refl _
  | true =>
    by_cases e : parOf y J.l = parOf x J.l
    · have : J.shape true y = J.shape true x := by unfold Rail.shape; rw [e]
      rw [this]; exact same_refl _
    · have : J.shape true y = (J.shape true x).swap := by
        have e : parOf y J.l = !parOf x J.l := by revert e; cases parOf y J.l <;> cases parOf x J.l <;> simp
        have k : ∀ b : Bool, (b == !parOf x J.l) = !(b == parOf x J.l) := by intro b; cases b <;> cases parOf x J.l <;> rfl
        unfold Rail.shape Shape.swap
        simp only [if_true, e, k, Bool.not_not]
      rw [this]; exact swap_nxt (h.shape true x)

/-- 칸 x 에서 걸음 s 로 떠날 때, u 쪽을 앞으로 본 모양 -/
def Rail.face (J : Rail) (s u : Bool) (x : Nat) : Shape := if u then J.shape s x else (J.shape s x).flip
theorem Rail.face_nxt (J : Rail) (s u x f y) : (J.face s u x).nxt f y = (J.shape s x).nxt (f == u) y := by
  unfold Rail.face
  cases u with
  | true => cases f <;> rfl
  | false => simp only [Bool.false_eq_true, if_false]; rw [flip_nxt]; cases f <;> rfl
theorem Rail.Ok.face {J : Rail} (h : J.Ok) (s u x) : (J.face s u x).Ok := by unfold Rail.face; split; exact h.shape s x; exact (h.shape s x).flip
theorem Rail.face_mem (J : Rail) (s u x) {y} : y ∈ (J.face s u x).E ++ (J.face s u x).O ↔ y ∈ J.l.map Prod.fst := by
  rw [← (J.shape_perm s x).mem_iff]; unfold Rail.face; split <;> simp [Shape.flip]

/-- **ㅃ 타 ㅃ 규칙.** 같은 줄 위에서 서로 다른 칸 c, c' 을 떠난 두 비행이 모두 ㅃ 타 ㅃ 를 지나 자기가 아닌 칸으로 가면 같은 칸으로 간다. -/
theorem rail_dad {J : Rail} (hJ : J.Ok) {s s' u u' con w b c c' t t'} (hc : c ∈ [0, 1, 4]) (hc' : c' ∈ [0, 1, 4]) (h4 : con = true → c ≠ 4 ∧ c' ≠ 4) (hne : c ≠ c')
    (hE : c ∈ J.l.map Prod.fst) (hE' : c' ∈ J.l.map Prod.fst) (h : (J.face s u c).Dad con w b true c t) (h' : (J.face s' u' c').Dad con w b true c' t') (ht : t ≠ c) (ht' : t' ≠ c') : t = t' := by
  -- 보는 방향을 없앤다
  have un : ∀ {s u c t}, (J.face s u c).Dad con w b true c t → ∃ d, (J.shape s c).Dad con w b d c t := fun {s u c t} h =>
    ⟨_, same_dad (r := !u) (fun f x => by rw [J.face_nxt]; cases f <;> cases u <;> rfl) h⟩
  -- 한 칸 걸음이면 자기에게 돌아온다
  have one : ∀ {d c t}, c ∈ [0, 1, 4] → c ∈ J.l.map Prod.fst → (con = true → c ≠ 4) → (J.shape false c).Dad con w b d c t → t = c :=
    fun hc hE h4 h => self_ok (hJ.shape false _) rfl rfl rfl hc (hJ.self false hE) h4 h
  obtain ⟨d, h⟩ := un h
  obtain ⟨d', h'⟩ := un h'
  cases s with
  | false => exact absurd (one hc hE (fun h => (h4 h).1) h) ht
  | true =>
  cases s' with
  | false => exact absurd (one hc' hE' (fun h => (h4 h).2) h') ht'
  | true =>
  have h3 : 3 ∈ J.l.map Prod.fst := by obtain ⟨_, _, _, _, e, _⟩ := h; exact (J.shape_perm _ _).mem_iff.1 (hop_mem e)
  exact two_ok (hJ.shape true 3) (hJ.self true h3) hc hc' h4 hne (same_dad (hJ.way true 3 c) h) (same_dad (hJ.way true 3 c') h') ht ht'

end Aheui
#print axioms Aheui.rail_dad
