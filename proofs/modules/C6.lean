import C5
/-!
  # 같은 흐름도를 구현하는 코드의 길이 하한 (1) — 유한 탐색
  커널이 직접 계산할 수 있도록 상태를 자연수 하나에 담는다.
-/
namespace Aheui

/-- A 를 b 진법으로 쓸 때 p 번째 자리 -/
def dig (b A p : Nat) : Nat := Nat.mod (Nat.div A (Nat.pow b p)) b

theorem dig_eq (b A p : Nat) : dig b A p = A / b ^ p % b := rfl

/-- 비어 있는(0) 자리에 v 를 쓰면 그 자리만 바뀐다. -/
theorem dig_add {b A p v : Nat} (hb : 0 < b) (h0 : dig b A p = 0) (hv : v < b) (q : Nat) :
    dig b (A + v * b ^ p) q = if q = p then v else dig b A q := by
  simp only [dig_eq] at *
  have hp : 0 < b ^ p := Nat.pow_pos hb
  have hq : 0 < b ^ q := Nat.pow_pos hb
  rcases Nat.lt_trichotomy q p with h | h | h
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, p = q + 1 + k := ⟨p - q - 1, by omega⟩
    have e : v * b ^ (q + 1 + k) = b ^ q * (b * (v * b ^ k)) := by
      rw [Nat.pow_add, Nat.pow_succ]
      ac_rfl
    rw [e, Nat.add_mul_div_left _ _ hq, Nat.add_mul_mod_self_left]
  · subst h
    rw [if_pos rfl, Nat.add_mul_div_right _ _ hq, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv]
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, q = p + 1 + k := ⟨q - p - 1, by omega⟩
    have e : b ^ (p + 1 + k) = b ^ p * b * b ^ k := by rw [Nat.pow_add, Nat.pow_succ]
    rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ hp]
    have hm : A / b ^ p = b * (A / b ^ p / b) := by
      have := Nat.div_add_mod (A / b ^ p) b; omega
    have : (A / b ^ p + v) / b = A / b ^ p / b := by
      rw [hm, Nat.mul_add_div hb, Nat.div_eq_of_lt hv, Nat.add_zero, Nat.mul_div_cancel_left _ hb]
    rw [this]

def anyN : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n+1, f => match f n with | true => true | false => anyN n f

theorem anyN_true {f : Nat → Bool} : ∀ {n k}, k < n → f k = true → anyN n f = true := by
  intro n
  induction n with
  | zero => intro k h; exact absurd h (by omega)
  | succ n ih =>
    intro k h hk
    unfold anyN
    split
    · rfl
    · rename_i hf
      by_cases e : k = n
      · subst e; rw [hk] at hf; cases hf
      · exact ih (by omega) hk

/-- 노드 p 를 z 번 글자에 놓는다. A 의 p 번째 자리(32진)는 (놓인 자리)+1, U 는 쓰인 자리 표시. -/
def putK (A U p z : Nat) (k : Nat → Nat → Bool) : Bool :=
  match dig 32 A p with
  | 0 => match dig 2 U z with
    | 0 => k (Nat.add A (Nat.mul (Nat.succ z) (Nat.pow 32 p))) (Nat.add U (Nat.mul 1 (Nat.pow 2 z)))
    | _+1 => false
  | v+1 => match Nat.beq v z with
    | true => k A U
    | false => false

/-- z 번 글자에서 방향 k 로 나가면 닿는 글자 (31 = 모름) -/
def look (T z k : Nat) : Nat := dig 32 T (Nat.add (Nat.mul 8 z) k)

/-- s = 0 이면 쓰이지 않는 갈래, 아니면 다음 노드 s - 1. E = 남는 글자(없으면 30). -/
def edgeK (T E A U z k s : Nat) (cont : Nat → Nat → Bool) : Bool :=
  match s with
  | 0 => cont A U
  | s+1 =>
    match Nat.beq (look T z k) E with
    | true => cont A U
    | false => match Nat.beq (look T z k) 31 with
      | true => cont A U
      | false => putK A U s (look T z k) cont

def flip4 (k : Nat) : Nat := Nat.mod (Nat.add k 4) 8

def goN (T E n : Nat) : List (Nat × Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (p, s1, s2) :: o, A, U =>
    match dig 32 A p with
    | 0 => anyN n (fun z => putK A U p z (fun A0 U0 =>
        anyN 8 (fun k => edgeK T E A0 U0 z k s1 (fun A1 U1 =>
          edgeK T E A1 U1 z (flip4 k) s2 (fun A2 U2 => goN T E n o A2 U2)))))
    | z+1 =>
        anyN 8 (fun k => edgeK T E A U z k s1 (fun A1 U1 =>
          edgeK T E A1 U1 z (flip4 k) s2 (fun A2 U2 => goN T E n o A2 U2)))

/-! ## 탐색의 완전성: 배치가 있으면 반드시 찾는다 -/

structure SolN (T E n : Nat) (P D : Nat → Nat) (o : List (Nat × Nat × Nat)) : Prop where
  pos : ∀ p, p < 23 → P p < n
  inj : ∀ p q, p < 23 → q < 23 → P p = P q → p = q
  dir : ∀ p, p < 23 → D p < 8
  rng : ∀ x ∈ o, x.1 < 23 ∧ x.2.1 ≤ 23 ∧ x.2.2 ≤ 23
  fwd : ∀ x ∈ o, ∀ s, x.2.1 = s + 1 → look T (P x.1) (D x.1) = E ∨ look T (P x.1) (D x.1) = 31 ∨ look T (P x.1) (D x.1) = P s
  bwd : ∀ x ∈ o, ∀ s, x.2.2 = s + 1 → look T (P x.1) (flip4 (D x.1)) = E ∨ look T (P x.1) (flip4 (D x.1)) = 31 ∨
    look T (P x.1) (flip4 (D x.1)) = P s

structure AgreeN (P : Nat → Nat) (E A U : Nat) : Prop where
  val : ∀ p, p < 23 → dig 32 A p = 0 ∨ dig 32 A p = P p + 1
  use : ∀ z, dig 2 U z = 0 ∨ z = E ∨ ∃ p, p < 23 ∧ P p = z ∧ dig 32 A p = P p + 1

theorem putK_ok {P : Nat → Nat} {n E} (hn : n ≤ 30) (hpos : ∀ p, p < 23 → P p < n) (hE : ∀ p, p < 23 → P p ≠ E)
    (hinj : ∀ p q, p < 23 → q < 23 → P p = P q → p = q) {A U p : Nat} (hp : p < 23) (h : AgreeN P E A U)
    {k : Nat → Nat → Bool} (hk : ∀ A' U', AgreeN P E A' U' → dig 32 A' p = P p + 1 → k A' U' = true) :
    putK A U p (P p) k = true := by
  have hP := hpos p hp
  unfold putK
  split
  · rename_i h0
    split
    · rename_i hu
      have key : ∀ q, dig 32 (A + (P p + 1) * 32 ^ p) q = if q = p then P p + 1 else dig 32 A q :=
        dig_add (by omega) h0 (by omega)
      have keyU : ∀ z, dig 2 (U + 1 * 2 ^ (P p)) z = if z = P p then 1 else dig 2 U z :=
        dig_add (by omega) hu (by omega)
      refine hk (A + (P p + 1) * 32 ^ p) (U + 1 * 2 ^ (P p)) ⟨?_, ?_⟩ ?_
      · intro q hq
        rw [key]
        by_cases e : q = p
        · subst e; rw [if_pos rfl]; exact .inr rfl
        · rw [if_neg e]; exact h.val q hq
      · intro z
        rw [keyU]
        by_cases e : z = P p
        · right; right; exact ⟨p, hp, e.symm, by rw [key, if_pos rfl]⟩
        · rw [if_neg e]
          rcases h.use z with h1 | h1 | ⟨q, h1, h2, h3⟩
          · exact .inl h1
          · exact .inr (.inl h1)
          · right; right
            refine ⟨q, h1, h2, ?_⟩
            have : q ≠ p := by intro e'; subst e'; exact e h2.symm
            rw [key, if_neg this]; exact h3
      · rw [key, if_pos rfl]
    · rename_i hu
      rcases h.use (P p) with h1 | h1 | ⟨q, h1, h2, h3⟩
      · rw [h1] at hu; cases hu
      · exact absurd h1 (hE p hp)
      · have := hinj q p h1 hp h2; subst this; rw [h0] at h3; cases h3
  · rename_i v hv
    have h1 : v = P p := by rcases h.val p hp with e | e <;> rw [hv] at e <;> omega
    have h2 : Nat.beq v (P p) = true := by rw [h1]; exact Nat.beq_refl _
    rw [h2]
    exact hk A U h (by rw [hv, h1])

theorem edgeK_ok {T E n : Nat} {P : Nat → Nat} (hn : n ≤ 30) (hpos : ∀ p, p < 23 → P p < n) (hE : ∀ p, p < 23 → P p ≠ E)
    (hinj : ∀ p q, p < 23 → q < 23 → P p = P q → p = q) {A U z k s : Nat} (hs : s ≤ 23) (h : AgreeN P E A U)
    (hl : ∀ s', s = s' + 1 → look T z k = E ∨ look T z k = 31 ∨ look T z k = P s')
    {cont : Nat → Nat → Bool} (hk : ∀ A' U', AgreeN P E A' U' → cont A' U' = true) :
    edgeK T E A U z k s cont = true := by
  unfold edgeK
  split
  · exact hk A U h
  · rename_i s'
    split
    · exact hk A U h
    · rename_i h1
      split
      · exact hk A U h
      · rename_i h2
        have e1 := Nat.ne_of_beq_eq_false h1
        have e2 := Nat.ne_of_beq_eq_false h2
        have e3 := ((hl s' rfl).resolve_left e1).resolve_left e2
        rw [e3]
        exact putK_ok hn hpos hE hinj (by omega) h (fun A' U' h' _ => hk A' U' h')

theorem goN_ok {T E n : Nat} {P D : Nat → Nat} (hn : n ≤ 30) (hE : ∀ p, p < 23 → P p ≠ E) :
    ∀ (o : List (Nat × Nat × Nat)), SolN T E n P D o →
    ∀ A U, AgreeN P E A U → goN T E n o A U = true := by
  intro o
  induction o with
  | nil => intro _ A U _; rfl
  | cons x o ih =>
    intro hS A U hA
    obtain ⟨p, s1, s2⟩ := x
    obtain ⟨hp, hs1, hs2⟩ := hS.rng _ List.mem_cons_self
    have hS' : SolN T E n P D o := ⟨hS.pos, hS.inj, hS.dir, fun x hx => hS.rng x (List.mem_cons_of_mem _ hx),
      fun x hx => hS.fwd x (List.mem_cons_of_mem _ hx), fun x hx => hS.bwd x (List.mem_cons_of_mem _ hx)⟩
    have body : ∀ A' U', AgreeN P E A' U' →
        anyN 8 (fun k => edgeK T E A' U' (P p) k s1 (fun A1 U1 =>
          edgeK T E A1 U1 (P p) (flip4 k) s2 (fun A2 U2 => goN T E n o A2 U2))) = true := by
      intro A' U' h'
      refine anyN_true (hS.dir p hp) ?_
      refine edgeK_ok hn hS.pos hE hS.inj hs1 h' (hS.fwd _ List.mem_cons_self) ?_
      intro A1 U1 h1
      refine edgeK_ok hn hS.pos hE hS.inj hs2 h1 (hS.bwd _ List.mem_cons_self) ?_
      intro A2 U2 h2
      exact ih hS' A2 U2 h2
    unfold goN
    split
    · refine anyN_true (hS.pos p hp) ?_
      exact putK_ok hn hS.pos hE hS.inj hp hA (fun A' U' h' _ => body A' U' h')
    · rename_i z hz
      have : z = P p := by rcases hA.val p hp with e | e <;> rw [hz] at e <;> omega
      subst this
      exact body A U hA

/-- 시작: n0 이 v 번 글자, 남는 글자 E 는 이미 쓰인 것으로 표시 -/
theorem agree_start {P : Nat → Nat} {E : Nat} (h31 : P 0 < 31) (hE : P 0 ≠ E) :
    AgreeN P E ((P 0 + 1) * 32 ^ 0) (2 ^ P 0 + 2 ^ E) := by
  have key : ∀ q, dig 32 (0 + (P 0 + 1) * 32 ^ 0) q = if q = 0 then P 0 + 1 else dig 32 0 q :=
    dig_add (by omega) (by simp [dig_eq]) (by omega)
  have k1 : ∀ z, dig 2 (0 + 1 * 2 ^ P 0) z = if z = P 0 then 1 else dig 2 0 z :=
    dig_add (by omega) (by simp [dig_eq]) (by omega)
  have k2 : ∀ z, dig 2 ((0 + 1 * 2 ^ P 0) + 1 * 2 ^ E) z = if z = E then 1 else dig 2 (0 + 1 * 2 ^ P 0) z :=
    dig_add (by omega) (by rw [k1, if_neg (fun e => hE e.symm)]; simp [dig_eq]) (by omega)
  have z0 : ∀ b q, dig b 0 q = 0 := by intro b q; simp [dig_eq]
  simp only [Nat.zero_add, Nat.one_mul] at key k1 k2
  refine ⟨?_, ?_⟩
  · intro p _
    rw [key]
    by_cases e : p = 0
    · subst e; rw [if_pos rfl]; exact .inr rfl
    · rw [if_neg e]; exact .inl (z0 _ _)
  · intro z
    rw [k2]
    by_cases e : z = E
    · exact .inr (.inl e)
    · rw [if_neg e, k1]
      by_cases e' : z = P 0
      · right; right; exact ⟨0, by omega, e'.symm, by rw [key, if_pos rfl]⟩
      · rw [if_neg e']; exact .inl (z0 _ _)

end Aheui
