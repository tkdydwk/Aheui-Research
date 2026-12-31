import View
/-! # 산술이 `따` 뿐이면 1 과 3 을 구별하지 못한다
  `ㅊ` 은 0 인지만 본다. 곱이 0 이 되는 것은 2 가 모두 64 번 넘게 곱해졌을 때뿐이다. 그래서 값마다 2 로 몇 번 나누어지는지만 같으면 어떤 코드도 똑같이 움직인다.
  입력 `2⏎13⏎30⏎` 과 `2⏎31⏎10⏎` 은 어디서부터 읽어도, 글자로 읽든 수로 읽든, 2 로 나누어지는 횟수가 같다. 그런데 정답은 `13⏎30⏎` 과 `10⏎31⏎` 이라서 둘째 글자가 `3` 과 `0` 이다. 하나는 홀수이고 하나는 짝수이다.
  저장 공간을 어떻게 쓰든, 상수나 `파`, `방`, `망` 을 쓰든 상관이 없다. -/
namespace Aheui

/-- 2 로 나누어지는 횟수가 같다. -/
def Vq (a b : Int) : Prop := (a = 0 ∧ b = 0) ∨ ∃ (i : Nat) (p q : Int), a = 2 ^ i * (2 * p + 1) ∧ b = 2 ^ i * (2 * q + 1)

theorem Vq.zero {a b} (h : Vq a b) : a = 0 ↔ b = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨i, p, q, h1, h2⟩
  · simp [h1, h2]
  · have pw : (2 : Int) ^ i ≠ 0 := Int.pow_ne_zero (by decide)
    constructor
    · intro h; rw [h] at h1; rcases Int.mul_eq_zero.1 h1.symm with r | r
      · exact absurd r pw
      · omega
    · intro h; rw [h] at h2; rcases Int.mul_eq_zero.1 h2.symm with r | r
      · exact absurd r pw
      · omega
theorem Vq.odd {a b} (h : Vq a b) : a % 2 = b % 2 := by
  rcases h with ⟨h1, h2⟩ | ⟨i, p, q, h1, h2⟩
  · rw [h1, h2]
  · rcases i with _ | i
    · simp only [Int.pow_zero, Int.one_mul] at h1 h2; omega
    · rw [Int.pow_succ, Int.mul_comm (2 ^ i) 2, Int.mul_assoc] at h1 h2
      generalize 2 ^ i * (2 * p + 1) = x at h1; generalize 2 ^ i * (2 * q + 1) = y at h2
      omega
theorem Vq.four {a b} (h : Vq a b) : a % 4 = 0 ↔ b % 4 = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨i, p, q, h1, h2⟩
  · rw [h1, h2]
  · rcases i with _ | _ | i
    · simp only [Int.pow_zero, Int.one_mul] at h1 h2; omega
    · simp only [Nat.zero_add, Int.pow_one] at h1 h2; omega
    · have e : (2 : Int) ^ (i + 1 + 1) = 4 * 2 ^ i := by rw [Int.pow_succ, Int.pow_succ]; omega
      rw [e, Int.mul_assoc] at h1 h2
      generalize 2 ^ i * (2 * p + 1) = x at h1; generalize 2 ^ i * (2 * q + 1) = y at h2
      omega
theorem Vq.refl (a : Int) : Vq a a := by
  suffices H : ∀ n (a : Int), a.natAbs ≤ n → Vq a a from H _ a (Nat.le_refl _)
  intro n; induction n with
  | zero => intro a h; exact .inl ⟨by omega, by omega⟩
  | succ n ih =>
    intro a h
    by_cases h0 : a = 0
    · exact .inl ⟨h0, h0⟩
    · by_cases h1 : a % 2 = 0
      · rcases ih (a / 2) (by omega) with ⟨r, _⟩ | ⟨i, p, _, r, _⟩
        · omega
        · have : a = 2 ^ (i+1) * (2 * p + 1) := by rw [Int.pow_succ, Int.mul_comm (2 ^ i) 2, Int.mul_assoc, ← r]; omega
          exact .inr ⟨i+1, p, p, this, this⟩
      · exact .inr ⟨0, a / 2, a / 2, by simp; omega, by simp; omega⟩
theorem Vq.mul {a b c d} (h : Vq a b) (h' : Vq c d) : Vq (a * c) (b * d) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, p, q, rfl, rfl⟩
  · exact .inl ⟨by simp, by simp⟩
  · rcases h' with ⟨rfl, rfl⟩ | ⟨j, r, s, rfl, rfl⟩
    · exact .inl ⟨by simp, by simp⟩
    · have key : ∀ x y : Int, 2 ^ i * (2 * x + 1) * (2 ^ j * (2 * y + 1)) = 2 ^ (i + j) * (2 * (2 * x * y + x + y) + 1) := fun x y => by
        have e : (2 * x + 1) * (2 * y + 1) = 2 * (2 * x * y + x + y) + 1 := by
          simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm x 2 y]; omega
        rw [Int.pow_add, ← e]; simp only [Int.mul_assoc, Int.mul_left_comm]
      exact .inr ⟨i + j, _, _, key p r, key q s⟩
/-- 작은 수에서 확인하는 꼴 -/
def vqb (a b : Int) : Bool := (a == 0 && b == 0) || (List.range 8).any fun i => a % 2 ^ (i+1) == 2 ^ i && b % 2 ^ (i+1) == 2 ^ i
theorem vq_of {a b} (h : vqb a b = true) : Vq a b := by
  unfold vqb at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨i, _, h1, h2⟩
  · exact .inl h
  · have key : ∀ x : Int, x % 2 ^ (i+1) = 2 ^ i → x = 2 ^ i * (2 * (x / 2 ^ (i+1)) + 1) := fun x h => by
      have := Int.emod_add_mul_ediv x (2 ^ (i+1))
      rw [h] at this
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, show (2 : Int) ^ i * 2 = 2 ^ (i+1) from (Int.pow_succ ..).symm]; omega
    exact .inr ⟨i, _, _, key a h1, key b h2⟩

/-- 산술은 `따` 뿐이고, 나머지는 무엇이든 된다. -/
def Omu (o : Op) : Prop := o ≠ .add ∧ o ≠ .sub ∧ o ≠ .div ∧ o ≠ .mod ∧ o ≠ .cmp

/-- 값마다 관계 -/
def LV : List Int → List Int → Prop
  | [], [] => True
  | a :: l, b :: r => Vq a b ∧ LV l r
  | _, _ => False
theorem LV.snoc {a b} (h : Vq a b) : ∀ {l r}, LV l r → LV (l ++ [a]) (r ++ [b])
  | [], [], _ => ⟨h, trivial⟩
  | _ :: _, _ :: _, h' => ⟨h'.1, h'.2.snoc h⟩
  | [], _ :: _, h' => h'.elim
  | _ :: _, [], h' => h'.elim
theorem LV.ins {i a b l r} (h : Vq a b) (h' : LV l r) : LV (ins i a l) (ins i b r) := by
  unfold Aheui.ins; split
  · exact h'.snoc h
  · exact ⟨h, h'⟩

/-- 남은 입력의 짝 -/
def in1 : List Char := "2\n13\n30\n".toList
def in2 : List Char := "2\n31\n10\n".toList
def ips : List (List Char × List Char) := (List.range 9).map fun n => (in1.drop n, in2.drop n)
def Ip (i j : List Char) : Prop := (i, j) ∈ ips
/-- 글자로 읽을 때와 수로 읽을 때를 함께 확인한다. -/
def ipk (x : List Char × List Char) : Bool :=
  (match x with
    | ([], []) => true
    | (c :: r, d :: s) => vqb c.toNat d.toNat && decide ((r, s) ∈ ips)
    | _ => false) &&
  match parseNum x.1, parseNum x.2 with
    | none, none => true
    | some (a, r), some (b, s) => vqb a b && decide ((r, s) ∈ ips)
    | _, _ => false
theorem ips_ok : ∀ x ∈ ips, ipk x = true := by decide +kernel
theorem ip_chr {i j} (h : Ip i j) : (i = [] ∧ j = []) ∨ ∃ c r d s, i = c :: r ∧ j = d :: s ∧ Vq c.toNat d.toNat ∧ Ip r s := by
  have := ips_ok _ h
  unfold ipk at this
  have := (Bool.and_eq_true_iff.1 this).1
  rcases i with _ | ⟨c, r⟩ <;> rcases j with _ | ⟨d, s⟩
  · exact .inl ⟨rfl, rfl⟩
  · cases this
  · cases this
  · have := Bool.and_eq_true_iff.1 this
    exact .inr ⟨c, r, d, s, rfl, rfl, vq_of this.1, (of_decide_eq_true this.2 : (r, s) ∈ ips)⟩
theorem ip_num {i j} (h : Ip i j) : (parseNum i = none ∧ parseNum j = none) ∨ ∃ a r b s, parseNum i = some (a, r) ∧ parseNum j = some (b, s) ∧ Vq a b ∧ Ip r s := by
  have := ips_ok _ h
  unfold ipk at this
  have := (Bool.and_eq_true_iff.1 this).2
  simp only at this
  rcases h1 : parseNum i with _ | ⟨a, r⟩ <;> rcases h2 : parseNum j with _ | ⟨b, s⟩ <;> rw [h1, h2] at this
  · exact .inl ⟨rfl, rfl⟩
  · cases this
  · cases this
  · have := Bool.and_eq_true_iff.1 this
    exact .inr ⟨a, r, b, s, rfl, rfl, vq_of this.1, (of_decide_eq_true this.2 : (r, s) ∈ ips)⟩

/-! ### 두 실행은 똑같이 움직인다 -/

structure Ms (m m' : Mem) : Prop where
  sel : m.sel = m'.sel
  sto : ∀ s, LV (m.sto s) (m'.sto s)
  la : Vq m.last m'.last
  ip : Ip m.inp m'.inp
/-- 한 걸음에 찍은 것 -/
inductive Pc : List Char → List Char → Prop where
  | e : Pc [] []
  | c {a b} : Vq a b → Pc [chr a] [chr b]
  | n {a b} : Vq a b → Pc (showInt a) (showInt b)

theorem Ms.set {m m' i l r} (h : Ms m m') (hl : LV l r) : Ms (m.set i l) (m'.set i r) := by
  refine ⟨h.sel, fun s => ?_, h.la, h.ip⟩
  show LV (if s = i then l else m.sto s) (if s = i then r else m'.sto s)
  split
  · exact hl
  · exact h.sto s
theorem Ms.push {m m' i a b} (h : Ms m m') (hv : Vq a b) : Ms (m.push i a) (m'.push i b) := by
  have q := h.set (i := i) (LV.ins (i := i) hv (h.sto i))
  refine ⟨q.sel, q.sto, ?_, q.ip⟩
  show Vq (if i = 27 then a else m.last) (if i = 27 then b else m'.last)
  split
  · exact hv
  · exact h.la

theorem Ms.push' {m m' i i' a b} (h : Ms m m') (e : i = i') (hv : Vq a b) : Ms (m.push i a) (m'.push i' b) := e ▸ h.push hv

variable {w : Int → Int} (hw : ∀ {a b}, Vq a b → Vq (w a) (w b))
include hw

theorem exec_ms {o m m'} (ho : Omu o) (h : Ms m m') : match exec w o m, exec w o m' with
    | .halt, .halt => True
    | .stuck, .stuck => True
    | .ok f s m1, .ok f' s' m1' => f = f' ∧ Pc s s' ∧ Ms m1 m1'
    | _, _ => False := by
  have st := h.sto m.sel
  have hs := h.sel
  have one : ∀ {l r}, LV l r → (l = [] ∧ r = []) ∨ ∃ a l' b r', l = a :: l' ∧ r = b :: r' ∧ Vq a b ∧ LV l' r' := fun {l r} h => by
    rcases l with _ | ⟨a, l⟩ <;> rcases r with _ | ⟨b, r⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact h.elim
    · exact h.elim
    · exact .inr ⟨a, l, b, r, rfl, rfl, h.1, h.2⟩
  cases o with
  | nop => exact ⟨rfl, .e, h⟩
  | halt => trivial
  | add => exact absurd rfl ho.1
  | sub => exact absurd rfl ho.2.1
  | div => exact absurd rfl ho.2.2.1
  | mod => exact absurd rfl ho.2.2.2.1
  | cmp => exact absurd rfl ho.2.2.2.2
  | mul =>
    simp only [exec, bin]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rcases one q2 with ⟨e2, e2'⟩ | ⟨c, l', d, r', e2, e2', q3, q4⟩
      · rw [e, e', e2, e2']; exact ⟨rfl, .e, h⟩
      · rw [e, e', e2, e2']; exact ⟨rfl, .e, h.set (LV.ins (hw (q3.mul q1)) q4)⟩
  | br =>
    simp only [exec]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rw [e, e']; exact ⟨decide_eq_decide.2 (not_congr q1.zero), .e, h.set q2⟩
  | pop =>
    simp only [exec]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rw [e, e']; exact ⟨rfl, .e, h.set q2⟩
  | printNum =>
    simp only [exec]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rw [e, e']; exact ⟨rfl, .n q1, h.set q2⟩
  | printChr =>
    simp only [exec]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rw [e, e']; exact ⟨rfl, .c q1, h.set q2⟩
  | push n => exact ⟨rfl, .e, h.push' hs (Vq.refl _)⟩
  | readNum =>
    rcases ip_num h.ip with ⟨e, e'⟩ | ⟨a, r, b, s, e, e', q1, q2⟩
    · simp only [exec, e, e']
    · simp only [exec, e, e']; exact ⟨trivial, .e, Ms.push' (m := { m with inp := r }) (m' := { m' with inp := s }) ⟨h.sel, h.sto, h.la, q2⟩ hs q1⟩
  | readChr =>
    rcases ip_chr h.ip with ⟨e, e'⟩ | ⟨a, r, b, s, e, e', q1, q2⟩
    · simp only [exec, e, e']; exact ⟨trivial, .e, h.push' hs (Vq.refl _)⟩
    · simp only [exec, e, e']; exact ⟨trivial, .e, Ms.push' (m := { m with inp := r }) (m' := { m' with inp := s }) ⟨h.sel, h.sto, h.la, q2⟩ hs q1⟩
  | dup =>
    simp only [exec]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rw [e, e']; refine ⟨rfl, .e, h.set ⟨?_, q1, q2⟩⟩
      split
      · exact h.la
      · exact q1
  | swap =>
    simp only [exec]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rcases one q2 with ⟨e2, e2'⟩ | ⟨c, l', d, r', e2, e2', q3, q4⟩
      · rw [e, e', e2, e2']; exact ⟨rfl, .e, h⟩
      · rw [e, e', e2, e2']; exact ⟨rfl, .e, h.set ⟨q3, q1, q4⟩⟩
  | sel i => exact ⟨rfl, .e, rfl, h.sto, h.la, h.ip⟩
  | mov i =>
    simp only [exec]; rw [← hs]
    rcases one st with ⟨e, e'⟩ | ⟨a, l, b, r, e, e', q1, q2⟩
    · rw [e, e']; exact ⟨rfl, .e, h⟩
    · rw [e, e']; exact ⟨rfl, .e, (h.set q2).push q1⟩

omit hw
/-! ### 정답은 그럴 수 없다 -/

/-- 수를 찍으면 마지막 글자의 홀짝이 그 수의 홀짝이다. -/
theorem show_last (v : Int) : ∃ s c, showInt v = s ++ [c] ∧ (c.toNat : Int) % 2 = v % 2 ∧ c ≠ '\n' ∧ ∀ x ∈ s, x ≠ '\n' := by
  have dg : ∀ k < 10, ((digit k).toNat : Int) % 2 = (k : Int) % 2 ∧ digit k ≠ '\n' := by decide
  have aux : ∀ f n, ∃ s c, showNatAux f n = s ++ [c] ∧ (c.toNat : Int) % 2 = (n : Int) % 2 ∧ c ≠ '\n' ∧ ∀ x ∈ s, x ≠ '\n' := by
    intro f; induction f with
    | zero => intro n; have := dg (n % 10) (Nat.mod_lt _ (by decide)); exact ⟨[], _, rfl, by omega, this.2, by simp⟩
    | succ f ih =>
      intro n
      unfold showNatAux; split
      · have := dg n (by omega); exact ⟨[], _, rfl, this.1, this.2, by simp⟩
      · have := dg (n % 10) (Nat.mod_lt _ (by decide))
        obtain ⟨s, c, e, _, h2, h3⟩ := ih (n / 10)
        refine ⟨_, _, rfl, by omega, this.2, fun x hx => ?_⟩
        rw [e] at hx
        rcases List.mem_append.1 hx with q | q
        · exact h3 x q
        · rw [List.mem_singleton.1 q]; exact h2
  cases v with
  | ofNat n => exact aux n n
  | negSucc n =>
    obtain ⟨s, c, e, h1, h2, h3⟩ := aux (n+1) (n+1)
    refine ⟨'-' :: s, c, by show '-' :: showNat (n+1) = _; unfold showNat; rw [e]; rfl, by omega, h2, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with q | q
    · rw [q]; decide
    · exact h3 x q


/-- 남은 출력의 짝. 처음이거나, 한쪽 또는 양쪽에서 한 글자나 두 글자를 찍은 뒤이다. -/
def Lf (x y : List Char) : Prop := ∃ u v, (u = [] ∨ u = ['\n']) ∧ (v = [] ∨ v = ['\n']) ∧
  ((x = ['1', '3', '\n', '3', '0'] ++ u ∧ y = ['1', '0', '\n', '3', '1'] ++ v) ∨ (x = ['3', '\n', '3', '0'] ++ u ∧ y = ['0', '\n', '3', '1'] ++ v) ∨ (x = ['\n', '3', '0'] ++ u ∧ y = ['0', '\n', '3', '1'] ++ v))

/-- 줄바꿈이 없는 것을 찍었으면 줄바꿈 앞에서 멈춘다. -/
theorem one_dig {s : List Char} {c a : Char} {x r : List Char} (h : s ++ c :: x = a :: '\n' :: r) (hs : ∀ y ∈ s, y ≠ '\n') (hc : c ≠ '\n') : s = [] ∧ c = a ∧ x = '\n' :: r := by
  rcases s with _ | ⟨y, _ | ⟨z, s⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.1, h.2⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; exact absurd h.2.1 hc
  · simp only [List.cons_append, List.cons.injEq] at h; exact absurd h.2.1 (hs z (by simp))
theorem two_dig {s : List Char} {c a b : Char} {x r : List Char} (h : s ++ c :: x = a :: b :: '\n' :: r) (hs : ∀ y ∈ s, y ≠ '\n') (hc : c ≠ '\n') :
    (c = a ∧ x = b :: '\n' :: r) ∨ (c = b ∧ x = '\n' :: r) := by
  rcases s with _ | ⟨y, s⟩
  · simp only [List.nil_append, List.cons.injEq] at h; exact .inl ⟨h.1, h.2⟩
  · simp only [List.cons_append, List.cons.injEq] at h
    have := one_dig h.2 (fun z hz => hs z (by simp [hz])) hc
    exact .inr this.2

/-- 짝이 맞는 것을 찍고 나면 여전히 셋 가운데 하나이다. -/
theorem lf_step {s s' x y} (h : Lf (s ++ x) (s' ++ y)) (p : Pc s s') : Lf x y := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  cases p with
  | e => exact ⟨u, v, hu, hv, h⟩
  | @c a b q =>
    have code : ∀ {c : Char}, c.toNat ≠ 0xFFFD → chr a = c → a = c.toNat := fun h1 h2 => chr_code h1 h2
    have codb : ∀ {c : Char}, c.toNat ≠ 0xFFFD → chr b = c → b = c.toNat := fun h1 h2 => chr_code h1 h2
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    rcases h with ⟨⟨a1, a2⟩, b1, b2⟩ | ⟨⟨a1, a2⟩, b1, b2⟩ | ⟨⟨a1, a2⟩, b1, b2⟩
    · exact ⟨u, v, hu, hv, .inr (.inl ⟨a2, b2⟩)⟩
    · have := q.odd
      rw [code (by decide) a1, codb (by decide) b1] at this; exact absurd this (by decide)
    · have := q.four
      rw [code (by decide) a1, codb (by decide) b1] at this; exact absurd this (by decide)
  | @n a b q =>
    obtain ⟨s, c, e1, p1, n1, n2⟩ := show_last a
    obtain ⟨s', d, e2, p2, n3, n4⟩ := show_last b
    have pq := q.odd
    rw [e1, e2] at h
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    have odd : ∀ {c d : Char}, (c.toNat : Int) % 2 = a % 2 → (d.toNat : Int) % 2 = b % 2 → (c.toNat : Int) % 2 = (d.toNat : Int) % 2 := fun h1 h2 => by omega
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have L := two_dig h1 n2 n1; have M := two_dig h2 n4 n3
      rcases M with ⟨rfl, hy⟩ | ⟨rfl, _⟩
      · rcases L with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
        · exact ⟨u, v, hu, hv, .inr (.inl ⟨hx, hy⟩)⟩
        · exact ⟨u, v, hu, hv, .inr (.inr ⟨hx, hy⟩)⟩
      · rcases L with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd (odd p1 p2) (by decide)
    · obtain ⟨_, rfl, _⟩ := one_dig h1 n2 n1; obtain ⟨_, rfl, _⟩ := one_dig h2 n4 n3
      exact absurd (odd p1 p2) (by decide)
    · rcases s with _ | ⟨z, s⟩
      · simp only [List.nil_append, List.cons.injEq] at h1; exact absurd h1.1 n1
      · simp only [List.cons_append, List.cons.injEq] at h1; exact absurd h1.1 (n2 z (by simp))

include hw in
theorem lock {g : List (List Char)} (hok : ∀ k, Omu (fetch g k)) : ∀ n n' k m m' T T', Ms m m' → Lf T T' → eval w g n k m = some T → eval w g n' k m' = some T' → False := by
  intro n; induction n with
  | zero => intro n' k m m' T T' _ _ h; cases h
  | succ n ih =>
    intro n' k m m' T T' hm hl h h'
    rcases n' with _ | n'
    · cases h'
    have st := exec_ms hw (hok k) hm
    simp only [eval] at h h'
    cases e1 : exec w (fetch g k) m <;> cases e2 : exec w (fetch g k) m' <;> rw [e1, e2] at st <;> rw [e1] at h <;> rw [e2] at h'
    all_goals first | exact st.elim | skip
    · cases h; obtain ⟨u, v, _, _, r⟩ := hl; simp at r
    · cases h
    · obtain ⟨rfl, p, hm'⟩ := st
      obtain ⟨x, a1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨y, b1, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact ih _ _ _ _ _ _ hm' (lf_step hl p) a1 b1

include hw in
/-- **산술이 `따` 하나뿐이면, 다른 명령을 무엇이든 얼마든지 써도 풀이가 아니다.** 상수, `방`, `망`, `파`, 모든 `ㅅ` 과 `ㅆ` 을 다 쓸 수 있다. 글자 수에도 배치에도 조건이 없다. w 는 2 로 나누어지는 횟수를 지키면 된다(무한 정밀도와 64비트). -/
theorem no_mul_any {src : List Char} (hok : ∀ k, Omu (fetch (rows src) k)) : ¬ Solves w src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [13, 30] (by unfold Valid; decide)
  obtain ⟨n', T', e', a'⟩ := h [31, 10] (by unfold Valid; decide)
  refine lock hw hok n n' start (mem0 [13, 30]) (mem0 [31, 10]) T T' ⟨rfl, fun _ => trivial, .inl ⟨rfl, rfl⟩, ?_⟩ ?_ e e'
  · show (inputText [13, 30], inputText [31, 10]) ∈ ips; decide
  · have s1 : text (sort [13, 30]) = ['1', '3', '\n', '3', '0'] ++ ['\n'] := by decide
    have s2 : text (sort [31, 10]) = ['1', '0', '\n', '3', '1'] ++ ['\n'] := by decide
    have key : ∀ {T xs : List Char}, (T = xs ++ ['\n'] ∨ T ++ ['\n'] = xs ++ ['\n']) → ∃ u, (u = [] ∨ u = ['\n']) ∧ T = xs ++ u := fun {T xs} h => by
      rcases h with h | h
      · exact ⟨_, .inr rfl, h⟩
      · exact ⟨[], .inl rfl, by rw [List.append_nil]; exact List.append_cancel_right h⟩
    unfold Accept at a a'; rw [s1] at a; rw [s2] at a'
    obtain ⟨u, hu, rfl⟩ := key a; obtain ⟨v, hv, rfl⟩ := key a'
    exact ⟨u, v, hu, hv, .inl ⟨rfl, rfl⟩⟩

end Aheui
#print axioms Aheui.no_mul_any
