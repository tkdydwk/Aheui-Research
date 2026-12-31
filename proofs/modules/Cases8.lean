import Carry
import Tape
import Hold
import Sieve
import Trash
import EightTa
/-! # 8자 풀이가 있다면 어떤 꼴인가
  지금까지의 정리를 모두 써서, 한글 8자 이하의 풀이가 있을 수 있는 경우를 빠짐없이 적는다(`eight_cases`). -/
namespace Aheui
variable {src : List Char}

/-- 쓰는 명령이 (빈 글자를 빼고) 정확히 L 이다. -/
def Exactly (src : List Char) (L : List Op) : Prop := (∀ x ∈ L, Uses src x) ∧ ∀ x, Uses src x → x = .nop ∨ x ∈ L

theorem Has.exact {L : List Op} (h : Has src L) (hc : hangulCount src ≤ L.length) : Exactly src L := by
  refine ⟨fun x hx => (h.2 x hx).2, fun x hx => ?_⟩
  apply Classical.byContradiction
  intro hn
  have := (h.cons (fun e => hn (.inr e)) (fun e => hn (.inl e)) hx).count
  simp at this; omega

theorem opLT_range {l t n : Nat} (ht : t < 28) (h : opLT l t = .push n) : n ∈ [0,2,3,4,5,6,7,8,9] := by
  have key : ∀ t < 28, t ≠ 21 → t ≠ 27 → strokes.getD t 0 ∈ [0,2,3,4,5,6,7,8,9] := by decide
  unfold opLT at h
  split at h <;> try cases h
  · split at h
    · cases h
    · split at h <;> cases h
  · split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2; injection h with h; exact h ▸ key t ht h1 h2

/-- `ㅂ` 이 넣는 상수는 0, 2, 3, …, 9 뿐이다. (1 은 없다.) -/
theorem push_range {n : Nat} (h : Uses src (.push n)) : n ∈ [0,2,3,4,5,6,7,8,9] := by
  obtain ⟨c, _, h⟩ := h
  unfold opOf at h
  split at h
  · exact opLT_range (Nat.mod_lt _ (Nat.succ_pos 27)) h
  · cases h

/-! ### `밯` 이 없을 때: 값의 모임이 닫혀서 줄바꿈(10)을 만들 수 없는 조합 -/

def In2 : List (List Char) := [inputText [1,2], text [1,2], text [2], []]
def In16 : List (List Char) := [inputText [2,4,8,16], text [2,4,8,16], text [4,8,16], text [8,16], text [16], []]

theorem rs_ok (P : Int → Prop) (p1 : P 1) (p2 : P 2) : ∀ i v r, i ∈ In2 → parseNum i = some (v, r) → P v ∧ r ∈ In2 := by
  intro i v r hi hp
  have e0 : parseNum (inputText [1,2]) = some (2, text [1,2]) := by decide
  have e1 : parseNum (text [1,2]) = some (1, text [2]) := by decide
  have e2 : parseNum (text [2]) = some (2, []) := by decide
  have e3 : parseNum [] = none := by decide
  simp only [In2, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with e | e | e | e <;> subst e
  · rw [e0] at hp; cases hp; exact ⟨p2, by simp [In2]⟩
  · rw [e1] at hp; cases hp; exact ⟨p1, by simp [In2]⟩
  · rw [e2] at hp; cases hp; exact ⟨p2, by simp [In2]⟩
  · rw [e3] at hp; cases hp

theorem rp_ok (P : Int → Prop) (p2 : P 2) (p4 : P 4) (p8 : P 8) (p16 : P 16) : ∀ i v r, i ∈ In16 → parseNum i = some (v, r) → P v ∧ r ∈ In16 := by
  intro i v r hi hp
  have e0 : parseNum (inputText [2,4,8,16]) = some (4, text [2,4,8,16]) := by decide
  have e1 : parseNum (text [2,4,8,16]) = some (2, text [4,8,16]) := by decide
  have e2 : parseNum (text [4,8,16]) = some (4, text [8,16]) := by decide
  have e3 : parseNum (text [8,16]) = some (8, text [16]) := by decide
  have e4 : parseNum (text [16]) = some (16, []) := by decide
  have e5 : parseNum [] = none := by decide
  simp only [In16, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with e | e | e | e | e | e <;> subst e
  · rw [e0] at hp; cases hp; exact ⟨p4, by simp [In16]⟩
  · rw [e1] at hp; cases hp; exact ⟨p2, by simp [In16]⟩
  · rw [e2] at hp; cases hp; exact ⟨p4, by simp [In16]⟩
  · rw [e3] at hp; cases hp; exact ⟨p8, by simp [In16]⟩
  · rw [e4] at hp; cases hp; exact ⟨p16, by simp [In16]⟩
  · rw [e5] at hp; cases hp

/-- 값을 만드는 명령이 모두 `M` 을 만족한다 -/
def Made (src : List Char) (M : Op → Prop) : Prop := ∀ x, Maker x → Uses src x → M x

/-- 0 부터 9 까지는 `나`·`라`·`자` 와 상수로 벗어날 수 없다. -/
theorem no_made_small (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) (hm : Made src fun x => x = .div ∨ x = .mod ∨ x = .cmp ∨ ∃ n, x = .push n) : False := by
  refine closed_absurd h hr (fun v => 0 ≤ v ∧ v ≤ 9) [1,2] In2 (by unfold Valid; decide) (by decide) (by simp [In2]) (rs_ok _ (by decide) (by decide)) (by decide) (by decide) ?_ ?_
  · intro x f hx hf b a v hb ha hv
    have t : ∀ b : Nat, b < 10 → ∀ a : Nat, a < 10 → 0 < a → (0 ≤ wrap64 ((b:Int).fdiv a) ∧ wrap64 ((b:Int).fdiv a) ≤ 9) ∧ 0 ≤ wrap64 ((b:Int).fmod a) ∧ wrap64 ((b:Int).fmod a) ≤ 9 := by decide +kernel
    have t' : a ≠ 0 → _ := fun h0 => t b.toNat (by omega) a.toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg ha.1] at t'
    rcases hm x (.inl (binFun_arith hf)) hx with e | e | e | ⟨n, e⟩ <;> subst e <;> cases hf <;> simp only at hv
    · split at hv
      · cases hv
      · rename_i h0; cases hv; exact (t' h0).1
    · split at hv
      · cases hv
      · rename_i h0; cases hv; exact (t' h0).2
    · cases hv; split <;> decide
  · intro n hn
    have := push_range hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    show (0:Int) ≤ n ∧ (n:Int) ≤ 9
    omega

/-- 4의 배수는 `다`·`타`·`따`·`라` 와 4의 배수인 상수로 벗어날 수 없다. -/
theorem no_made_four (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) (hm : Made src fun x => x = .add ∨ x = .sub ∨ x = .mul ∨ x = .mod ∨ ∃ n, x = .push n ∧ 4 ∣ n) : False := by
  refine closed_absurd h hr (fun v => 4 ∣ v) [8,12,16,20] R4 (by unfold Valid; decide) (by decide) (by simp [R4])
    (r4_ok _ (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) ?_ ?_
  · intro x f hx hf b a v hb ha hv
    have W := nice_wrap64
    rcases hm x (.inl (binFun_arith hf)) hx with e | e | e | e | ⟨n, e, _⟩ <;> subst e <;> cases hf <;> simp only at hv
    · cases hv; exact W.four _ (Int.dvd_add hb ha)
    · cases hv; exact W.four _ (Int.dvd_sub hb ha)
    · cases hv; exact W.four _ (Int.dvd_mul_of_dvd_left hb)
    · split at hv
      · cases hv
      · cases hv
        refine W.four _ ?_
        rw [Int.fmod_def]
        exact Int.dvd_sub hb (Int.dvd_mul_of_dvd_left ha)
  · intro n hn
    rcases hm _ (.inr ⟨n, rfl⟩) hn with e | e | e | e | ⟨m, e, h4⟩ <;> cases e
    exact Int.natCast_dvd_natCast.2 h4

/-- `따` 와, 다른 것 하나: `자` 또는 상수 n. 값은 4의 배수이거나 홀수이거나 n 이다. -/
theorem no_made_mul (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) (hm : (Made src fun x => x = .mul ∨ x = .cmp) ∨ ∃ n, Made src fun x => x = .mul ∨ x = .push n) : False := by
  have go : ∀ P : Int → Prop, P 4 → P 8 → P 12 → P 16 → P 20 → P 0 → ¬ P 10 → (∀ b a, P b → P a → P (wrap64 (b * a))) →
      (Uses src .cmp → P 1) → (∀ n, Uses src (.push n) → P n) → (Made src fun x => x = .mul ∨ x = .cmp ∨ ∃ n, x = .push n) → False := by
    intro P p4 p8 p12 p16 p20 p0 p10 pm pc pn hM
    refine closed_absurd h hr P [8,12,16,20] R4 (by unfold Valid; decide) (by decide) (by simp [R4]) (r4_ok _ p4 p8 p12 p16 p20) p0 p10 ?_ pn
    intro x f hx hf b a v hb ha hv
    rcases hM x (.inl (binFun_arith hf)) hx with e | e | ⟨n, e⟩ <;> subst e <;> cases hf <;> simp only at hv <;> cases hv
    · exact pm b a hb ha
    · split
      · exact pc hx
      · exact p0
  have odd : ∀ b a : Int, b % 2 = 1 → a % 2 = 1 → wrap64 (b * a) % 2 = 1 := fun b a h1 h2 => by
    have : (b * a) % 2 = 1 := by rw [Int.mul_emod, h1, h2]; rfl
    unfold wrap64; omega
  have hodd : (Uses src .cmp → True) → (∀ n, Uses src (.push n) → n % 2 = 1) → (Made src fun x => x = .mul ∨ x = .cmp ∨ ∃ n, x = .push n) → False := by
    intro _ hn hM
    refine go (fun v => 4 ∣ v ∨ v % 2 = 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ (fun _ => by decide) (fun n h => .inr (by have := hn n h; omega)) hM
    rintro b a (hb | hb) (ha | ha)
    · exact .inl (nice_wrap64.four _ (Int.dvd_mul_of_dvd_left hb))
    · exact .inl (nice_wrap64.four _ (Int.dvd_mul_of_dvd_left hb))
    · exact .inl (nice_wrap64.four _ (Int.dvd_mul_of_dvd_right ha))
    · exact .inr (odd b a hb ha)
  rcases hm with hm | ⟨n, hm⟩
  · refine hodd (fun _ => trivial) (fun n hn => ?_) (fun x h1 h2 => (hm x h1 h2).imp id .inl)
    rcases hm _ (.inr ⟨n, rfl⟩) hn with e | e <;> cases e
  · have hM : Made src fun x => x = .mul ∨ x = .cmp ∨ ∃ n, x = .push n := fun x h1 h2 => (hm x h1 h2).imp id fun e => .inr ⟨n, e⟩
    have hn : ∀ m, Uses src (.push m) → m = n := fun m hu => by
      rcases hm _ (.inr ⟨m, rfl⟩) hu with e | e <;> cases e; rfl
    by_cases h2 : n % 2 = 1
    · exact hodd (fun _ => trivial) (fun m hu => hn m hu ▸ h2) hM
    by_cases h10 : (n : Int) = 10
    · by_cases hu : Uses src (.push n)
      · have := push_range hu; simp at this; omega
      · refine hodd (fun _ => trivial) (fun m hm => absurd (hn m hm ▸ hm) hu) hM
    · refine go (fun v => 4 ∣ v ∨ v = n) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (fun hu => ?_) (fun m hu => .inr (by rw [hn m hu])) hM
      · rintro b a (hb | hb) (ha | ha)
        · exact .inl (nice_wrap64.four _ (Int.dvd_mul_of_dvd_left hb))
        · exact .inl (nice_wrap64.four _ (Int.dvd_mul_of_dvd_left hb))
        · exact .inl (nice_wrap64.four _ (Int.dvd_mul_of_dvd_right ha))
        · refine .inl (nice_wrap64.four _ ?_)
          subst hb ha
          obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
          exact ⟨(m : Int) * m, by push_cast; simp only [Int.mul_assoc, Int.mul_left_comm (m:Int) 2 m]; omega⟩
      · rcases hm _ (.inl (by decide)) hu with e | e <;> cases e

def Pow2 (v : Int) : Prop := v = 0 ∨ ∃ k : Nat, k < 64 ∧ (v = 2^k ∨ v = -2^k)

theorem pow_wrap (m : Nat) : Pow2 (wrap64 (2^m)) ∧ Pow2 (wrap64 (-2^m)) := by
  by_cases h : m < 63
  · have hb : (2:Int)^m < 2^63 := by
      have := Nat.pow_lt_pow_right (a := 2) (by decide) h
      have : ((2^m : Nat) : Int) < ((2^63 : Nat) : Int) := Int.ofNat_lt.2 this
      simpa using this
    have h0 : (0:Int) < 2^m := Int.pow_pos (by decide)
    have e : wrap64 (2^m) = 2^m ∧ wrap64 (-2^m) = -2^m := by
      generalize (2:Int)^m = x at *
      unfold wrap64; omega
    rw [e.1, e.2]
    exact ⟨.inr ⟨m, by omega, .inl rfl⟩, .inr ⟨m, by omega, .inr rfl⟩⟩
  · by_cases h' : m = 63
    · subst h'; exact ⟨.inr ⟨63, by decide, .inr (by decide)⟩, .inr ⟨63, by decide, .inr (by decide)⟩⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m = 64 + j := ⟨m - 64, by omega⟩
      have e : wrap64 (2^(64+j)) = 0 ∧ wrap64 (-2^(64+j)) = 0 := by
        rw [Int.pow_add]
        generalize (2:Int)^j = x
        unfold wrap64; omega
      rw [e.1, e.2]; exact ⟨.inl rfl, .inl rfl⟩

theorem pow_div : ∀ i < 64, ∀ j < 64, ∀ x ∈ [(2:Int)^i, -2^i], ∀ y ∈ [(2:Int)^j, -2^j],
    x.fdiv y ∈ [0, -1, (2:Int)^(i-j), -2^(i-j)] := by decide +kernel

/-- 0 과 ±2^k 는 `따`·`나`·`자` 로 벗어날 수 없다. -/
theorem no_made_pow (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) (hm : Made src fun x => x = .mul ∨ x = .div ∨ x = .cmp) : False := by
  have p : ∀ k, k < 64 → Pow2 (2^k) := fun k hk => .inr ⟨k, hk, .inl rfl⟩
  have p0 : Pow2 0 := .inl rfl
  have w0 : wrap64 0 = 0 := by decide
  refine closed_absurd h hr Pow2 [2,4,8,16] In16 (by unfold Valid; decide) (by decide) (by simp [In16])
    (rp_ok _ (p 1 (by decide)) (p 2 (by decide)) (p 3 (by decide)) (p 4 (by decide))) p0 ?_ ?_ ?_
  · rintro (e | ⟨k, hk, e⟩)
    · cases e
    · revert k; decide +kernel
  · intro x f hx hf b a v hb ha hv
    rcases hm x (.inl (binFun_arith hf)) hx with e | e | e <;> subst e <;> cases hf <;> simp only at hv
    · cases hv
      rcases hb with e | ⟨i, _, e⟩
      · rw [e, Int.zero_mul, w0]; exact p0
      rcases ha with e' | ⟨j, _, e'⟩
      · rw [e', Int.mul_zero, w0]; exact p0
      have := pow_wrap (i + j)
      rw [Int.pow_add] at this
      rcases e with e | e <;> rcases e' with e' | e' <;> rw [e, e']
      · exact this.1
      · rw [Int.mul_neg]; exact this.2
      · rw [Int.neg_mul]; exact this.2
      · rw [Int.neg_mul_neg]; exact this.1
    · split at hv
      · cases hv
      · rename_i h0; cases hv
        rcases hb with e | ⟨i, hi, e⟩
        · rw [e, Int.zero_fdiv, w0]; exact p0
        rcases ha with e' | ⟨j, hj, e'⟩
        · exact absurd e' h0
        have := pow_div i hi j hj b (by simpa using e) a (by simpa using e')
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with e | e | e | e <;> rw [e]
        · rw [w0]; exact p0
        · exact (pow_wrap 0).2
        · exact (pow_wrap _).1
        · exact (pow_wrap _).2
    · cases hv; split
      · exact p 0 (by decide)
      · exact p0
  · intro n hn
    rcases hm _ (.inr ⟨n, rfl⟩) hn with e | e | e <;> cases e


/-! ### 나누기 -/

/-- `밯` 이 없는 8자: `방` 으로 읽고, 값을 만드는 것은 `다`·`타` 하나(o)와, `나`·`자`·상수 가운데 하나(c)이다. -/
def CaseA (src : List Char) : Prop := ∃ o c, (o = .add ∨ o = .sub) ∧ (c = .div ∨ c = .cmp ∨ ∃ n ∈ [2,3,5,6,7,9], c = .push n) ∧
  Exactly src [o, c, .sel 21, .readNum, .halt, .printChr, .br, .dup]

/-- `밯` 은 있고 `상` 이 없는 8자: 큐가 아닌 두 곳을 번갈아 고르거나(산술은 `다`·`타`·`따`), 한 곳으로 옮기고 그곳을 고른다(산술은 `다`·`타`·`따`·`라`). -/
def CaseB (src : List Char) : Prop := ∃ o ∈ arith, ∃ i y, i ≠ 21 ∧ ((∃ j, j ≠ i ∧ j ≠ 21 ∧ y = .sel j ∧ o ∈ [Op.add, .sub, .mul]) ∨ (i ≠ 0 ∧ y = .mov i ∧ o ∈ [Op.add, .sub, .mul, .mod])) ∧
  Exactly src [.sel i, y, o, .readChr, .halt, .printChr, .br, .dup]

/-- 7자의 명령 (산술은 o) -/
def L7 (o : Op) : List Op := [o, .sel 21, .readChr, .halt, .printChr, .br, .dup]

/-- `밯` 과 `상` 이 있고 새 명령이 없거나 `마` 이거나, 값을 버리는 `ㅆ` 이다: 산술은 `다` 이거나, `타` 이고 `ㅃ` 이 두 칸이며 그 가운데 하나는 모음에 방향이 없다. -/
def CaseC (src : List Char) : Prop :=
  (Exactly src (L7 .add) ∨ Exactly src (.pop :: L7 .add) ∨ ∃ j, j ≠ 0 ∧ j ≠ 21 ∧ Exactly src (.mov j :: L7 .add)) ∨ Exactly src (L7 .sub) ∧ Twice src .dup ∧ Slides src .dup

/-- `밯` 과 `상` 이 있고 산술이 두 가지이다. `나`·`라`·`자` 끼리는 아니다. -/
def CaseD (src : List Char) : Prop := ∃ o ∈ [Op.add, .sub, .mul], ∃ o' ∈ arith, o' ≠ o ∧ Exactly src (o' :: L7 o)

/-- 산술 o 와 새 명령 x 하나로 남는 짝.
  상수와 방 은 `다`·`타` 와 함께일 때만 남는다. `따` 는 홀수인 상수와도 남는다. 망 은 `타`·`자` 와는, `파` 와 다른 저장 공간을 고르는 `ㅅ` 은 `라`·`자` 와는 남지 않는다. 기본 스택으로 옮기는 `ㅆ`(싸)은 `다` 와만 남는다. 파, 다른 곳을 고르는 `ㅅ`, 쌍 은 무엇과도 남는다. -/
def Left8 (o x : Op) : Prop :=
  (∃ n ∈ [0,2,3,4,5,6,7,8,9], x = .push n ∧ (o = .add ∨ o = .sub ∨ o = .mul ∧ n ∈ [3,5,7,9])) ∨ (x = .swap ∧ o ≠ .cmp ∧ o ≠ .mod) ∨ (x = .readNum ∧ (o = .add ∨ o = .sub)) ∨
    (x = .printNum ∧ o ≠ .cmp ∧ o ≠ .sub) ∨ (∃ j, j ≠ 21 ∧ x = .sel j ∧ o ≠ .cmp ∧ o ≠ .mod) ∨ (x = .mov 0 ∧ o = .add) ∨ x = .mov 21
/-- `밯` 과 `상` 이 있고 산술이 하나이고, 다른 명령이 하나 더 있다. -/
def CaseE (src : List Char) : Prop := ∃ o ∈ arith, ∃ x, Left8 o x ∧ Exactly src (x :: L7 o)

theorem Exactly.perm {L L' : List Op} (h : Exactly src L) (e : ∀ x, x ∈ L ↔ x ∈ L') : Exactly src L' :=
  ⟨fun x hx => h.1 x ((e x).2 hx), fun x hx => (h.2 x hx).imp id (e x).1⟩

/-- `다`·`타` 하나가 든 짝 -/
theorem pairA (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) {a b : Op} (ha : a = .add ∨ a = .sub) (mb : Maker b) (ub : Uses src b)
    (hm : ∀ x, Maker x → Uses src x → x = a ∨ x = b) : b = .div ∨ b = .cmp ∨ ∃ n ∈ [2,3,5,6,7,9], b = .push n := by
  have four : (b = .add ∨ b = .sub ∨ b = .mul ∨ b = .mod ∨ ∃ n, b = .push n ∧ 4 ∣ n) → False := fun hb =>
    no_made_four h hr fun x h1 h2 => by
      rcases hm x h1 h2 with e | e <;> subst e
      · rcases ha with e | e <;> simp [e]
      · exact hb
  rcases mb with mb | ⟨n, e⟩
  · simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at mb
    rcases mb with e | e | e | e | e | e <;> subst e
    · exact (four (by simp)).elim
    · exact (four (by simp)).elim
    · exact (four (by simp)).elim
    · simp
    · exact (four (by simp)).elim
    · simp
  · subst e
    have := push_range ub
    by_cases h4 : 4 ∣ n
    · exact (four (by simp [h4])).elim
    · refine .inr (.inr ⟨n, ?_, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega

/-- `다`·`타` 가 없으면 안 된다. -/
theorem need_as (h : Solves wrap64 src) (hr : ¬ Uses src .readChr) {a b : Op} (ma : Maker a) (mb : Maker b) (hab : a ≠ b)
    (hm : ∀ x, Maker x → Uses src x → x = a ∨ x = b) : (a = .add ∨ a = .sub) ∨ (b = .add ∨ b = .sub) := by
  apply Classical.byContradiction
  intro hn
  have small : ∀ x, Maker x → ¬ (x = .add ∨ x = .sub) → x = .mul ∨ (x = .div ∨ x = .mod ∨ x = .cmp ∨ ∃ n, x = .push n) := by
    intro x hx hx'
    rcases hx with hx | ⟨n, e⟩
    · simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with e | e | e | e | e | e <;> subst e <;> simp at hx' ⊢
    · simp [e]
  -- 따 와 다른 하나
  have wm : ∀ c, (∀ x, Maker x → Uses src x → x = .mul ∨ x = c) → (c = .div ∨ c = .mod ∨ c = .cmp ∨ ∃ n, c = .push n) → False := by
    intro c hc h1
    rcases h1 with e | e | e | ⟨n, e⟩ <;> subst e
    · exact no_made_pow h hr fun x h1 h2 => by rcases hc x h1 h2 with e | e <;> simp [e]
    · exact no_made_four h hr fun x h1 h2 => by rcases hc x h1 h2 with e | e <;> simp [e]
    · exact no_made_mul h hr (.inl hc)
    · exact no_made_mul h hr (.inr ⟨n, hc⟩)
  rcases small a ma (fun e => hn (.inl e)) with e | e
  · subst e
    exact wm b hm ((small b mb (fun e => hn (.inr e))).resolve_left hab.symm)
  · rcases small b mb (fun e => hn (.inr e)) with e' | e'
    · subst e'; exact wm a (fun x h1 h2 => (hm x h1 h2).symm) e
    · refine no_made_small h hr fun x h1 h2 => ?_
      rcases hm x h1 h2 with e1 | e1 <;> subst e1 <;> assumption

theorem case_a (h : Solves wrap64 src) (h8 : hangulCount src ≤ 8) (hr : ¬ Uses src .readChr) : CaseA src := by
  have hc : hangulCount src ≤ 2^20 := Nat.le_trans h8 (by decide)
  obtain ⟨a, b, ma, mb, hu⟩ := need_makers nice_wrap64 h hr
  have nm : ∀ {x}, Mover x → x ∉ [a, b, .readNum, .halt, .printChr, .br, .dup] := fun {x} hx => by
    have nx := mover_ne hx
    have xa : x ≠ a := fun e => nx.2.2.2.2.2.2.2.2 (e ▸ ma)
    have xb : x ≠ b := fun e => nx.2.2.2.2.2.2.2.2 (e ▸ mb)
    simp [nx, xa, xb]
  have mq : Mover (.sel 21) := .inl ⟨21, rfl⟩
  have hq : Uses src (.sel 21) := by
    apply Classical.byContradiction
    intro hq
    obtain ⟨x, y, hxy, hx, hy, ux, uy⟩ := two_movers h hc hq
    have := ((hu.cons (nm hy) (mover_ne hy).1 uy).cons (fun h => (List.mem_cons.1 h).elim hxy (nm hx)) (mover_ne hx).1 ux).count
    simp at this; omega
  have ex := (hu.cons (nm mq) (by decide) hq).exact h8
  have hab : a ≠ b := by have := hu.1; simp at this; exact this.1.1
  have hm : ∀ x, Maker x → Uses src x → x = a ∨ x = b := fun x hx ux => by
    have nx := maker_ne hx
    have ns : x ≠ .sel 21 := fun e => (mover_ne mq).2.2.2.2.2.2.2.2 (e ▸ hx)
    have := ex.2 x ux
    simpa [nx, ns] using this
  have ua := ex.1 a (by simp); have ub := ex.1 b (by simp)
  rcases need_as h hr ma mb hab hm with e | e
  · exact ⟨a, b, e, pairA h hr e mb ub hm, ex.perm fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> rintro (h | h | h | h) <;> simp [h]⟩
  · exact ⟨b, a, e, pairA h hr e ma ua fun x h1 h2 => (hm x h1 h2).symm, ex.perm fun x => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> rintro (h | h | h | h) <;> simp [h]⟩

theorem not_mem_six' {o x : Op} (ho : o ∈ arith) (hx : Mover x) : x ∉ [o, .readChr, .halt, .printChr, .br, .dup] := by
  have n := mover_ne hx
  have h2 : x ≠ o := fun e => n.2.2.2.2.2.2.2.2 (.inl (e ▸ ho))
  simp [n, h2]

theorem case_b (h : Solves wrap64 src) (h8 : hangulCount src ≤ 8) (hr : Uses src .readChr) (hq : ¬ Uses src (.sel 21)) : CaseB src := by
  have hc : hangulCount src ≤ 2^20 := Nat.le_trans h8 (by decide)
  obtain ⟨o, ho, uo⟩ := need_arith h
  have no := arith_ne ho
  obtain ⟨x, y, hxy, hx, hy, ux, uy⟩ := two_movers h hc hq
  have six : Has src [o, .readChr, .halt, .printChr, .br, .dup] := ((need_four h).cons (by decide) (by decide) hr).cons (by simp [no]) no.1 uo
  have ex := ((six.cons (not_mem_six' ho hy) (mover_ne hy).1 uy).cons (fun h => (List.mem_cons.1 h).elim hxy (not_mem_six' ho hx)) (mover_ne hx).1 ux).exact h8
  have mv : ∀ z, Mover z → Uses src z → z = x ∨ z = y := fun z hz uz => by
    rcases ex.2 z uz with e | e
    · exact absurd e (mover_ne hz).1
    · rcases List.mem_cons.1 e with e | e
      · exact .inl e
      · rcases List.mem_cons.1 e with e | e
        · exact .inr e
        · exact absurd e (not_mem_six' ho hz)
  have swap := ex.perm (L' := y :: x :: [o, .readChr, .halt, .printChr, .br, .dup]) fun x => by
    simp only [List.mem_cons]; constructor <;> rintro (h | h | h) <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)
  -- 고르는 것 하나, 옮기는 것 하나
  have sm : ∀ i j, (∀ z, Mover z → Uses src z → z = .sel i ∨ z = .mov j) → Uses src (.sel i) → i ≠ 0 ∧ j = i := by
    intro i j hz ui
    have hi : i ≠ 21 := fun e => hq (e ▸ ui)
    have stk : ∀ src', Solves wrap64 src' → hangulCount src' ≤ 2^20 → (∀ z, Mover z → Uses src' z → z = .sel i ∨ i = 0 ∧ z = .mov j ∨ z = .mov 0) → False := by
      intro src' h' hc' hz'
      refine theorem_S (t := i) hi (fun k => ?_) hc' h'
      rcases fetch_uses src' k with e | e
      · rw [e]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
      · refine ⟨fun m hm => ?_, fun m hm => ?_⟩
        · rcases hz' _ (.inl ⟨m, rfl⟩) (hm ▸ e) with e | ⟨_, e⟩ | e <;> cases e; rfl
        · rcases hz' _ (.inr ⟨m, rfl⟩) (hm ▸ e) with e | ⟨e, _⟩ | e
          · cases e
          · exact .inl e
          · cases e; exact .inr rfl
    apply Classical.byContradiction
    intro hn
    by_cases h0 : i = 0
    · exact stk src h hc fun z h1 h2 => (hz z h1 h2).imp id fun e => .inl ⟨h0, e⟩
    by_cases hj0 : j = 0
    · subst hj0; exact stk src h hc fun z h1 h2 => (hz z h1 h2).imp id .inr
    have hj : j ≠ i ∧ j ≠ 0 := ⟨fun e => hn ⟨h0, e⟩, hj0⟩
    have us : ¬ Uses src (.sel j) := fun u => by
      rcases hz _ (.inl ⟨j, rfl⟩) u with e | e <;> cases e; exact hj.1 rfl
    refine stk _ (Trash.solves_tr h hj.2 us) (by rw [Trash.count_tr]; exact hc) fun z h1 h2 => ?_
    rcases Trash.uses_tr h2 with e | ⟨e, u⟩
    · subst e; exact absurd h1 (by rintro (⟨_, e⟩ | ⟨_, e⟩) <;> cases e)
    · exact .inl ((hz z h1 u).resolve_right e)
  have tp : ∀ i, i ≠ 0 ∧ i ≠ 21 → Exactly src [.sel i, .mov i, o, .readChr, .halt, .printChr, .br, .dup] → o ∈ [Op.add, .sub, .mul, .mod] := fun i hi ex => by
    have hok : ∀ k, Otp o i (fetch (rows src) k) := fun k => by
      rcases fetch_uses src k with e | e
      · exact .inl e
      · rcases ex.2 _ e with e | e
        · exact .inl e
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
          unfold Otp; rcases e with e | e | e | e | e | e | e | e <;> simp [e]
    simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with e | e | e | e | e | e <;> subst e <;> first
      | (simp; done)
      | exact (tape_cmp hi hok h).elim
      | exact (tape_div nice_wrap64.small hi hok h).elim
  rcases hx with ⟨i, e⟩ | ⟨i, e⟩ <;> rcases hy with ⟨j, e'⟩ | ⟨j, e'⟩ <;> subst e e'
  · refine ⟨o, ho, i, .sel j, fun e => hq (e ▸ ux), .inl ⟨j, fun e => hxy (e ▸ rfl), fun e => hq (e ▸ uy), rfl, ?_⟩, ex⟩
    have hok : ∀ k, Osr o i j (fetch (rows src) k) := fun k => by
      rcases fetch_uses src k with e | e
      · exact .inl e
      · rcases ex.2 _ e with e | e
        · exact .inl e
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
          unfold Osr; rcases e with e | e | e | e | e | e | e | e <;> simp [e]
    have i21 : i ≠ 21 := fun e => hq (e ▸ ux)
    have j21 : j ≠ 21 := fun e => hq (e ▸ uy)
    simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with e | e | e | e | e | e <;> subst e <;> first
      | (simp; done)
      | exact (rack_cmp i21 j21 hok h).elim
      | exact (rack_div nice_wrap64.small i21 j21 hok h).elim
      | exact (rack_mod nice_wrap64.small i21 j21 hok h).elim
  · obtain ⟨h0, e⟩ := sm i j mv ux
    exact ⟨o, ho, i, .mov j, fun e => hq (e ▸ ux), .inr ⟨h0, by rw [e], tp i ⟨h0, fun e => hq (e ▸ ux)⟩ (e ▸ ex)⟩, ex⟩
  · obtain ⟨h0, e⟩ := sm j i (fun z h1 h2 => (mv z h1 h2).symm) uy
    exact ⟨o, ho, j, .mov i, fun e => hq (e ▸ uy), .inr ⟨h0, by rw [e], tp j ⟨h0, fun e => hq (e ▸ uy)⟩ (e ▸ swap)⟩, swap⟩
  · refine (theorem_S (t := 0) (by decide) (fun k => ?_) hc h).elim
    rcases fetch_uses src k with e | e
    · rw [e]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · refine ⟨fun m hm => ?_, fun _ _ => .inl rfl⟩
      rcases mv _ (.inl ⟨m, rfl⟩) (hm ▸ e) with e | e <;> cases e

theorem case_cde (h : Solves wrap64 src) (h8 : hangulCount src ≤ 8) (hr : Uses src .readChr) (hq : Uses src (.sel 21)) : CaseC src ∨ CaseD src ∨ CaseE src := by
  have hc : hangulCount src ≤ 2^20 := Nat.le_trans h8 (by decide)
  obtain ⟨o, ho, uo⟩ := need_arith h
  have no := arith_ne ho
  have ns : o ≠ .sel 21 := by intro e; subst e; simp [arith] at ho
  have hL : Has src (L7 o) := (((need_four h).cons (by decide) (by decide) hr).cons (by decide) (by decide) hq).cons (by simp [no, ns]) no.1 uo
  have okL : ∀ A : List Op, o ∈ A → ∀ x ∈ L7 o, Okay A x := by
    intro A hA x hx
    simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold Okay
    rcases hx with e | e | e | e | e | e | e <;> subst e <;> simp [hA, ho]
  have okA : ∀ (src : List Char) (A : List Op) (P : Op → Prop), (∀ x, Uses src x → x = .nop ∨ x ∈ L7 o ∨ P x) → o ∈ A → (∀ x, P x → Okay A x) → ∀ k, Okay A (fetch (rows src) k) := by
    intro src A P hP hA hx k
    rcases fetch_uses src k with e | e
    · exact .inl e
    · rcases hP _ e with e | e | e
      · exact .inl e
      · exact okL A hA _ e
      · exact hx _ e
  -- 산술이 o 하나뿐이고 나머지가 단순할 때
  have one : ∀ src : List Char, Solves wrap64 src → hangulCount src ≤ 8 → (∀ x, Uses src x → x = .nop ∨ x ∈ L7 o ∨ x = .pop ∨ x = .mov 0) →
      o = .add ∨ o = .sub ∧ Twice src .dup := by
    intro src h hc hP
    have ok := fun A hA => okA src A (fun x => x = .pop ∨ x = .mov 0) hP hA fun x e => by rcases e with e | e <;> unfold Okay <;> simp [e]
    have ho' := ho
    simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho'
    rcases ho' with e | e | e | e | e | e <;> subst e
    · exact .inl rfl
    · exact absurd h (no_mul nice_wrap64.small nice_wrap64.four src fun k => .inl (ok _ (by simp) k))
    · exact .inr ⟨rfl, sub_twice h hc fun k => .inl (ok [.sub] (by simp) k)⟩
    all_goals exact absurd h (no_shrink nice_wrap64.small src fun k => .inl (ok _ (by simp) k))
  by_cases hx : ∃ x, x ≠ .nop ∧ x ∉ L7 o ∧ Uses src x
  · obtain ⟨x, h1, h2, h3⟩ := hx
    have ex := (hL.cons h2 h1 h3).exact h8
    by_cases ha : x ∈ arith
    · -- 산술 두 가지
      have hxo : x ≠ o := fun e => h2 (by simp [L7, e])
      right; left
      by_cases h4 : o ∈ [Op.add, .sub, .mul]
      · exact ⟨o, h4, x, ha, hxo, ex⟩
      by_cases h5 : x ∈ [Op.add, .sub, .mul]
      · exact ⟨x, h5, o, ho, hxo.symm, ex.perm fun y => by simp only [L7, List.mem_cons]; constructor <;> rintro (h | h | h) <;> first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr h)⟩
      · exfalso
        have sh : ∀ y ∈ arith, y ∉ [Op.add, .sub, .mul] → y ∈ [Op.div, .mod, .cmp] := by decide
        exact no_shrink nice_wrap64.small src (fun k => .inl ((okA src _ (· = x) (fun y uy => (ex.2 y uy).imp id fun e => (List.mem_cons.1 e).symm) (sh o ho h4)
          (fun y e => by subst e; unfold Okay; simp only [sh _ ha h5, ha, true_and, true_or, or_true]) k).mono fun h => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h <;> simp [h])) h
    · by_cases hp : x = .pop
      · subst hp
        left
        rcases one src h h8 fun y uy => (ex.2 y uy).imp id fun e => (List.mem_cons.1 e).symm.imp id .inl with rfl | ⟨rfl, tw⟩
        · exact .inl (.inr (.inl ex))
        · exact (not_twice (L := .pop :: L7 .sub) (by decide) (fun y hy => ⟨fun e => by subst e; revert hy; decide, ex.1 y hy⟩) h8 (by decide) tw).elim
      · by_cases hj : ∃ j, j ≠ 0 ∧ j ≠ 21 ∧ x = .mov j
        · obtain ⟨j, h0, h21, rfl⟩ := hj
          have us : ¬ Uses src (.sel j) := fun u => by
            rcases ex.2 _ u with e | e
            · cases e
            · have : Op.sel j ≠ o := fun e => by subst e; simp [arith] at ho
              simp [L7, this, h21] at e
          have := one _ (Trash.solves_tr h h0 us) (by rw [Trash.count_tr]; exact h8) fun y uy => by
            rcases Trash.uses_tr uy with e | ⟨e, u⟩
            · exact .inr (.inr (.inl e))
            · exact (ex.2 y u).imp id fun e' => .inl ((List.mem_cons.1 e').resolve_left e)
          left
          rcases this with rfl | ⟨rfl, tw⟩
          · exact .inl (.inr (.inr ⟨j, h0, h21, ex⟩))
          · exact (not_twice (L := .mov j :: L7 .sub) (by simp [L7]) (fun y hy => ⟨fun e => by subst e; simp [L7] at hy, ex.1 y hy⟩) h8 (by simp [L7]) (twice_tr tw)).elim
        · refine .inr (.inr ⟨o, ho, x, ?_, ex⟩)
          -- 산술이 다·타 가 아니면 상수, 방, 망 은 도움이 되지 않는다
          have okx : ∀ A, o ∈ A → x ∈ A → (∃ n, x = .push n) ∨ x = .readNum ∨ x = .printNum → ∀ k, Okx A (fetch (rows src) k) := fun A h1 h2 h3 k => by
            rcases fetch_uses src k with e | e
            · exact .inl (.inl e)
            · rcases ex.2 _ e with e | e
              · exact .inl (.inl e)
              · rcases List.mem_cons.1 e with e | e
                · rcases h3 with ⟨n, h3⟩ | h3 | h3
                  · exact .inr (.inl ⟨n, e.trans h3, by rw [e]; exact h2⟩)
                  · exact .inr (.inr (.inl ⟨e.trans h3, by rw [e]; exact h2⟩))
                  · exact .inr (.inr (.inr ⟨e.trans h3, by rw [e]; exact h2⟩))
                · exact .inl (okL A h1 _ e)
          cases x with
          | push n =>
            have hn := push_range h3
            refine .inl ⟨n, hn, rfl, ?_⟩
            simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho hn
            rcases ho with e | e | e | e | e | e <;> subst e
            · exact .inl rfl
            · refine .inr (.inr ⟨rfl, ?_⟩)
              rcases hn with e | e | e | e | e | e | e | e | e <;> subst e <;> first
                | (simp; done)
                | exact absurd h (no_mul nice_wrap64.small nice_wrap64.four src (okx _ (by simp) (by simp) (.inl ⟨_, rfl⟩)))
            · exact .inr (.inl rfl)
            all_goals exact absurd h (no_shrink nice_wrap64.small src (okx _ (by simp) (by rcases hn with e | e | e | e | e | e | e | e | e <;> subst e <;> simp) (.inl ⟨_, rfl⟩)))
          | readNum =>
            refine .inr (.inr (.inl ⟨rfl, ?_⟩))
            simp only [arith, List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with e | e | e | e | e | e <;> subst e
            · exact .inl rfl
            · exact absurd h (no_mul nice_wrap64.small nice_wrap64.four src (okx _ (by simp) (by simp) (.inr (.inl rfl))))
            · exact .inr rfl
            all_goals exact absurd h (no_shrink nice_wrap64.small src (okx _ (by simp) (by simp) (.inr (.inl rfl))))
          | printNum =>
            refine .inr (.inr (.inr (.inl ⟨rfl, fun e => ?_, fun e => ?_⟩)))
            · subst e; exact absurd h (no_cmp_num src (okx _ (by simp) (by simp) (.inr (.inr rfl))))
            · subst e
              refine not_twice (L := .printNum :: L7 .sub) (by decide) (fun y hy => ⟨fun e => by subst e; revert hy; decide, ex.1 y hy⟩) h8 (by decide) (sub_twice h h8 fun k => ?_)
              rcases fetch_uses src k with e | e
              · exact .inl (.inl e)
              · rcases ex.2 _ e with e | e
                · exact .inl (.inl e)
                · rcases List.mem_cons.1 e with e | e
                  · exact .inr e
                  · exact .inl (okL _ (by simp) _ e)
          | swap =>
            refine .inr (.inl ⟨rfl, fun e => ?_, fun e => ?_⟩) <;> subst e
            · refine no_cmp_swap h (Nat.le_trans h8 (by decide)) fun k => ?_
              rcases fetch_uses src k with e | e
              · exact .inl e
              · rcases ex.2 _ e with e | e
                · exact .inl e
                · simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at e
                  unfold Ocw; rcases e with e | e | e | e | e | e | e | e <;> simp [e]
            · refine no_mod_swap h (Nat.le_trans h8 (by decide)) fun k => ?_
              rcases fetch_uses src k with e | e
              · exact .inl e
              · rcases ex.2 _ e with e | e
                · exact .inl e
                · simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at e
                  unfold Omw; rcases e with e | e | e | e | e | e | e | e <;> simp [e]
          | sel j =>
            refine .inr (.inr (.inr (.inr (.inl ⟨j, fun e => h2 (by simp [L7, e]), rfl, fun e => ?_, fun e => ?_⟩)))) <;> subst e
            · refine no_cmp_shelf (j := j) (fun k => ?_) h
              rcases fetch_uses src k with e | e
              · exact .inl e
              · rcases ex.2 _ e with e | e
                · exact .inl e
                · simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at e
                  unfold Osh; rcases e with e | e | e | e | e | e | e | e <;> simp [e]
            · refine no_mod_shelf (j := j) nice_wrap64.small (fun k => ?_) h
              rcases fetch_uses src k with e | e
              · exact .inl e
              · rcases ex.2 _ e with e | e
                · exact .inl e
                · simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at e
                  unfold Osm; rcases e with e | e | e | e | e | e | e | e <;> simp [e]
          | mov j =>
            by_cases h0 : j = 0
            · subst h0
              rcases one src h h8 fun y uy => (ex.2 y uy).imp id fun e => (List.mem_cons.1 e).symm.imp id .inr with rfl | ⟨rfl, tw⟩
              · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
              · exact (not_twice (L := .mov 0 :: L7 .sub) (by decide) (fun y hy => ⟨fun e => by subst e; revert hy; decide, ex.1 y hy⟩) h8 (by decide) tw).elim
            · by_cases h21 : j = 21
              · subst h21; exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))
              · exact absurd ⟨j, h0, h21, rfl⟩ hj
          | _ => first | (simp; done) | exact absurd rfl hp | exact absurd rfl h1 | exact absurd (by decide) ha | exact absurd (by simp [L7]) h2
  · have ex : Exactly src (L7 o) := ⟨fun y hy => (hL.2 y hy).2, fun y uy => by
      apply Classical.byContradiction; intro hn; exact hx ⟨y, fun e => hn (.inl e), fun e => hn (.inr e), uy⟩⟩
    left
    rcases one src h h8 fun y uy => (ex.2 y uy).imp id .inl with rfl | ⟨rfl, tw⟩
    · exact .inl (.inl ex)
    · refine .inr ⟨ex, tw, sub_slide h h8 (fun k => (okA src _ (fun _ => False) (fun y uy => (ex.2 y uy).imp id .inl) (by simp) (fun _ e => e.elim) k).no fun e => by
      have := ex.2 _ ((fetch_uses src k).resolve_left (by rw [e]; decide)); rw [e] at this; simp [L7] at this) fun y hy => ex.1 y ?_⟩
      revert hy; simp only [L7, List.mem_cons, List.not_mem_nil, or_false]
      rintro (e | e | e | e | e | e) <;> simp [e]

/-- **8자 이하의 풀이가 있다면 다섯 가지 가운데 하나이다.** -/
theorem eight_cases (h : Solves wrap64 src) (h8 : hangulCount src ≤ 8) : CaseA src ∨ CaseB src ∨ CaseC src ∨ CaseD src ∨ CaseE src := by
  by_cases hr : Uses src .readChr
  · by_cases hq : Uses src (.sel 21)
    · exact .inr (.inr (case_cde h h8 hr hq))
    · exact .inr (.inl (case_b h h8 hr hq))
  · exact .inl (case_a h h8 hr)

end Aheui
#print axioms Aheui.eight_cases
