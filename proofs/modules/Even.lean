import Shelf
/-! # `밯` 과 `망` 이 없고 모두 짝수이면 홀수 글자를 찍을 수 없다 -/
namespace Aheui
open Wall

/-- 수로만 읽는 입력 `2⏎10⏎12⏎` 의 남은 것 -/
def ev3 : List (List Char) := ["2\n10\n12\n".toList, "10\n12\n".toList, "12\n".toList, []]
/-- `밯` `망` 과 `나` `자`, 홀수 상수는 쓰지 않는다. -/
def Oev (o : Op) : Prop := o ≠ .readChr ∧ o ≠ .printNum ∧ o ≠ .div ∧ o ≠ .cmp ∧ ∀ n, o = .push n → n % 2 = 0

theorem even_no {g : List (List Char)} (hok : ∀ k, Oev (fetch g k)) : ∀ n k m T, (∀ s, ∀ v ∈ m.sto s, v % 2 = 0) → m.last % 2 = 0 → m.inp ∈ ev3 → eval wrap64 g n k m = some T → '1' ∉ T := by
  intro n; induction n with
  | zero => intro k m T _ _ _ h; cases h
  | succ n ih =>
    intro k m T hs hl hi h
    have go : ∀ {f o m'}, exec wrap64 (fetch g k) m = .ok f o m' → '1' ∉ o → (∀ s, ∀ v ∈ m'.sto s, v % 2 = 0) → m'.last % 2 = 0 → m'.inp ∈ ev3 → '1' ∉ T := fun e h0 h1 h2 h3 => by
      simp only [eval, e] at h
      obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
      rw [← e3]; exact fun hm => (List.mem_append.1 hm).elim h0 (ih _ _ _ h1 h2 h3 e2)
    have n0 : ('1' : Char) ∉ ([] : List Char) := by simp
    have st : ∀ {m : Mem} {i l}, (∀ s, ∀ v ∈ m.sto s, v % 2 = 0) → (∀ v ∈ l, v % 2 = 0) → ∀ s, ∀ v ∈ (m.set i l).sto s, v % 2 = 0 := fun {m i l} h1 h2 s v hv => by
      have hv : v ∈ (if s = i then l else m.sto s) := hv
      split at hv
      · exact h2 v hv
      · exact h1 s v hv
    have insr : ∀ {i v l}, v % 2 = 0 → (∀ x ∈ l, x % 2 = 0) → ∀ x ∈ ins i v l, x % 2 = 0 := fun {i v l} h1 h2 x hx => by
      rcases in_ins.1 hx with q | q
      · rw [q]; exact h1
      · exact h2 x q
    have psh : ∀ {m : Mem} {i v}, (∀ s, ∀ v ∈ m.sto s, v % 2 = 0) → m.last % 2 = 0 → v % 2 = 0 → (∀ s, ∀ x ∈ (m.push i v).sto s, x % 2 = 0) ∧ (m.push i v).last % 2 = 0 := fun {m i v} h1 h2 h3 =>
      ⟨st h1 (insr h3 (h1 i)), by show (if i = 27 then v else m.last) % 2 = 0; split; exact h3; exact h2⟩
    have wr : ∀ v : Int, v % 2 = 0 → wrap64 v % 2 = 0 := fun v h => by unfold wrap64; omega
    have two : ∀ f : Int → Int → Option Int, exec wrap64 (fetch g k) m = bin f m → (∀ a b v, a % 2 = 0 → b % 2 = 0 → f b a = some v → v % 2 = 0) → '1' ∉ T := fun f e hf => by
      rcases hc : m.sto m.sel with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact go (f := false) (by rw [e]; simp only [bin, hc]) n0 hs hl hi
      · exact go (f := false) (by rw [e]; simp only [bin, hc]) n0 hs hl hi
      · cases hv : f b a with
        | none => simp only [eval, e, bin, hc, hv] at h; cases h
        | some v =>
          have hm := fun x hx => hs m.sel x (hc ▸ hx)
          exact go (f := true) (m' := m.set m.sel (ins m.sel v l)) (by rw [e]; simp only [bin, hc, hv]) n0 (st hs (insr (hf a b v (hm a (by simp)) (hm b (by simp)) hv) fun x hx => hm x (by simp [hx]))) hl hi
    have O := hok k
    unfold Oev at O
    cases e : fetch g k <;> rw [e] at O go two
    case readChr => exact absurd rfl O.1
    case printNum => exact absurd rfl O.2.1
    case div => exact absurd rfl O.2.2.1
    case cmp => exact absurd rfl O.2.2.2.1
    case nop => exact go (f := true) rfl n0 hs hl hi
    case halt => simp only [eval, e, exec] at h; cases h; exact n0
    case add => exact two (fun b a => some (wrap64 (b + a))) rfl fun a b v ha hb h => by cases h; exact wr _ (by omega)
    case sub => exact two (fun b a => some (wrap64 (b - a))) rfl fun a b v ha hb h => by cases h; exact wr _ (by omega)
    case mul => exact two (fun b a => some (wrap64 (b * a))) rfl fun a b v ha hb h => by cases h; exact wr _ (by rw [Int.mul_emod, hb]; simp)
    case mod => exact two (fun b a => if a = 0 then none else some (wrap64 (b.fmod a))) rfl fun a b v ha hb h => by
                  have h : (if a = 0 then none else some (wrap64 (b.fmod a))) = some v := h
                  split at h
                  · cases h
                  · cases h; refine wr _ ?_
                    rw [Int.fmod_def]
                    have : (a * b.fdiv a) % 2 = 0 := by rw [Int.mul_emod, ha]; simp
                    omega
    case push n => have := psh (i := m.sel) (v := (n : Int)) hs hl (by have := O.2.2.2.2 n rfl; omega); exact go (f := true) rfl n0 this.1 this.2 hi
    case sel i => exact go (f := true) (m' := { m with sel := i }) rfl n0 hs hl hi
    case readNum =>
      have key : ∀ i ∈ ev3, match parseNum i with | none => True | some (v, r) => v % 2 = 0 ∧ r ∈ ev3 := by
        intro i hi
        simp only [ev3, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with r | r | r | r <;> subst r
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · exact ⟨by decide, by decide⟩
        · trivial
      have := key _ hi
      rcases hp : parseNum m.inp with _ | ⟨v, r⟩ <;> rw [hp] at this
      · simp only [eval, e, exec, hp] at h; cases h
      · have p := psh (m := { m with inp := r }) (i := m.sel) (v := v) hs hl this.1
        exact go (f := true) (m' := { m with inp := r }.push m.sel v) (by simp only [exec, hp]) n0 p.1 p.2 this.2
    all_goals rcases hc : m.sto m.sel with _ | ⟨a, l⟩
    case br.nil | pop.nil | printChr.nil | dup.nil | swap.nil | mov.nil => exact go (f := false) (by simp only [exec, hc]) n0 hs hl hi
    all_goals
      have hm := fun x hx => hs m.sel x (hc ▸ hx)
      have ha := hm a (by simp)
      have hr : ∀ x ∈ l, x % 2 = 0 := fun x hx => hm x (by simp [hx])
    case br.cons => exact go (f := decide (a ≠ 0)) (m' := m.set m.sel l) (by simp only [exec, hc]) n0 (st hs hr) hl hi
    case pop.cons => exact go (f := true) (m' := m.set m.sel l) (by simp only [exec, hc]) n0 (st hs hr) hl hi
    case printChr.cons =>
      refine go (f := true) (o := [chr a]) (m' := m.set m.sel l) (by simp only [exec, hc]) (fun q => ?_) (st hs hr) hl hi
      have := chr_code (v := a) (c := '1') (by decide) (List.mem_singleton.1 q).symm
      have z : (('1' : Char).toNat : Int) = 49 := by decide
      omega
    case dup.cons =>
      refine go (f := true) (m' := m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l)) (by simp only [exec, hc]) n0 (st hs fun x hx => ?_) hl hi
      rcases List.mem_cons.1 hx with q | q
      · split at q
        · rw [q]; exact hl
        · rw [q]; exact ha
      · exact hm x q
    case mov.cons i =>
      have p := psh (m := m.set m.sel l) (i := i) (v := a) (st hs hr) hl ha
      exact go (f := true) (m' := (m.set m.sel l).push i a) (by simp only [exec, hc]) n0 p.1 p.2 hi
    case swap.cons =>
      rcases l with _ | ⟨b, l⟩
      · exact go (f := false) (by simp only [exec, hc]) n0 hs hl hi
      · refine go (f := true) (m' := m.set m.sel (b :: a :: l)) (by simp only [exec, hc]) n0 (st hs fun x hx => hm x ?_) hl hi
        simp only [List.mem_cons] at hx ⊢; rcases hx with q | q | q <;> simp [q]

/-- **`밯` 과 `망` 을 쓰지 않고 산술이 `다`·`타`·`따`·`라` 이고 상수가 짝수이면, 다른 명령을 무엇이든 써도 풀이가 아니다.** 글자 수에도 배치에도 조건이 없다. -/
theorem no_even {src : List Char} (hok : ∀ k, Oev (fetch (rows src) k)) : ¬ Solves wrap64 src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [10, 12] (by unfold Valid; decide)
  refine even_no hok n start (mem0 [10, 12]) T (fun s v h => by cases h) (by decide) (by decide) e ?_
  have hs : text (sort [10, 12]) = "10\n12".toList ++ ['\n'] := by decide
  rcases a with a | a <;> rw [hs] at a
  · rw [a]; decide
  · rw [List.append_cancel_right a]; decide


/-- 무한 정밀도에서도 산술이 `따` 하나뿐이면 풀이가 아니다. -/
theorem no_mul_any_id {src : List Char} (hok : ∀ k, Omu (fetch (rows src) k)) : ¬ Solves id src := no_mul_any (fun h => h) hok

end Aheui
#print axioms Aheui.no_even
#print axioms Aheui.no_mul_any_id
