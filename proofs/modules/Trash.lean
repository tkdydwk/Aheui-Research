import Echo
/-! # 버리는 `ㅆ` 은 `마` 와 같다
  한 번도 고르지 않는 저장 공간 j 로 옮기는 `ㅆ` 은 값을 버리는 것과 같으므로, `마` 로 바꾸어도 풀이이다. 배치와 글자 수는 그대로이다. -/
namespace Aheui.Trash

/-! ### 글자마다 바꾸기 -/
section
variable {f : Char → Char} (hf : ∀ c, f c = '\n' ↔ c = '\n')

include hf in
theorem rows_map : ∀ src : List Char, rows (src.map f) = (rows src).map (List.map f) := by
  intro src; induction src with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, rows, hf]
    split
    · rw [ih]; rfl
    · rw [ih]; cases rows cs <;> rfl

theorem cell_map (g : List (List Char)) (r c) : cellAt (g.map (List.map f)) r c = (cellAt g r c).map f := by
  unfold cellAt
  rw [List.getElem?_map]
  cases g[r]? <;> simp

theorem adv_map (g : List (List Char)) (r c d s) : advance (g.map (List.map f)) r c d s = advance g r c d s := by
  have h1 : ∀ m, (g.map (List.map f)).foldl (fun m l => max m l.length) m = g.foldl (fun m l => max m l.length) m := by
    intro m; rw [List.foldl_map]; simp
  have h2 : ((g.map (List.map f)).getD r []).length = (g.getD r []).length := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases g[r]? <;> simp
  have h3 : ∀ g : List (List Char), (g.map (List.map f)).findIdx (fun l => decide (c < l.length)) = g.findIdx (fun l => decide (c < l.length)) := by
    intro g; induction g with
    | nil => rfl
    | cons a g ih => simp only [List.map_cons, List.findIdx_cons, ih, List.length_map]
  unfold advance
  simp only [h1, h2, h3, ← List.map_reverse, List.length_map]

theorem count_map (hh : ∀ c, isHangul (f c) = isHangul c) (src : List Char) : hangulCount (src.map f) = hangulCount src := by
  unfold hangulCount
  induction src with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.filter_cons, hh]; split <;> simp [ih]

/-- 모음을 지키는 바꾸기는 이동을 바꾸지 않는다. -/
theorem next_map (ht : ∀ c d s, turn (f c) d s = turn c d s) (g : List (List Char)) (k b) : next (g.map (List.map f)) k b = next g k b := by
  unfold next; rw [cell_map]
  cases cellAt g k.r k.c with
  | none => simp only [Option.map_none, adv_map]
  | some ch => simp only [Option.map_some, ht, adv_map]
end

/-! ### `ㅆ` 을 `마` 로 -/

/-- 같은 모음의 `마` -/
def ma (c : Char) : Char := Char.ofNat (0xAC00 + (6 * 588 + (c.toNat - 0xAC00) / 28 % 21 * 28))
theorem ma_nat (c : Char) : (ma c).toNat = 0xAC00 + (6 * 588 + (c.toNat - 0xAC00) / 28 % 21 * 28) := by
  apply toNat_ofNat
  have : (c.toNat - 0xAC00) / 28 % 21 < 21 := Nat.mod_lt _ (Nat.succ_pos 20)
  unfold Nat.isValidChar; omega
theorem ma_hangul (c : Char) : isHangul (ma c) = true := by
  have : (c.toNat - 0xAC00) / 28 % 21 < 21 := Nat.mod_lt _ (Nat.succ_pos 20)
  unfold isHangul; rw [ma_nat]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
theorem ma_op (c : Char) : opOf (ma c) = .pop := by
  have : (c.toNat - 0xAC00) / 28 % 21 < 21 := Nat.mod_lt _ (Nat.succ_pos 20)
  unfold opOf; rw [if_pos (ma_hangul c), ma_nat]
  have e1 : (0xAC00 + (6 * 588 + (c.toNat - 0xAC00) / 28 % 21 * 28) - 0xAC00) / 588 = 6 := by omega
  have e2 : (0xAC00 + (6 * 588 + (c.toNat - 0xAC00) / 28 % 21 * 28) - 0xAC00) % 28 = 0 := by omega
  rw [e1, e2]; rfl
theorem ma_turn {c : Char} (h : isHangul c = true) (d s) : turn (ma c) d s = turn c d s := by
  have : (c.toNat - 0xAC00) / 28 % 21 < 21 := Nat.mod_lt _ (Nat.succ_pos 20)
  unfold turn; rw [if_pos (ma_hangul c), if_pos h, ma_nat]
  generalize (c.toNat - 0xAC00) / 28 % 21 = v at *
  have e : (0xAC00 + (6 * 588 + v * 28) - 0xAC00) / 28 % 21 = v := by omega
  rw [e]

def tr (j : Nat) (c : Char) : Char := if opOf c = .mov j then ma c else c
theorem hangul_mov {c j} (h : opOf c = .mov j) : isHangul c = true := isHangul_of_op (by rw [h]; simp)
theorem tr_hangul (j c) : isHangul (tr j c) = isHangul c := by
  unfold tr; split
  · rename_i h; rw [ma_hangul, hangul_mov h]
  · rfl
theorem tr_turn (j c d s) : turn (tr j c) d s = turn c d s := by
  unfold tr; split
  · rename_i h; exact ma_turn (hangul_mov h) d s
  · rfl
theorem tr_op (j c) : opOf (tr j c) = if opOf c = .mov j then .pop else opOf c := by
  unfold tr; split
  · exact ma_op c
  · rfl
theorem tr_nl (j c) : tr j c = '\n' ↔ c = '\n' := by
  have hn : isHangul '\n' = false := by decide
  constructor
  · intro h
    have := tr_hangul j c; rw [h, hn] at this
    unfold tr at h; split at h
    · rename_i h'; rw [hangul_mov h'] at this; cases this
    · exact h
  · intro h; subst h; unfold tr; rw [if_neg]; rw [show opOf '\n' = .nop by decide]; simp

theorem fetch_tr (j : Nat) (src k) : fetch (rows (src.map (tr j))) k = if fetch (rows src) k = .mov j then .pop else fetch (rows src) k := by
  unfold fetch; rw [rows_map (tr_nl j), cell_map]
  cases cellAt (rows src) k.r k.c with
  | none => simp
  | some ch => exact tr_op j ch
theorem next_tr (j : Nat) (src k b) : next (rows (src.map (tr j))) k b = next (rows src) k b := by
  rw [rows_map (tr_nl j), next_map (tr_turn j)]
theorem uses_tr {j src x} (h : Uses (src.map (tr j)) x) : x = .pop ∨ x ≠ .mov j ∧ Uses src x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  rw [tr_op] at h; split at h
  · exact .inl h.symm
  · rename_i h'; subst h; exact .inr ⟨h', c', hc', rfl⟩

/-- 저장 공간 j 말고는 같다. -/
structure Off (j : Nat) (m m' : Mem) : Prop where
  sel : m'.sel = m.sel
  ne : m.sel ≠ j
  sto : ∀ i, i ≠ j → m'.sto i = m.sto i
  last : j ≠ 27 → m'.last = m.last
  inp : m'.inp = m.inp

theorem Off.set {j m m'} (h : Off j m m') (l : List Int) : Off j (m.set m.sel l) (m'.set m'.sel l) :=
  ⟨h.sel, h.ne, fun i hi => by simp only [Mem.set, h.sel]; split; rfl; exact h.sto i hi, h.last, h.inp⟩
theorem Off.push {j m m'} (h : Off j m m') (i : Nat) (hi : i ≠ j) (v : Int) : Off j (m.push i v) (m'.push i v) :=
  ⟨h.sel, h.ne, fun i' hi' => by simp only [Mem.push, Mem.set, h.sto i hi]; split; rfl; exact h.sto i' hi',
    fun hj => by simp only [Mem.push, h.last hj], h.inp⟩
theorem Off.inp' {j m m'} (h : Off j m m') (r : List Char) : Off j { m with inp := r } { m' with inp := r } := ⟨h.sel, h.ne, h.sto, h.last, rfl⟩

def Same (j : Nat) : Eff → Eff → Prop
  | .halt, .halt => True
  | .stuck, .stuck => True
  | .ok f o m, .ok f' o' m' => f = f' ∧ o = o' ∧ Off j m m'
  | _, _ => False

theorem exec_off {w j o m m'} (h : Off j m m') (hs : o ≠ .sel j) : Same j (exec w o m) (exec w (if o = .mov j then .pop else o) m') := by
  have e : m'.sto m'.sel = m.sto m.sel := by rw [h.sel, h.sto _ h.ne]
  cases hb : binFun w o with
  | some f =>
    have : o ≠ .mov j := by intro e; subst e; cases hb
    rw [if_neg this, exec_bin hb, exec_bin hb]; unfold bin; rw [e]
    cases m.sto m.sel with
    | nil => exact ⟨rfl, rfl, h⟩
    | cons a l => cases l with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons b l =>
        simp only
        cases f b a with
        | none => trivial
        | some v => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; have := h.set (ins m.sel v l); rwa [h.sel] at this
  | none =>
    cases o with
    | mov i =>
      by_cases hi : i = j
      · subst hi
        simp only [if_true, exec]; rw [e]
        cases m.sto m.sel with
        | nil => exact ⟨rfl, rfl, h⟩
        | cons a l =>
          refine ⟨rfl, rfl, ?_⟩
          have := h.set l
          exact ⟨this.sel, this.ne, fun x hx => by rw [this.sto x hx]; simp only [Mem.push, Mem.set]; rw [if_neg hx], fun h27 => by simp only [Mem.push]; rw [if_neg h27]; exact this.last h27, this.inp⟩
      · rw [if_neg (by simpa using hi)]; simp only [exec]; rw [e]
        cases m.sto m.sel with
        | nil => exact ⟨rfl, rfl, h⟩
        | cons a l => exact ⟨rfl, rfl, (h.set l).push i hi a⟩
    | add | sub | mul | div | mod | cmp => simp [binFun] at hb
    | nop => exact ⟨rfl, rfl, h⟩
    | halt => trivial
    | br | pop | printNum | printChr => simp only [exec, reduceCtorEq, if_false]; rw [e]; cases m.sto m.sel with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons a l => exact ⟨rfl, rfl, h.set l⟩
    | push n => simp only [exec, reduceCtorEq, if_false]; refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact h.push _ h.ne _
    | readNum => simp only [exec, reduceCtorEq, if_false]; rw [h.inp]; cases parseNum m.inp with
      | none => trivial
      | some x => refine ⟨rfl, rfl, ?_⟩; have := (h.inp' x.2).push _ h.ne x.1; simp only [h.sel] at this ⊢; exact this
    | readChr => simp only [exec, reduceCtorEq, if_false]; rw [h.inp]; cases m.inp with
      | nil => refine ⟨rfl, rfl, ?_⟩; rw [h.sel]; exact h.push _ h.ne _
      | cons c r => refine ⟨rfl, rfl, ?_⟩; have := (h.inp' r).push _ h.ne (c.toNat : Int); simp only [h.sel] at this ⊢; exact this
    | dup => simp only [exec, reduceCtorEq, if_false]; rw [e]; cases m.sto m.sel with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons a l =>
        refine ⟨rfl, rfl, ?_⟩
        have : (if m'.sel = 27 then m'.last else a) = if m.sel = 27 then m.last else a := by
          rw [h.sel]; split
          · rename_i h27; exact h.last fun e => h.ne (h27.trans e.symm)
          · rfl
        rw [this]; exact h.set _
    | swap => simp only [exec, reduceCtorEq, if_false]; rw [e]; cases m.sto m.sel with
      | nil => exact ⟨rfl, rfl, h⟩
      | cons a l => cases l with
        | nil => exact ⟨rfl, rfl, h⟩
        | cons b l => exact ⟨rfl, rfl, h.set _⟩
    | sel i => simp only [exec, reduceCtorEq, if_false]; exact ⟨rfl, rfl, rfl, fun e => hs (by rw [show i = j from e]), h.sto, h.last, h.inp⟩

theorem eval_off {w j src} (hs : ¬ Uses src (.sel j)) : ∀ n k m m', Off j m m' → eval w (rows (src.map (tr j))) n k m' = eval w (rows src) n k m := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k m m' h
    have := exec_off (w := w) (o := fetch (rows src) k) h (fun e => (fetch_uses src k).elim (fun e' => by rw [e] at e'; cases e') (fun e' => hs (e ▸ e')))
    simp only [eval, fetch_tr]
    generalize exec w (fetch (rows src) k) m = a at *
    generalize exec w _ m' = b at *
    cases a <;> cases b <;> simp only [Same] at this
    · rfl
    · rfl
    · obtain ⟨rfl, rfl, h'⟩ := this
      simp only [next_tr, ih _ _ _ h']

/-- 고르지 않는 j(기본 스택이 아님)로 옮기는 `ㅆ` 을 모두 `마` 로 바꾸어도 풀이이다. -/
theorem solves_tr {w j src} (h : Solves w src) (h0 : j ≠ 0) (hs : ¬ Uses src (.sel j)) : Solves w (src.map (tr j)) := fun xs hv => by
  obtain ⟨n, out, e, a⟩ := h xs hv
  exact ⟨n, out, (eval_off hs n start _ _ ⟨rfl, Ne.symm h0, fun _ _ => rfl, fun _ => rfl, rfl⟩).trans e, a⟩

theorem count_tr (j src) : hangulCount (src.map (tr j)) = hangulCount src := count_map (tr_hangul j) src

theorem one_tr {j src} (h : Echo.One (rows src)) : Echo.One (rows (src.map (tr j))) := fun k k' hk hk' => by
  have key : ∀ k, fetch (rows (src.map (tr j))) k = .br → fetch (rows src) k = .br := fun k h => by
    rw [fetch_tr] at h; split at h; cases h; exact h
  exact h k k' (key k hk) (key k' hk')
theorem slow_tr {j src} (h : Echo.Slow (rows src)) : Echo.Slow (rows (src.map (tr j))) := by
  have hr : ∀ k, Reach (rows (src.map (tr j))) k → Reach (rows src) k := by
    intro k hk
    induction hk with
    | st => exact .st
    | go _ hp ih =>
      rw [next_tr]; refine .go ih ?_
      rw [fetch_tr] at hp; split at hp
      · rename_i e; rw [e]; exact ⟨by simp, fun _ => ⟨by simp, by simp, by simp⟩⟩
      · exact hp
  intro k hk hb
  refine h k (hr k hk) ?_
  rw [fetch_tr] at hb; split at hb; cases hb; exact hb

end Aheui.Trash
#print axioms Aheui.Trash.solves_tr
