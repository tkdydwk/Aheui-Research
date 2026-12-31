import Early
import Wall
/-! # `자` 와 다른 저장 공간: 옮길 수 없으면 차례를 바꿀 수 없다
  산술이 `자` 뿐이고 `ㅆ` 이 없으면, 읽은 글자는 읽을 때 고른 저장 공간에 그대로 머문다. 스택은 거꾸로, 큐는 그대로 내보낸다.
  입력 `9⏎5⏎6⏎7⏎8⏎1⏎2⏎3⏎4⏎0⏎` 에서는 마지막의 `0` 을 읽기 전에 아무것도 찍을 수 없다. 그때 1~8 은 스택 둘과 큐 하나에 흩어져 있다.
  * 큐에 1~4 와 5~8 이 다 있으면 5~8 이 앞에 있어 막는다.
  * 아니면 네 숫자가 모두 스택 둘에 있고, 그중 한 스택에 든 두 숫자는 큰 것이 위에 있다. 통로(ㅎ)는 마지막에 넣은 값 하나를 더 기억하지만 그래도 하나가 모자란다. -/
namespace Aheui
open Wall

/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 자, 그리고 상 과 다른 곳 하나를 고르는 ㅅ -/
def Osh (j : Nat) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .cmp ∨ o = .sel 21 ∨ o = .sel j

/-- 한 걸음에 일어나는 일 -/
inductive Mv (j : Nat) (m : Mem) : List Char → Mem → Prop where
  | id : Mv j m [] m
  | sel {s} : s = 21 ∨ s = j → Mv j m [] { m with sel := s }
  | pop {a l} : m.sto m.sel = a :: l → Mv j m [] (m.set m.sel l)
  | pr {a l} : m.sto m.sel = a :: l → Mv j m [chr a] (m.set m.sel l)
  | rd {c r} : m.inp = c :: r → Mv j m [] ({ m with inp := r }.push m.sel (c.toNat : Int))
  | eof : m.inp = [] → Mv j m [] (m.push m.sel (-1))
  | dup {a l} : m.sto m.sel = a :: l → Mv j m [] (m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l))
  | cmp {a b l z} : m.sto m.sel = a :: b :: l → (z = 0 ∨ z = 1) → Mv j m [] (m.set m.sel (ins m.sel z l))

variable {w : Int → Int} {g : List (List Char)} {j : Nat}

/-- 끝까지 가는 실행은 멈추거나 한 걸음 간다. -/
theorem mv_of (hok : ∀ k, Osh j (fetch g k)) {n k m T} (h : eval w g (n+1) k m = some T) :
    T = [] ∨ ∃ o m' k' T', Mv j m o m' ∧ eval w g n k' m' = some T' ∧ T = o ++ T' := by
  have ok : ∀ {f o m'}, exec w (fetch g k) m = .ok f o m' → Mv j m o m' → T = [] ∨ ∃ o m' k' T', Mv j m o m' ∧ eval w g n k' m' = some T' ∧ T = o ++ T' := fun {f o m'} e hm => by
    simp only [eval, e] at h
    obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨o, m', _, x, hm, e2, e3.symm⟩
  rcases hok k with e | e | e | e | e | e | e | e | e | e
  · exact ok (by rw [e]; rfl) .id
  · simp only [eval, e, exec] at h; cases h; exact .inl rfl
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.pr hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.pop hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.pop hs)
  · rcases hs : m.inp with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.eof hs)
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.rd hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, l⟩
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, hs] <;> rfl) (.dup hs)
  · rcases hs : m.sto m.sel with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ok (by rw [e]; simp only [exec, bin, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, bin, hs] <;> rfl) .id
    · exact ok (by rw [e]; simp only [exec, bin, hs] <;> rfl) (.cmp hs (by split <;> simp))
  · exact ok (by rw [e]; rfl) (.sel (.inl rfl))
  · exact ok (by rw [e]; rfl) (.sel (.inr rfl))

theorem set_at {m : Mem} {i l s} : (m.set i l).sto s = if s = i then l else m.sto s := rfl
theorem push_at {m : Mem} {i v s} : (m.push i v).sto s = if s = i then ins i v (m.sto i) else m.sto s := rfl
theorem in_ins {i v x l} : x ∈ ins i v l ↔ x = v ∨ x ∈ l := by
  unfold ins; split <;> simp [or_comm]

/-- 한 걸음 뒤에 있는 값은 전에도 있었거나, 새로 읽었거나, 표(-1, 0, 1)이다. `last` 도 그렇다. -/
theorem Mv.mem {m o m'} (h : Mv j m o m') {s v} (hv : v ∈ m'.sto s) :
    v ∈ m.sto s ∨ (s = m.sel ∧ (v = -1 ∨ v = 0 ∨ v = 1 ∨ (∃ c r, m.inp = c :: r ∧ m'.inp = r ∧ v = c.toNat) ∨ m.sel = 27 ∧ v = m.last)) := by
  cases h with
  | id => exact .inl hv
  | sel => exact .inl hv
  | pop e =>
    rw [set_at] at hv; split at hv
    · rename_i h; subst h; exact .inl (by rw [e]; simp [hv])
    · exact .inl hv
  | pr e =>
    rw [set_at] at hv; split at hv
    · rename_i h; subst h; exact .inl (by rw [e]; simp [hv])
    · exact .inl hv
  | rd e =>
    rw [push_at] at hv; split at hv
    · rename_i h; subst h
      rcases in_ins.1 hv with q | q
      · exact .inr ⟨rfl, .inr (.inr (.inr (.inl ⟨_, _, e, rfl, q⟩)))⟩
      · exact .inl q
    · exact .inl hv
  | eof e =>
    rw [push_at] at hv; split at hv
    · rename_i h; subst h
      rcases in_ins.1 hv with q | q
      · exact .inr ⟨rfl, .inl q⟩
      · exact .inl q
    · exact .inl hv
  | dup e =>
    rw [set_at] at hv; split at hv
    · rename_i h; subst h
      rcases List.mem_cons.1 hv with q | q
      · split at q
        · exact .inr ⟨rfl, .inr (.inr (.inr (.inr ⟨‹_›, q⟩)))⟩
        · exact .inl (by rw [e]; simp [q])
      · exact .inl (by rw [e]; exact q)
    · exact .inl hv
  | cmp e hz =>
    rw [set_at] at hv; split at hv
    · rename_i h; subst h
      rcases in_ins.1 hv with q | q
      · exact .inr ⟨rfl, by omega⟩
      · exact .inl (by rw [e]; simp [q])
    · exact .inl hv
theorem Mv.last {m o m'} (h : Mv j m o m') : m'.last = m.last ∨ m'.last = -1 ∨ m.sel = 27 ∧ ∃ c r, m.inp = c :: r ∧ m'.inp = r ∧ m'.last = c.toNat := by
  cases h with
  | rd e =>
    show (if m.sel = 27 then _ else _) = _ ∨ (if m.sel = 27 then _ else _) = _ ∨ _
    split
    · exact .inr (.inr ⟨‹_›, _, _, e, rfl, if_pos ‹_›⟩)
    · exact .inl rfl
  | eof e =>
    show (if m.sel = 27 then _ else _) = _ ∨ (if m.sel = 27 then _ else _) = _ ∨ _
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  | _ => exact .inl rfl
theorem Mv.inp {m o m'} (h : Mv j m o m') : m'.inp = m.inp ∨ ∃ c, m.inp = c :: m'.inp := by
  cases h with
  | rd e => exact .inr ⟨_, e⟩
  | _ => exact .inl rfl

/-- 없어진 글자는 다시 나오지 않는다. -/
theorem gone_m (hok : ∀ k, Osh j (fetch g k)) {p : Char} (hp : 1 < p.toNat ∧ p.toNat ≠ 0xFFFD) :
    ∀ n k m T, (∀ s, (p.toNat : Int) ∉ m.sto s) → m.last ≠ (p.toNat : Int) → p ∉ m.inp → eval w g n k m = some T → p ∉ T := by
  intro n; induction n with
  | zero => intro k m T _ _ _ h; cases h
  | succ n ih =>
    intro k m T h1 h2 h3 h
    rcases mv_of hok h with rfl | ⟨o, m', k', T', hm, ev, rfl⟩
    · simp
    · have nc : ∀ {c r}, m.inp = c :: r → (p.toNat : Int) ≠ c.toNat := fun {c r} e h => h3 (by
        rw [e, show c = p from Char.ext (UInt32.toNat_inj.1 (Int.ofNat.inj h.symm))]; simp)
      refine fun hT => (List.mem_append.1 hT).elim (fun ho => ?_) (ih k' m' T' (fun s hs => ?_) ?_ ?_ ev)
      · cases hm with
        | pr e => exact h1 m.sel (by rw [e, ← chr_code hp.2 (List.mem_singleton.1 ho).symm]; simp)
        | _ => cases ho
      · rcases hm.mem hs with q | ⟨_, q | q | q | ⟨c, r, q1, _, q⟩ | ⟨_, q⟩⟩
        · exact h1 s q
        · omega
        · omega
        · omega
        · exact nc q1 q
        · exact h2 q.symm
      · rcases hm.last with q | q | ⟨_, c, r, q1, _, q⟩
        · rw [q]; exact h2
        · rw [q]; omega
        · rw [q]; exact (nc q1).symm
      · rcases hm.inp with q | ⟨c, q⟩
        · rw [q]; exact h3
        · exact fun h => h3 (by rw [q]; simp [h])

/-- T 에서 x 가 y 보다 먼저 나오고, 그 뒤에 y 가 있다. -/
def Bfr (x y : Int) : List Char → Bool
  | [] => false
  | c :: r => if (c.toNat : Int) = y then false else if (c.toNat : Int) = x then r.any (fun d => decide ((d.toNat : Int) = y)) else Bfr x y r

/-- y 가 x 를 막고 있다. -/
structure Blk (x y : Int) (m : Mem) (t : Nat) : Prop where
  lo : ∀ s v, v ∈ m.sto s → v = x ∨ v = y → s = t
  pw : (m.sto t).Pairwise fun a b => ¬ (a = x ∧ b = y)
  la : m.last ≠ x ∧ m.last ≠ y
  ip : ∀ c ∈ m.inp, (c.toNat : Int) ≠ x ∧ (c.toNat : Int) ≠ y

theorem chr_nat {v : Int} (h : 49 ≤ v ∧ v ≤ 56) : ((chr v).toNat : Int) = v := by
  have : v = 49 ∨ v = 50 ∨ v = 51 ∨ v = 52 ∨ v = 53 ∨ v = 54 ∨ v = 55 ∨ v = 56 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- 막고 있는 것은 한 걸음 뒤에도 그대로이다. -/
theorem Blk.step {x y : Int} {m o m' t} (B : Blk x y m t) (hx : 49 ≤ x) (hy : 49 ≤ y) (hxy : x ≠ y) (hm : Mv j m o m') : Blk x y m' t := by
  have lo : ∀ s v, v ∈ m'.sto s → v = x ∨ v = y → s = t := fun s v hv hq => by
    rcases hm.mem hv with q | ⟨_, q | q | q | ⟨c, r, q1, _, q⟩ | ⟨_, q⟩⟩
    · exact B.lo s v q hq
    · omega
    · omega
    · omega
    · have := B.ip c (by rw [q1]; simp); omega
    · have := B.la; omega
  have la : m'.last ≠ x ∧ m'.last ≠ y := by
    rcases hm.last with q | q | ⟨_, c, r, q1, _, q⟩
    · rw [q]; exact B.la
    · rw [q]; omega
    · rw [q]; exact B.ip c (by rw [q1]; simp)
  have ip : ∀ c ∈ m'.inp, (c.toNat : Int) ≠ x ∧ (c.toNat : Int) ≠ y := fun c hc => by
    rcases hm.inp with q | ⟨d, q⟩
    · exact B.ip c (q ▸ hc)
    · exact B.ip c (by rw [q]; simp [hc])
  have psh : ∀ {v l}, l.Pairwise (fun a b => ¬ (a = x ∧ b = y)) → v ≠ x → v ≠ y → (ins m.sel v l).Pairwise (fun a b => ¬ (a = x ∧ b = y)) := fun {v l} h1 h2 h3 => by
    unfold ins; split
    · refine List.pairwise_append.2 ⟨h1, by simp, fun a _ b hb e => ?_⟩
      rw [List.mem_singleton.1 hb] at e; exact h3 e.2
    · exact List.pairwise_cons.2 ⟨fun a _ e => h2 e.1, h1⟩
  have pw : (m'.sto t).Pairwise fun a b => ¬ (a = x ∧ b = y) := by
    have p := B.pw
    cases hm with
    | id => exact p
    | sel => exact p
    | pop e => rw [set_at]; split
               · rename_i h; subst h; rw [e] at p; exact (List.pairwise_cons.1 p).2
               · exact p
    | pr e => rw [set_at]; split
              · rename_i h; subst h; rw [e] at p; exact (List.pairwise_cons.1 p).2
              · exact p
    | rd e => rw [push_at]; split
              · rename_i h; subst h; have := B.ip _ (by rw [e]; exact List.mem_cons_self ..); exact psh p this.1 this.2
              · exact p
    | eof e => rw [push_at]; split
               · rename_i h; subst h; exact psh p (by omega) (by omega)
               · exact p
    | @dup a l e => rw [set_at]; split
                    · rename_i h; subst h; rw [e] at p
                      refine List.pairwise_cons.2 ⟨fun b hb q => ?_, p⟩
                      split at q
                      · exact B.la.1 q.1
                      · rcases List.mem_cons.1 hb with r | r
                        · exact hxy (q.1.symm.trans (r.symm.trans q.2))
                        · exact (List.pairwise_cons.1 p).1 b r q
                    · exact p
    | cmp e hz => rw [set_at]; split
                  · rename_i h; subst h; rw [e] at p
                    exact psh (List.pairwise_cons.1 (List.pairwise_cons.1 p).2).2 (by omega) (by omega)
                  · exact p
  exact ⟨lo, pw, la, ip⟩
theorem blk_no (hok : ∀ k, Osh j (fetch g k)) {x y : Int} (hx : 49 ≤ x ∧ x ≤ 56) (hy : 49 ≤ y ∧ y ≤ 56) (hxy : x ≠ y) :
    ∀ n k m T t, Blk x y m t → Bfr x y T = true → eval w g n k m = some T → False := by
  intro n; induction n with
  | zero => intro k m T t _ _ h; cases h
  | succ n ih =>
    intro k m T t B hT h
    rcases mv_of hok h with rfl | ⟨o, m', k', T', hm, ev, rfl⟩
    · cases hT
    have B' : Blk x y m' t := B.step hx.1 hy.1 hxy hm
    obtain ⟨lo, _, la, ip⟩ := id B'
    cases hm with
    | @pr a l e1 =>
      show False
      have hB : Bfr x y (chr a :: T') = true := hT
      clear hT
      unfold Bfr at hB
      split at hB
      · cases hB
      · split at hB
        · rename_i h1 h2
          have ha : a = x := by
            have := chr_code (v := a) (c := chr a) (by omega) rfl; omega
          subst ha
          obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 hB
          have hd' : (d.toNat : Int) = y := of_decide_eq_true hd'
          have ht : m.sel = t := B.lo m.sel a (by rw [e1]; simp) (.inl rfl)
          refine gone_m hok (p := d) (by omega) n k' _ T' (fun s hs => ?_) ?_ ?_ ev hd
          · have hs' := lo s _ hs (.inr hd')
            subst hs'
            rw [set_at, if_pos ht.symm] at hs
            have p := B.pw; rw [← ht, e1] at p
            exact (List.pairwise_cons.1 p).1 _ hs ⟨rfl, hd'⟩
          · rw [hd']; exact la.2
          · exact fun hi => (ip d hi).2 hd'
        · exact ih _ _ _ _ B' hB ev
    | _ => exact ih _ _ _ _ B' hT ev


/-! ### `0` 을 읽을 때까지 -/

/-- 여덟 글자 49+e ~ 56+e 가 입력에서 몇 번째인가. 뒤의 넷(5 6 7 8)을 먼저, 앞의 넷(1 2 3 4)을 나중에 읽는다. -/
def ix (e v : Int) : Int := if v ≤ 52 + e then v + 8 else v
abbrev sp (e v : Int) : Prop := 49 + e ≤ v ∧ v ≤ 56 + e

/-- 저장 공간 s 에서 a 가 b 보다 앞에 있을 때 -/
def Rl (e : Int) (s : Nat) (a b : Int) : Prop := sp e a → sp e b → if s = 21 then ix e a ≤ ix e b else ix e b ≤ ix e a

/-- i 는 남은 입력이다. 저장 공간마다 읽은 차례대로 놓여 있다. -/
structure Ord (e : Int) (j : Nat) (m : Mem) (i : List Char) : Prop where
  sl : m.sel = 0 ∨ m.sel = 21 ∨ m.sel = j
  em : ∀ s v, v ∈ m.sto s → s = 0 ∨ s = 21 ∨ s = j
  uq : ∀ s s' v, v ∈ m.sto s → v ∈ m.sto s' → sp e v → s = s'
  pw : ∀ s, (m.sto s).Pairwise (Rl e s)
  la : sp e m.last → (∀ v ∈ m.sto 27, sp e v → ix e v ≤ ix e m.last) ∧ ∀ s, m.last ∈ m.sto s → s = 27
  nw : ∀ c ∈ i, sp e c.toNat → (∀ s v, v ∈ m.sto s → sp e v → ix e v < ix e c.toNat) ∧ (sp e m.last → ix e m.last < ix e c.toNat)
  io : i.Pairwise fun a b => sp e a.toNat → sp e b.toNat → ix e a.toNat < ix e b.toNat

/-- 표를 넣는 걸음은 차례를 지킨다. -/
theorem Ord.put {e : Int} {m i v} (O : Ord e j m i) (hv : ¬ sp e v) : Ord e j (m.set m.sel (ins m.sel v (m.sto m.sel))) i := by
  have mm : ∀ {s u}, u ∈ (m.set m.sel (ins m.sel v (m.sto m.sel))).sto s → sp e u → u ∈ m.sto s := fun {s u} h hu => by
    rw [set_at] at h; split at h
    · rename_i h'; subst h'
      rcases in_ins.1 h with q | q
      · exact absurd (q ▸ hu) hv
      · exact q
    · exact h
  refine ⟨O.sl, fun s u h => ?_, fun s s' u h h' hu => O.uq s s' u (mm h hu) (mm h' hu) hu, fun s => ?_, fun h => ⟨fun u hu hs => (O.la h).1 u (mm hu hs) hs, fun s hu => (O.la h).2 s (mm hu h)⟩, fun c hc hs => ⟨fun s u hu hu' => (O.nw c hc hs).1 s u (mm hu hu') hu', (O.nw c hc hs).2⟩, O.io⟩
  · rw [set_at] at h; split at h
    · rename_i h'; subst h'; exact O.sl
    · exact O.em s u h
  · rw [set_at]; split
    · rename_i h; subst h
      have p := O.pw m.sel
      unfold ins; split
      · rename_i h
        refine List.pairwise_append.2 ⟨p, by simp, fun a _ b hb _ h => ?_⟩
        rw [List.mem_singleton.1 hb] at h; exact absurd h hv
      · rename_i h
        exact List.pairwise_cons.2 ⟨fun a _ h => absurd h hv, p⟩
    · exact O.pw s
theorem Ord.lst {e : Int} {m i z} (O : Ord e j m i) (hz : ¬ sp e z ∨ z = m.last) : Ord e j { m with last := z } i := by
  have q : sp e z → z = m.last := fun h => hz.resolve_left fun h' => h' h
  exact ⟨O.sl, O.em, O.uq, O.pw, fun h => by have e := q h; subst e; exact O.la h, fun c hc hs => ⟨(O.nw c hc hs).1, fun h => by have e := q h; subst e; exact (O.nw c hc hs).2 h⟩, O.io⟩
theorem Ord.push {e : Int} {m i v} (O : Ord e j m i) (hv : ¬ sp e v) : Ord e j (m.push m.sel v) i :=
  (O.put hv).lst (by split; exact .inl hv; exact .inr rfl)

/-- 부분만 남기는 걸음 -/
theorem Ord.sub {e : Int} {m i l} (O : Ord e j m i) (h : l.Sublist (m.sto m.sel)) : Ord e j (m.set m.sel l) i := by
  have mm : ∀ {s u}, u ∈ (m.set m.sel l).sto s → u ∈ m.sto s := fun {s u} hu => by
    rw [set_at] at hu; split at hu
    · rename_i h'; subst h'; exact h.subset hu
    · exact hu
  refine ⟨O.sl, fun s u h => O.em s u (mm h), fun s s' u h h' => O.uq s s' u (mm h) (mm h'), fun s => ?_, fun h => ⟨fun u hu => (O.la h).1 u (mm hu), fun s hu => (O.la h).2 s (mm hu)⟩, fun c hc hs => ⟨fun s u hu => (O.nw c hc hs).1 s u (mm hu), (O.nw c hc hs).2⟩, O.io⟩
  rw [set_at]; split
  · rename_i h'; subst h'; exact (O.pw m.sel).sublist h
  · exact O.pw s

/-- 다음 글자를 읽는다. -/
theorem Ord.read {e : Int} {m c i r} (O : Ord e j m (c :: i)) : Ord e j ({ m with inp := r }.push m.sel (c.toNat : Int)) i := by
  have O' : Ord e j { m with inp := r } i := ⟨O.sl, O.em, O.uq, O.pw, O.la, fun d hd => O.nw d (by simp [hd]), (List.pairwise_cons.1 O.io).2⟩
  by_cases hv : sp e c.toNat
  · obtain ⟨n1, n2⟩ := O.nw c (by simp) hv
    have mm : ∀ {s u}, u ∈ ({ m with inp := r }.push m.sel (c.toNat : Int)).sto s → u ∈ m.sto s ∨ s = m.sel ∧ u = c.toNat := fun {s u} h => by
      rw [push_at] at h; split at h
      · rename_i h'; subst h'; exact (in_ins.1 h).elim (fun q => .inr ⟨rfl, q⟩) .inl
      · exact .inl h
    have ll : ({ m with inp := r }.push m.sel (c.toNat : Int)).last = if m.sel = 27 then (c.toNat : Int) else m.last := rfl
    refine ⟨O.sl, fun s u h => ?_, fun s s' u h h' hu => ?_, fun s => ?_, fun h => ?_, fun d hd hs => ⟨fun s u hu hu' => ?_, fun h => ?_⟩, O'.io⟩
    · rcases mm h with q | ⟨rfl, _⟩
      · exact O.em s u q
      · exact O.sl
    · rcases mm h with q | ⟨rfl, q⟩ <;> rcases mm h' with q' | ⟨rfl, q'⟩
      · exact O.uq s s' u q q' hu
      · have := n1 s u q hu; subst q'; omega
      · have := n1 s' u q' hu; subst q; omega
      · rfl
    · rw [push_at]; split
      · rename_i h; subst h
        have p := O.pw m.sel
        show (ins m.sel (c.toNat : Int) (m.sto m.sel)).Pairwise (Rl e m.sel)
        unfold ins; split
        · rename_i h
          refine List.pairwise_append.2 ⟨p, by simp, fun a ha b hb h1 _ => ?_⟩
          rw [List.mem_singleton.1 hb, if_pos h]; have := n1 _ a ha h1; omega
        · rename_i h
          exact List.pairwise_cons.2 ⟨fun a ha _ h1 => by rw [if_neg h]; have := n1 _ a ha h1; omega, p⟩
      · exact O.pw s
    · rw [ll] at h ⊢
      split at h
      · rename_i h27; rw [if_pos h27]
        refine ⟨fun u hu hs => ?_, fun s hu => ?_⟩
        · rcases mm hu with q | ⟨_, q⟩
          · have := n1 27 u q hs; omega
          · rw [q]; omega
        · rcases mm hu with q | ⟨q, _⟩
          · have := n1 s _ q hv; omega
          · omega
      · rename_i h27; rw [if_neg h27]
        refine ⟨fun u hu hs => ?_, fun s hu => ?_⟩
        · rcases mm hu with q | ⟨q, _⟩
          · exact (O.la h).1 u q hs
          · omega
        · rcases mm hu with q | ⟨_, q⟩
          · exact (O.la h).2 s q
          · have := n2 h; rw [q] at this; omega
    · have hd' := (List.pairwise_cons.1 O.io).1 d hd hv hs
      rcases mm hu with q | ⟨rfl, q⟩
      · exact (O.nw d (by simp [hd]) hs).1 s u q hu'
      · rw [q]; exact hd'
    · rw [ll] at h ⊢
      split
      · exact (List.pairwise_cons.1 O.io).1 d hd hv hs
      · rename_i h27; rw [if_neg h27] at h; exact (O.nw d (by simp [hd]) hs).2 h
  · exact O'.push hv

/-- 맨 앞을 한 벌 더 -/
theorem Ord.dup {e : Int} {m i a l} (O : Ord e j m i) (hs : m.sto m.sel = a :: l) : Ord e j (m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l)) i := by
  have mm : ∀ {s u}, u ∈ (m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l)).sto s → u ∈ m.sto s ∨ s = 27 ∧ m.sel = 27 ∧ u = m.last := fun {s u} hu => by
    rw [set_at] at hu; split at hu
    · rename_i h'; subst h'
      rcases List.mem_cons.1 hu with q | q
      · split at q
        · exact .inr ⟨‹_›, ‹_›, q⟩
        · exact .inl (by rw [hs, q]; simp)
      · exact .inl (by rw [hs]; exact q)
    · exact .inl hu
  refine ⟨O.sl, fun s u h => ?_, fun s s' u h h' hu => ?_, fun s => ?_, fun h => ⟨fun u hu hs => ?_, fun s hu => ?_⟩, fun c hc hs => ⟨fun s u hu hu' => ?_, (O.nw c hc hs).2⟩, O.io⟩
  · rcases mm h with q | ⟨rfl, q, _⟩
    · exact O.em s u q
    · rw [← q]; exact O.sl
  · rcases mm h with q | ⟨rfl, _, q⟩ <;> rcases mm h' with q' | ⟨rfl, _, q'⟩
    · exact O.uq s s' u q q' hu
    · subst q'; exact (O.la hu).2 s q
    · subst q; exact ((O.la hu).2 s' q').symm
    · rfl
  · rw [set_at]; split
    · rename_i h; subst h
      have p := O.pw m.sel
      rw [hs] at p
      refine List.pairwise_cons.2 ⟨fun b hb h1 h2 => ?_, p⟩
      split at h1
      · rename_i h27
        rw [if_pos h27, if_neg (by omega)]
        exact (O.la h1).1 b (by rw [← h27, hs]; exact hb) h2
      · rename_i h27
        rw [if_neg h27]
        rcases List.mem_cons.1 hb with r | r
        · subst r; split <;> omega
        · exact (List.pairwise_cons.1 p).1 b r h1 h2
    · exact O.pw s
  · rcases mm hu with q | ⟨_, _, q⟩
    · exact (O.la h).1 u q hs
    · rw [q]; exact Int.le_refl _
  · rcases mm hu with q | ⟨q, _⟩
    · exact (O.la h).2 s q
    · exact q
  · rcases mm hu with q | ⟨_, _, q⟩
    · exact (O.nw c hc hs).1 s u q hu'
    · subst q; exact (O.nw c hc hs).2 hu'

theorem bfr_mem {x y T} (h : Bfr x y T = true) : (∃ d ∈ T, (d.toNat : Int) = x) ∧ ∃ d ∈ T, (d.toNat : Int) = y := by
  induction T with
  | nil => cases h
  | cons c r ih =>
    unfold Bfr at h; split at h
    · cases h
    · split at h
      · obtain ⟨d, hd, hd'⟩ := List.any_eq_true.1 h
        exact ⟨⟨c, by simp, ‹_›⟩, d, by simp [hd], of_decide_eq_true hd'⟩
      · obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := ih h
        exact ⟨⟨a, by simp [a1], a2⟩, b, by simp [b1], b2⟩

/-- 넷을 둘과 하나에 나누면 어느 둘은 같은 데에 있다. -/
theorem four_in {P Q : Int → Prop} {b z : Int} (h : ∀ v, b ≤ v → v ≤ b + 3 → P v ∨ Q v ∨ v = z) :
    ∃ x y, b ≤ x ∧ x < y ∧ y ≤ b + 3 ∧ x ≠ z ∧ y ≠ z ∧ (P x ∧ P y ∨ Q x ∧ Q y) := by
  have h' : ∀ v, b ≤ v → v ≤ b + 3 → v ≠ z ∧ P v ∨ v ≠ z ∧ Q v ∨ v = z := fun v h1 h2 => by
    by_cases e : v = z
    · exact .inr (.inr e)
    · rcases h v h1 h2 with q | q | q
      · exact .inl ⟨e, q⟩
      · exact .inr (.inl ⟨e, q⟩)
      · exact absurd q e
  have mk : ∀ x y, b ≤ x → x < y → y ≤ b + 3 → (x ≠ z ∧ P x) ∧ (y ≠ z ∧ P y) ∨ (x ≠ z ∧ Q x) ∧ (y ≠ z ∧ Q y) → ∃ x y, b ≤ x ∧ x < y ∧ y ≤ b + 3 ∧ x ≠ z ∧ y ≠ z ∧ (P x ∧ P y ∨ Q x ∧ Q y) :=
    fun x y h1 h2 h3 h => by
      rcases h with ⟨p, q⟩ | ⟨p, q⟩
      · exact ⟨x, y, h1, h2, h3, p.1, q.1, .inl ⟨p.2, q.2⟩⟩
      · exact ⟨x, y, h1, h2, h3, p.1, q.1, .inr ⟨p.2, q.2⟩⟩
  have k01 := mk b (b+1) (by omega) (by omega) (by omega)
  have k02 := mk b (b+2) (by omega) (by omega) (by omega)
  have k03 := mk b (b+3) (by omega) (by omega) (by omega)
  have k12 := mk (b+1) (b+2) (by omega) (by omega) (by omega)
  have k13 := mk (b+1) (b+3) (by omega) (by omega) (by omega)
  have k23 := mk (b+2) (b+3) (by omega) (by omega) (by omega)
  clear mk h
  rcases h' b (by omega) (by omega) with h0 | h0 | h0 <;> rcases h' (b+1) (by omega) (by omega) with h1 | h1 | h1 <;>
    rcases h' (b+2) (by omega) (by omega) with h2 | h2 | h2 <;> rcases h' (b+3) (by omega) (by omega) with h3 | h3 | h3 <;> first
    | exact k01 (.inl ⟨h0, h1⟩) | exact k01 (.inr ⟨h0, h1⟩) | exact k02 (.inl ⟨h0, h2⟩) | exact k02 (.inr ⟨h0, h2⟩)
    | exact k03 (.inl ⟨h0, h3⟩) | exact k03 (.inr ⟨h0, h3⟩) | exact k12 (.inl ⟨h1, h2⟩) | exact k12 (.inr ⟨h1, h2⟩)
    | exact k13 (.inl ⟨h1, h3⟩) | exact k13 (.inr ⟨h1, h3⟩) | exact k23 (.inl ⟨h2, h3⟩) | exact k23 (.inr ⟨h2, h3⟩)
    | (exfalso; omega)

def inp9 : List Char := "9\n5\n6\n7\n8\n1\n2\n3\n4\n".toList

/-- `0` 까지 읽은 뒤에는 이미 늦었다. -/
theorem fin_no (hok : ∀ k, Osh j (fetch g k)) {n k m T} (O : Ord 0 j m ['\n']) (hi : m.inp = ['\n'])
    (hT : ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y T = true) (h : eval w g n k m = some T) : False := by
  have pres : ∀ v : Int, 49 ≤ v → v ≤ 56 → (∃ s, v ∈ m.sto s) ∨ v = m.last := fun v h1 h2 => by
    apply Classical.byContradiction; intro hn
    obtain ⟨d, hd, e⟩ : ∃ d ∈ T, (d.toNat : Int) = v := by
      by_cases h : v = 49
      · exact (bfr_mem (hT v 56 h1 (by omega) (by omega))).1
      · exact (bfr_mem (hT 49 v (by omega) (by omega) h2)).2
    refine gone_m hok (p := d) (by omega) n k m T (fun s hs => hn (.inl ⟨s, e ▸ hs⟩)) (fun q => hn (.inr (by omega))) (fun q => ?_) h hd
    rw [hi, List.mem_singleton] at q; subst q; have : ('\n' : Char).toNat = 10 := by decide
    omega
  have fin : ∀ x y s, 49 ≤ x → x < y → y ≤ 56 → x ∈ m.sto s → y ∈ m.sto s → m.last ≠ x → m.last ≠ y → (if s = 21 then ix 0 y < ix 0 x else ix 0 x < ix 0 y) → False := fun x y s h1 h2 h3 h4 h5 h6 h7 h8 =>
    blk_no hok (x := x) (y := y) (by omega) (by omega) (by omega) n k m T s
      ⟨fun s' v hv hq => by
        rcases hq with rfl | rfl
        · exact O.uq _ _ _ hv h4 (by omega)
        · exact O.uq _ _ _ hv h5 (by omega),
       (O.pw s).imp fun {a b} p q => by
        have := p (by omega) (by omega); rw [q.1, q.2] at this
        split at h8 <;> rename_i h9 <;> simp only [h9, if_true, if_false] at this <;> omega,
       ⟨h6, h7⟩, fun c hc => by rw [hi, List.mem_singleton] at hc; subst hc; have : ('\n' : Char).toNat = 10 := by decide
                                omega⟩ (hT x y h1 h2 h3) h
  have blk : ∀ b : Int, b = 49 ∨ b = 53 → (∀ v, b ≤ v → v ≤ b + 3 → v ∉ m.sto 21) → False := fun b hb hq => by
    obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := four_in (P := fun v => v ∈ m.sto 0) (Q := fun v => v ∈ m.sto j) (b := b) (z := m.last) fun v h1 h2 => by
      rcases pres v (by omega) (by omega) with ⟨s, hs⟩ | q
      · rcases O.em s v hs with rfl | rfl | rfl
        · exact .inl hs
        · exact absurd hs (hq v h1 h2)
        · exact .inr (.inl hs)
      · exact .inr (.inr q)
    have hx : ix 0 x < ix 0 y := by unfold ix; split <;> split <;> omega
    rcases h6 with ⟨p, q⟩ | ⟨p, q⟩
    · exact fin x y 0 (by omega) h2 (by omega) p q h4.symm h5.symm (by rw [if_neg (by decide)]; exact hx)
    · have : j ≠ 21 := fun e => hq x h1 (by omega) (e ▸ p)
      exact fin x y j (by omega) h2 (by omega) p q h4.symm h5.symm (by rw [if_neg this]; exact hx)
  by_cases h1 : ∀ v : Int, 49 ≤ v → v ≤ 49 + 3 → v ∉ m.sto 21
  · exact blk 49 (.inl rfl) h1
  by_cases h2 : ∀ v : Int, 53 ≤ v → v ≤ 53 + 3 → v ∉ m.sto 21
  · exact blk 53 (.inr rfl) h2
  simp only [Classical.not_forall, Classical.not_not] at h1 h2
  obtain ⟨x, x1, x2, x3⟩ := h1
  obtain ⟨y, y1, y2, y3⟩ := h2
  refine fin x y 21 (by omega) (by omega) (by omega) x3 y3 (fun q => ?_) (fun q => ?_) (by rw [if_pos rfl]; unfold ix; split <;> split <;> omega)
  · have := (O.la (by omega)).2 21 (q ▸ x3); omega
  · have := (O.la (by omega)).2 21 (q ▸ y3); omega

/-- `0` 을 읽기 전에는 아무것도 찍을 수 없다. -/
theorem wait_no (hok : ∀ k, Osh j (fetch g k)) {T0} (hT : ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y ('0' :: T0) = true) :
    ∀ n k m i, Ord 0 j m (i ++ ['0', '\n']) → m.inp = i ++ ['0', '\n'] → '0' ∉ i → (∀ s v, v ∈ m.sto s → v ≠ 48) → m.last ≠ 48 → eval w g n k m = some ('0' :: T0) → False := by
  intro n; induction n with
  | zero => intro k m i _ _ _ _ _ h; cases h
  | succ n ih =>
    intro k m i O hi h0 h48 hl h
    rcases mv_of hok h with h | ⟨o, m', k', T', hm, ev, he⟩
    · cases h
    have z0 : (('0' : Char).toNat : Int) = 48 := by decide
    cases hm with
    | id => exact ih k' m i O hi h0 h48 hl (ev.trans (by rw [he]; rfl))
    | @sel s hs => exact ih k' { m with sel := s } i ⟨hs.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), O.em, O.uq, O.pw, O.la, O.nw, O.io⟩ hi h0 h48 hl (ev.trans (by rw [he]; rfl))
    | @pop a l q =>
      refine ih k' _ i (O.sub (by rw [q]; exact List.sublist_cons_self ..)) hi h0 (fun s v hv => ?_) hl (ev.trans (by rw [he]; rfl))
      rw [set_at] at hv; split at hv
      · exact h48 m.sel v (by rw [q]; simp [hv])
      · exact h48 s v hv
    | @pr a l q =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have := chr_code (v := a) (c := '0') (by decide) he.1.symm
      exact h48 m.sel a (by rw [q]; simp) (by omega)
    | @rd c r q =>
      rcases i with _ | ⟨d, i⟩
      · rw [hi] at q; cases q
        have O' := O.read (r := ['\n'])
        exact fin_no hok O' rfl hT (ev.trans (by rw [he]; rfl))
      · rw [hi] at q; cases q
        have hd : (c.toNat : Int) ≠ 48 := fun h => h0 (by
          rw [show c = '0' from Char.ext (UInt32.toNat_inj.1 (Int.ofNat.inj (h.trans z0.symm)))]; simp)
        refine ih k' _ i (O.read (r := i ++ ['0', '\n'])) rfl (fun h => h0 (by simp [h])) (fun s v hv => ?_) ?_ (ev.trans (by rw [he]; rfl))
        · rw [push_at] at hv; split at hv
          · rcases in_ins.1 hv with q | q
            · rw [q]; exact hd
            · exact h48 _ v q
          · exact h48 s v hv
        · show (if m.sel = 27 then (c.toNat : Int) else m.last) ≠ 48
          split
          · exact hd
          · exact hl
    | eof q => rw [hi] at q; simp at q
    | @dup a l q =>
      refine ih k' _ i (O.dup q) hi h0 (fun s v hv => ?_) hl (ev.trans (by rw [he]; rfl))
      rw [set_at] at hv; split at hv
      · rcases List.mem_cons.1 hv with r | r
        · split at r
          · rw [r]; exact hl
          · exact h48 m.sel v (by rw [q, r]; simp)
        · exact h48 m.sel v (by rw [q]; exact r)
      · exact h48 s v hv
    | @cmp a b l z q hz =>
      have O1 : Ord 0 j (m.set m.sel l) (i ++ ['0', '\n']) := O.sub (by rw [q]; exact (List.sublist_cons_self ..).trans (List.sublist_cons_self ..))
      have O2 := O1.put (v := z) (by omega)
      have e2 : (m.set m.sel l).set m.sel (ins m.sel z ((m.set m.sel l).sto m.sel)) = m.set m.sel (ins m.sel z l) := by
        simp only [Mem.set, if_true]; congr 1; funext s; split <;> rfl
      have O2 : Ord 0 j (m.set m.sel (ins m.sel z l)) (i ++ ['0', '\n']) := e2 ▸ O2
      refine ih k' _ i O2 hi h0 (fun s v hv => ?_) hl (ev.trans (by rw [he]; rfl))
      rw [set_at] at hv; split at hv
      · rcases in_ins.1 hv with r | r
        · omega
        · exact h48 m.sel v (by rw [q]; simp [r])
      · exact h48 s v hv

/-- **산술이 `자` 뿐이고 `ㅆ` 이 없으면, 저장 공간을 하나 더 골라 써도 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 이다. 글자가 몇 개든, 배치가 어떻든 그렇다. -/
theorem no_cmp_shelf {src : List Char} (hok : ∀ k, Osh j (fetch (rows src) k)) : ¬ Solves w src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [5, 6, 7, 8, 1, 2, 3, 4, 0] (by unfold Valid; decide)
  have hi : inputText [5, 6, 7, 8, 1, 2, 3, 4, 0] = inp9 ++ ['0', '\n'] := by decide
  have hT : ∃ T0, T = '0' :: T0 ∧ ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y ('0' :: T0) = true := by
    have fin : ∀ T : List Char, (∀ x ∈ [49, 50, 51, 52, 53, 54, 55, (56 : Int)], ∀ y ∈ [49, 50, 51, 52, 53, 54, 55, (56 : Int)], x < y → Bfr x y T = true) → ∀ x y : Int, 49 ≤ x → x < y → y ≤ 56 → Bfr x y T = true :=
      fun T h x y h1 h2 h3 => h x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) y (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) h2
    obtain ⟨v, hv⟩ := acc a
    have hs : text (sort [5, 6, 7, 8, 1, 2, 3, 4, 0]) = "0\n1\n2\n3\n4\n5\n6\n7\n8".toList ++ ['\n'] := by decide
    rw [hs] at hv
    cases v
    · have := List.append_cancel_right (show T ++ ['\n'] = _ from hv)
      exact ⟨_, this, fin _ (by decide)⟩
    · have : T = "0\n1\n2\n3\n4\n5\n6\n7\n8".toList ++ ['\n'] := (List.append_nil T).symm.trans hv
      exact ⟨_, this, fin _ (by decide)⟩
  obtain ⟨T0, rfl, hT⟩ := hT
  refine wait_no hok hT n start (mem0 _) inp9 ⟨.inl rfl, (fun s v h => by cases h), (fun s s' v h => by cases h), (fun s => .nil), (fun h => absurd h (by decide)), fun c hc hs => ⟨(fun s v h => by cases h), fun h => absurd h (by decide)⟩, ?_⟩ hi (by decide) (fun s v h => by cases h) (by decide) e
  decide

end Aheui
#print axioms Aheui.no_cmp_shelf
