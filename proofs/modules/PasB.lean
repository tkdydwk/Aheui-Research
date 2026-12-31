import Quot
/-! # 통로를 쓰는 실행 하나
  통로는 마지막에 넣은 값(`last`)도 기억한다. 그것까지 넣어 `어디에 있는가`(`At`)를 말한다. -/
namespace Aheui.Quot
open Wall
variable {w : Int → Int} {g : List (List Char)}

def At (m : Mem) (s : Nat) (v : Int) : Prop := v ∈ m.sto s ∨ s = 27 ∧ v = m.last

/-- 걸음 뒤의 값은 전에 같은 곳에 크기가 같은 값이 있었거나, 48 보다 작거나, 새로 읽은 것이다. -/
theorem Md.at {m : Mem} {o m' j} (h : Md j m o m') (hr : ∀ s v, At m s v → v.natAbs ≤ 57) {s v} (hv : At m' s v) :
    (∃ v', At m s v' ∧ v'.natAbs = v.natAbs) ∨ v.natAbs < 48 ∨ ∃ c r, m.inp = c :: r ∧ v = c.toNat ∧ s = m.sel ∧ m'.inp = r := by
  have old : At m s v → (∃ v', At m s v' ∧ v'.natAbs = v.natAbs) ∨ v.natAbs < 48 ∨ ∃ c r, m.inp = c :: r ∧ v = c.toNat ∧ s = m.sel ∧ m'.inp = r := fun h => .inl ⟨v, h, rfl⟩
  have sub : ∀ {l : List Int}, m' = m.set m.sel l → (∀ x ∈ l, At m m.sel x) → (∃ v', At m s v' ∧ v'.natAbs = v.natAbs) ∨ v.natAbs < 48 ∨ ∃ c r, m.inp = c :: r ∧ v = c.toNat ∧ s = m.sel ∧ m'.inp = r := fun {l} e hl => by
    rw [e] at hv
    rcases hv with hv | hv
    · rw [set_at] at hv; split at hv
      · rename_i q; subst q; exact .inl ⟨v, hl v hv, rfl⟩
      · exact .inl ⟨v, .inl hv, rfl⟩
    · exact .inl ⟨v, .inr hv, rfl⟩
  have la : ∀ {z : Int} {inp'}, m' = ({ m with inp := inp' }.push m.sel z) → At m s v ∨ v = z ∧ s = m.sel := fun {z inp'} e => by
    rw [e] at hv
    rcases hv with hv | ⟨h1, hv⟩
    · rw [push_at] at hv; split at hv
      · rename_i q; rcases in_ins.1 hv with r | r
        · exact .inr ⟨r, q⟩
        · subst q; exact .inl (.inl r)
      · exact .inl (.inl hv)
    · have hv' : v = if m.sel = 27 then z else m.last := hv
      split at hv'
      · rename_i q; exact .inr ⟨hv', h1.trans q.symm⟩
      · exact .inl (.inr ⟨h1, hv'⟩)
  cases h with
  | id => exact old hv
  | sel => exact old hv
  | pop e => exact sub rfl fun x hx => .inl (by rw [e]; simp [hx])
  | pr e => exact sub rfl fun x hx => .inl (by rw [e]; simp [hx])
  | @rd c r e => rcases la rfl with q | ⟨q, q'⟩
                 · exact old q
                 · exact .inr (.inr ⟨c, r, e, q, q', rfl⟩)
  | eof e => rcases la (inp' := m.inp) rfl with q | ⟨q, q'⟩
             · exact old q
             · exact .inr (.inl (by rw [q]; decide))
  | @dup a l e =>
    refine sub rfl fun x hx => ?_
    rcases List.mem_cons.1 hx with q | q
    · split at q
      · rename_i h27; exact .inr ⟨h27, q⟩
      · exact .inl (by rw [e, q]; simp)
    · exact .inl (by rw [e]; exact q)
  | @div a b l e h0 =>
    rcases hv with hv | hv
    · rw [set_at] at hv; split at hv
      · rename_i q; subst q; rcases in_ins.1 hv with r | r
        · have := div_small (hr m.sel a (.inl (by rw [e]; simp))) (hr m.sel b (.inl (by rw [e]; simp))) h0
          rw [← r] at this
          rcases this.2 with t | t
          · exact .inl ⟨b, .inl (by rw [e]; simp), t.symm⟩
          · exact .inr (.inl t)
        · exact .inl ⟨v, .inl (by rw [e]; simp [r]), rfl⟩
      · exact .inl ⟨v, .inl hv, rfl⟩
    · exact .inl ⟨v, .inr hv, rfl⟩

/-- 한 번만 나오는 글자: 0 2 4 6 -/
def isW (n : Nat) : Bool := n == 48 || n == 50 || n == 52 || n == 54
theorem isW_iff {n} : isW n = true ↔ n = 48 ∨ n = 50 ∨ n = 52 ∨ n = 54 := by simp [isW, or_assoc]
/-- 실행 하나가 늘 지키는 것: 아직 읽지 않은 숫자는 어디에도 없고, 읽은 숫자는 한 곳에만 있다. -/
structure Sg (m : Mem) : Prop where
  rg : ∀ s v, At m s v → v.natAbs ≤ 57
  ip : ∀ c ∈ m.inp, c.toNat ≤ 57
  nd : (m.inp.filter fun c => isW c.toNat).Nodup
  fr : ∀ c ∈ m.inp, isW c.toNat → ∀ s v, At m s v → v.natAbs ≠ c.toNat
  lc : ∀ s s' v v', At m s v → At m s' v' → isW v.natAbs → v.natAbs = v'.natAbs → s = s'
theorem Md.inp2 {m : Mem} {o m' j} (h : Md j m o m') : m'.inp = m.inp ∨ ∃ c, m.inp = c :: m'.inp := by
  cases h with
  | rd e => exact .inr ⟨_, e⟩
  | _ => exact .inl rfl
theorem Sg.step {m : Mem} {o m' j} (S : Sg m) (h : Md j m o m') : Sg m' := by
  have big : ∀ {n}, isW n = true → 48 ≤ n := fun h => by rw [isW_iff] at h; omega
  refine ⟨fun s v hv => ?_, fun c hc => S.ip c (h.inp c hc), ?_, fun c hc hW s v hv => ?_, fun s s' v v' hv hv' hW e => ?_⟩
  · rcases h.at S.rg hv with ⟨v', a, b⟩ | a | ⟨c, r, a, b, _⟩
    · rw [← b]; exact S.rg s v' a
    · omega
    · have := S.ip c (by rw [a]; simp); omega
  · rcases h.inp2 with q | ⟨c, q⟩
    · rw [q]; exact S.nd
    · have := S.nd; rw [q, List.filter_cons] at this
      split at this
      · exact (List.nodup_cons.1 this).2
      · exact this
  · have hb := big hW
    rcases h.at S.rg hv with ⟨v', a, b⟩ | a | ⟨d, r, a, b, _, e⟩
    · rw [← b]; exact S.fr c (h.inp c hc) hW s v' a
    · omega
    · intro q
      have : d = c := Char.ext (UInt32.toNat_inj.1 (show d.toNat = c.toNat by omega))
      subst this
      have nd := S.nd; rw [a, List.filter_cons, if_pos hW] at nd
      exact (List.nodup_cons.1 nd).1 (List.mem_filter.2 ⟨by rw [← e]; exact hc, hW⟩)
  · have hb := big hW
    rcases h.at S.rg hv with ⟨x, a, b⟩ | a | ⟨c, r, a, b, q, _⟩ <;> rcases h.at S.rg hv' with ⟨y, a', b'⟩ | a' | ⟨c', r', a', b', q', _⟩
    · exact S.lc s s' x y a a' (by rw [b]; exact hW) (by omega)
    · omega
    · exact absurd (show x.natAbs = c'.toNat by omega) (S.fr c' (by rw [a']; simp) (by rw [show c'.toNat = v.natAbs by omega]; exact hW) s x a)
    · omega
    · omega
    · omega
    · exact absurd (show y.natAbs = c.toNat by omega) (S.fr c (by rw [a]; simp) (by rw [show c.toNat = v.natAbs by omega]; exact hW) s' y a')
    · omega
    · rw [q, q']

theorem toNat_eq {c d : Char} (h : c.toNat = d.toNat) : c = d := Char.ext (UInt32.toNat_inj.1 h)

section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osd 27 (fetch g k))
include hw hok

/-- 볼 수 있는 곳에 없는 숫자는 찍을 수 없다. 처음에 고른 곳(z0)은 떠나면 볼 수 없다. -/
theorem goneP {z0 : Nat} (hz : z0 ≠ 21 ∧ z0 ≠ 27) {p : Char} (hp : 48 ≤ p.toNat) : ∀ n k m T, (∀ s v, At m s v → v.natAbs ≤ 57) → (∀ c ∈ m.inp, c.toNat ≤ 57) → (∀ s v, At m s v → v.natAbs = p.toNat → s = z0 ∧ m.sel ≠ z0) → p ∉ m.inp →
    eval w g n k m = some T → p.toNat ≤ 57 → p ∉ T := by
  intro n; induction n with
  | zero => intro k m T _ _ _ _ h; cases h
  | succ n ih =>
    intro k m T r r' h1 h3 h h57
    rcases md_of hw hok (fun v hv => r _ v (.inl hv)) h with rfl | ⟨o, m', k', T', hm, ev, rfl⟩
    · simp
    · have ne : ∀ {c}, c ∈ m.inp → c.toNat ≠ p.toNat := fun {c} hc q => h3 (toNat_eq q ▸ hc)
      refine fun hT => (List.mem_append.1 hT).elim (fun ho => ?_) (ih k' m' T' (fun s v hv => ?_) (fun c hc => r' c (hm.inp c hc)) (fun s v hv q => ?_) (fun h => h3 (hm.inp _ h)) ev h57)
      · cases hm with
        | @pr a l e =>
          have := chr_code (v := a) (c := p) (by omega) (List.mem_singleton.1 ho).symm
          have := h1 m.sel a (.inl (by rw [e]; simp)) (by omega)
          exact this.2 this.1
        | _ => cases ho
      · rcases hm.at r hv with ⟨v', a, b⟩ | a | ⟨c, _, a, b, _⟩
        · rw [← b]; exact r s v' a
        · omega
        · have := r' c (by rw [a]; simp); omega
      · rcases hm.at r hv with ⟨v', a, b⟩ | a | ⟨c, _, a, b, _⟩
        · obtain ⟨x, y⟩ := h1 s v' a (by omega)
          refine ⟨x, ?_⟩
          cases hm with
          | @sel t ht => show t ≠ z0; omega
          | _ => exact y
        · omega
        · exact absurd (by omega) (ne (c := c) (by rw [a]; simp))

/-- 스택 s 에서 4 는 모두 2 위에 있고, 다른 데에는 2 도 4 도 없다. 통로의 기억은 2 가 아니다. -/
structure Bo (s : Nat) (m : Mem) : Prop where
  s21 : s ≠ 21
  la : s = 27 → m.last.natAbs ≠ 50
  ot : ∀ s', s' ≠ s → ∀ v, At m s' v → v.natAbs ≠ 50 ∧ v.natAbs ≠ 52
  ip : ∀ c ∈ m.inp, c.toNat ≠ 50 ∧ c.toNat ≠ 52
  sp : ∃ U D, m.sto s = U ++ D ∧ (∀ v ∈ U, v.natAbs ≠ 50) ∧ ∀ v ∈ D, v.natAbs ≠ 52

omit hw hok in
theorem Bo.step {s : Nat} {m : Mem} {o m' j} (hr : ∀ s v, At m s v → v.natAbs ≤ 57) (B : Bo s m) (hm : Md j m o m') : Bo s m' ∧ (s = 27 → m.last.natAbs ≠ 52 → m'.last.natAbs ≠ 52) := by
  obtain ⟨U, D, hs, hU, hD⟩ := B.sp
  have ot' : ∀ s', s' ≠ s → ∀ v, At m' s' v → v.natAbs ≠ 50 ∧ v.natAbs ≠ 52 := fun s' e v hv => by
    rcases hm.at hr hv with ⟨v', a, b⟩ | a | ⟨c, _, a, b, _⟩
    · rw [← b]; exact B.ot s' e v' a
    · omega
    · have := B.ip c (by rw [a]; simp); omega
  have lst : m'.last = m.last ∨ m'.last = -1 ∨ ∃ c ∈ m.inp, m'.last = c.toNat := by
    cases hm with
    | @rd c r e => show (if m.sel = 27 then (c.toNat : Int) else m.last) = _ ∨ _ ∨ ∃ d ∈ _, (if m.sel = 27 then (c.toNat : Int) else m.last) = _
                   split
                   · exact .inr (.inr ⟨c, by rw [e]; simp, rfl⟩)
                   · exact .inl rfl
    | eof e => show (if m.sel = 27 then (-1 : Int) else m.last) = _ ∨ (if m.sel = 27 then (-1 : Int) else m.last) = _ ∨ _
               split
               · exact .inr (.inl rfl)
               · exact .inl rfl
    | _ => exact .inl rfl
  refine ⟨⟨B.s21, fun e => ?_, ot', fun c hc => B.ip c (hm.inp c hc), ?_⟩, fun e h52 => ?_⟩
  · rcases lst with q | q | ⟨c, hc, q⟩
    · rw [q]; exact B.la e
    · rw [q]; decide
    · rw [q]; have := B.ip c hc; omega
  · by_cases es : m.sel = s
    · have ne : ∀ {l}, (m.set m.sel l).sto s = l := fun {l} => by rw [set_at, if_pos es.symm]
      have psh : ∀ {z}, z.natAbs ≠ 50 → ∃ U D, (ins m.sel z (m.sto m.sel)) = U ++ D ∧ (∀ v ∈ U, v.natAbs ≠ 50) ∧ ∀ v ∈ D, v.natAbs ≠ 52 := fun {z} hz => by
        refine ⟨z :: U, D, by rw [es, hs]; unfold ins; rw [if_neg B.s21]; rfl, fun v hv => ?_, hD⟩
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hz
        · exact hU v hv
      have tl : ∀ {a l}, m.sto m.sel = a :: l → ∃ U D, l = U ++ D ∧ (∀ v ∈ U, v.natAbs ≠ 50) ∧ ∀ v ∈ D, v.natAbs ≠ 52 := fun {a l} e => by
        rw [es, hs] at e
        rcases U with _ | ⟨u, U⟩
        · rw [List.nil_append] at e; exact ⟨[], l, rfl, by simp, fun v hv => hD v (by rw [e]; simp [hv])⟩
        · rw [List.cons_append, List.cons.injEq] at e; exact ⟨U, D, e.2.symm, fun v hv => hU v (by simp [hv]), hD⟩
      cases hm with
      | id => exact ⟨_, _, hs, hU, hD⟩
      | sel => exact ⟨_, _, hs, hU, hD⟩
      | pop e => rw [ne]; exact tl e
      | pr e => rw [ne]; exact tl e
      | rd e => rw [push_at, if_pos es.symm]; exact psh (by have := B.ip _ (by rw [e]; exact List.mem_cons_self ..); omega)
      | eof e => rw [push_at, if_pos es.symm]; exact psh (by decide)
      | @dup a l e =>
        rw [ne]
        rcases U with _ | ⟨u, U⟩
        · by_cases h27 : m.sel = 27
          · rw [if_pos h27]
            exact ⟨[m.last], a :: l, rfl, fun v hv => by rw [List.mem_singleton.1 hv]; exact B.la (es ▸ h27), fun v hv => hD v (by rw [es, hs] at e; rw [List.nil_append] at e; rw [e]; exact hv)⟩
          · rw [if_neg h27]; rw [es, hs, List.nil_append] at e
            exact ⟨[], a :: a :: l, rfl, by simp, fun v hv => hD v (by rw [e]; simpa using hv)⟩
        · rw [es, hs, List.cons_append, List.cons.injEq] at e
          refine ⟨(if m.sel = 27 then m.last else a) :: u :: U, D, by rw [← e.1, ← e.2]; rfl, fun v hv => ?_, hD⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · split
            · rename_i h27; exact B.la (es ▸ h27)
            · exact hU _ (by rw [e.1]; simp)
          · exact hU v hv
      | @div a b l e h0 =>
        have ds := div_small (hr m.sel a (.inl (by rw [e]; simp))) (hr m.sel b (.inl (by rw [e]; simp))) h0
        rw [ne]; unfold ins; rw [es, if_neg B.s21]
        rw [es, hs] at e
        rcases U with _ | ⟨u, _ | ⟨u2, U⟩⟩
        · rw [List.nil_append] at e
          refine ⟨[], _, rfl, by simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · have := hD b (by rw [e]; simp); omega
          · exact hD v (by rw [e]; simp [hv])
        · rw [List.cons_append, List.nil_append, List.cons.injEq] at e
          refine ⟨[], _, rfl, by simp, fun v hv => ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · have := hD b (by rw [e.2]; simp); omega
          · exact hD v (by rw [e.2]; simp [hv])
        · rw [List.cons_append, List.cons_append, List.cons.injEq, List.cons.injEq] at e
          refine ⟨(b.fdiv a) :: U, D, by rw [← e.2.2]; rfl, fun v hv => ?_, hD⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · have := hU b (by rw [← e.2.1]; simp); omega
          · exact hU v (by simp [hv])
    · have key : m'.sto s = m.sto s := by
        cases hm with
        | id => rfl
        | sel => rfl
        | rd e => rw [push_at, if_neg fun h => es h.symm]
        | eof e => rw [push_at, if_neg fun h => es h.symm]
        | pop e => rw [set_at, if_neg fun h => es h.symm]
        | pr e => rw [set_at, if_neg fun h => es h.symm]
        | dup e => rw [set_at, if_neg fun h => es h.symm]
        | div e => rw [set_at, if_neg fun h => es h.symm]
      exact ⟨U, D, key.trans hs, hU, hD⟩
  · rcases lst with q | q | ⟨c, hc, q⟩
    · rw [q]; exact h52
    · rw [q]; decide
    · rw [q]; have := B.ip c hc; omega

/-- 그러면 2 를 먼저 찍을 수 없다. 통로의 기억이 4 가 아니어야 한다. -/
theorem stuckP {s : Nat} : ∀ n k m T, (∀ s v, At m s v → v.natAbs ≤ 57) → (∀ c ∈ m.inp, c.toNat ≤ 57) → Bo s m → (s = 27 → m.last.natAbs ≠ 52) → Bfr 50 52 T = true → eval w g n k m = some T → False := by
  intro n; induction n with
  | zero => intro k m T _ _ _ _ _ h; cases h
  | succ n ih =>
    intro k m T hr hi B h52 hT h
    obtain ⟨U, D, hs, hU, hD⟩ := B.sp
    by_cases has4 : ∃ v ∈ m.sto s, v.natAbs = 52
    · rcases md_of hw hok (fun v hv => hr _ v (.inl hv)) h with rfl | ⟨o, m', k', T', hm, ev, rfl⟩
      · cases hT
      · have B' := B.step hr hm
        refine ih _ _ _ (fun s v hv => ?_) (fun c hc => hi c (hm.inp c hc)) B'.1 (fun e => B'.2 e (h52 e)) ?_ ev
        · rcases hm.at hr hv with ⟨v', a, b⟩ | a | ⟨c, _, a, b, _⟩
          · rw [← b]; exact hr s v' a
          · omega
          · have := hi c (by rw [a]; simp); omega
        · cases hm with
          | @pr a l e =>
            have r := hr m.sel a (.inl (by rw [e]; simp))
            have ha : a.natAbs ≠ 50 := by
              by_cases es : m.sel = s
              · rcases U with _ | ⟨u, U⟩
                · obtain ⟨v, h1, h2⟩ := has4; rw [hs] at h1; exact absurd h2 (hD v h1)
                · rw [es, hs, List.cons_append, List.cons.injEq] at e; rw [← e.1]; exact hU u (by simp)
              · exact (B.ot _ es a (.inl (by rw [e]; simp))).1
            simp only [List.cons_append, List.nil_append, Bfr] at hT
            split at hT
            · cases hT
            · split at hT
              · rename_i q; exact absurd (chr_code (v := a) (c := chr a) (by omega) rfl) (by omega)
              · exact hT
          | _ => exact hT
    · obtain ⟨d, h1, h2⟩ := (bfr_mem hT).2
      refine goneP hw hok (z0 := 0) (by decide) (p := d) (by omega) _ _ _ _ hr hi (fun s' v hv q => ?_) (fun hc => (B.ip d hc).2 (by omega)) h (by omega) h1
      exfalso
      by_cases e : s' = s
      · subst e
        rcases hv with hv | ⟨a, b⟩
        · exact has4 ⟨v, hv, by omega⟩
        · have := h52 a; rw [← b] at this; omega
      · have := (B.ot s' e v hv).2; omega
end
end Aheui.Quot
