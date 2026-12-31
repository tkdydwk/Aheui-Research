import Hold
import Tape
/-! # `라` 와 다른 저장 공간: 글자를 뒤로 보내려면 더 큰 글자를 써야 한다
  산술이 `라` 뿐이면 큐의 맨 앞 다음 글자 b 를 뒤로 보내는 길은 더 큰 a 로 나누는 것뿐이고, 그때 a 가 없어진다. 정답이 커지는 차례이면 b 가 필요한 동안 a 도 필요하다.
  입력이 끝난 뒤에는 -1 을 a 로 나누어 a - 1 을 만들 수 있다. 그때도 a 가 없어진다. 그러니 없어진 글자가 하나 생기면, 그 뒤로는 늘 필요한 글자 하나가 없다. 가장 큰 `9` 까지 필요하기 때문이다(`short`).
  스택에서는 -1 위에 -1 과 0 만 쌓이므로 그런 일이 없다.
  입력은 6 7 8 9 2 3 4 5 0 -1 의 차례이다. `-` 를 읽기 전에는 아무것도 찍을 수 없고, 그 뒤는 `Shelf.lean` 과 같다. -/
namespace Aheui
open Wall

/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 라, 그리고 상 과 다른 곳 하나를 고르는 ㅅ -/
def Osm (j : Nat) (o : Op) : Prop :=
  o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .mod ∨ o = .sel 21 ∨ o = .sel j

/-- 나머지: 작은 b 는 그대로, 아니면 작은 값, 또는 큐에서 -1 을 나눈 a - 1 -/
def Res (q : Prop) (a b v : Int) : Prop := (v = b ∧ 0 ≤ b ∧ b < a) ∨ (0 ≤ v ∧ v < 48 ∧ (v ≤ 10 ∨ 10 < a ∧ a < 48) ∧ (a ≤ 0 → v = 0)) ∨ (q ∧ b = -1 ∧ 0 < a ∧ v = a - 1)

inductive Mm (j : Nat) (m : Mem) : List Char → Mem → Prop where
  | id : Mm j m [] m
  | sel {s} : s = 21 ∨ s = j → Mm j m [] { m with sel := s }
  | pop {a l} : m.sto m.sel = a :: l → Mm j m [] (m.set m.sel l)
  | pr {a l} : m.sto m.sel = a :: l → Mm j m [chr a] (m.set m.sel l)
  | rd {c r} : m.inp = c :: r → Mm j m [] ({ m with inp := r }.push m.sel (c.toNat : Int))
  | eof : m.inp = [] → Mm j m [] (m.push m.sel (-1))
  | dup {a l} : m.sto m.sel = a :: l → Mm j m [] (m.set m.sel ((if m.sel = 27 then m.last else a) :: a :: l))
  | op {a b l v} : m.sto m.sel = a :: b :: l → a ≤ 57 → Res (m.sel = 21) a b v → Mm j m [] (m.set m.sel (ins m.sel v l))

/-- -1 은 입력이 끝난 뒤에만 나오고, 스택에서 그 위에는 -1 과 0 만 쌓인다. -/
structure In (m : Mem) : Prop where
  rg : ∀ s, ∀ v ∈ m.sto s, -1 ≤ v ∧ v ≤ 57
  pw : ∀ s, s ≠ 21 → (m.sto s).Pairwise fun a b => b = -1 → a ≤ 0
  la : -1 ≤ m.last ∧ m.last ≤ 57 ∧ (-1 ∈ m.sto 27 → m.last ≤ 0)
  ip : ∀ c ∈ m.inp, c.toNat ≤ 57
  no : m.inp ≠ [] → (∀ s, -1 ∉ m.sto s) ∧ m.last ≠ -1

theorem In.put {m : Mem} {l i' z} (h : In m) (hl : ∀ v ∈ l, -1 ≤ v ∧ v ≤ 57) (hp : m.sel ≠ 21 → l.Pairwise fun a b => b = -1 → a ≤ 0)
    (hz : -1 ≤ z ∧ z ≤ 57) (hz' : -1 ∈ (m.set m.sel l).sto 27 → z ≤ 0) (hi : ∀ c ∈ i', c ∈ m.inp) (hn : i' ≠ [] → -1 ∉ l ∧ z ≠ -1) : In { m.set m.sel l with last := z, inp := i' } := by
  refine ⟨fun s v hv => ?_, fun s h21 => ?_, ⟨hz.1, hz.2, hz'⟩, fun c hc => h.ip c (hi c hc), fun h1 => ⟨fun s hs => ?_, (hn h1).2⟩⟩
  · have hv : v ∈ (m.set m.sel l).sto s := hv
    rw [set_at] at hv; split at hv
    · exact hl v hv
    · exact h.rg s v hv
  · show ((m.set m.sel l).sto s).Pairwise _
    rw [set_at]; split
    · rename_i e; exact hp (e ▸ h21)
    · exact h.pw s h21
  · have hs : -1 ∈ (m.set m.sel l).sto s := hs
    rw [set_at] at hs; split at hs
    · exact (hn h1).1 hs
    · refine (h.no fun e => h1 ?_).1 s hs
      rcases i' with _ | ⟨c, r⟩
      · rfl
      · have := hi c (by simp); rw [e] at this; cases this

variable {w : Int → Int} {g : List (List Char)} {j : Nat}

theorem In.step {m o m'} (h : In m) (hm : Mm j m o m') : In m' := by
  have la := h.la
  have keep : ∀ {l}, (-1 ∈ l → -1 ∈ m.sto m.sel ∨ m.last ≤ 0) → -1 ∈ (m.set m.sel l).sto 27 → m.last ≤ 0 := fun {l} hl hs => by
    rw [set_at] at hs; split at hs
    · rename_i h27
      rcases hl hs with q | q
      · exact la.2.2 (h27 ▸ q)
      · exact q
    · exact la.2.2 hs
  have drop : ∀ {a l}, m.sto m.sel = a :: l → In (m.set m.sel l) := fun {a l} e =>
    h.put (fun v hv => h.rg m.sel v (by rw [e]; simp [hv])) (fun h21 => by have p := h.pw m.sel h21; rw [e] at p; exact (List.pairwise_cons.1 p).2) ⟨la.1, la.2.1⟩
      (keep fun hs => .inl (by rw [e]; simp [hs])) (fun _ h => h) fun h1 => ⟨fun hs => (h.no h1).1 m.sel (by rw [e]; simp [hs]), (h.no h1).2⟩
  have insr : ∀ {v : Int} {l}, (∀ x ∈ l, -1 ≤ x ∧ x ≤ 57) → (-1 ≤ v ∧ v ≤ 57) → ∀ x ∈ ins m.sel v l, -1 ≤ x ∧ x ≤ 57 := fun h1 h2 x hx => by
    rcases in_ins.1 hx with q | q
    · rw [q]; exact h2
    · exact h1 x q
  have insp : ∀ {v : Int} {l : List Int}, (m.sel ≠ 21 → l.Pairwise fun a b => b = -1 → a ≤ 0) → (m.sel ≠ 21 → -1 ∈ l → v ≤ 0) → m.sel ≠ 21 → (ins m.sel v l).Pairwise fun a b => b = -1 → a ≤ 0 := fun h1 h2 h21 => by
    unfold ins; rw [if_neg h21]; exact List.pairwise_cons.2 ⟨fun b hb q => h2 h21 (q ▸ hb), h1 h21⟩
  cases hm with
  | id => exact h
  | sel => exact ⟨h.rg, h.pw, h.la, h.ip, h.no⟩
  | pop e => exact drop e
  | pr e => exact drop e
  | @rd c r e =>
    have hn := h.no (by rw [e]; simp)
    have hc := h.ip c (by rw [e]; simp)
    have ni : -1 ∉ ins m.sel (c.toNat : Int) (m.sto m.sel) := fun hs => by
      rcases in_ins.1 hs with q | q
      · omega
      · exact hn.1 _ q
    refine h.put (z := if m.sel = 27 then (c.toNat : Int) else m.last) (i' := r) (l := ins m.sel (c.toNat : Int) (m.sto m.sel)) (insr (h.rg _) (by omega)) (insp (h.pw _) fun _ q => absurd q (hn.1 _)) ?_ (fun hs => ?_) (fun d hd => by rw [e]; simp [hd]) fun _ => ⟨ni, ?_⟩
    · split <;> omega
    · rw [set_at] at hs; split at hs
      · exact absurd hs ni
      · exact absurd hs (hn.1 _)
    · split
      · omega
      · exact hn.2
  | eof e =>
    refine h.put (z := if m.sel = 27 then (-1 : Int) else m.last) (i' := m.inp) (l := ins m.sel (-1) (m.sto m.sel)) (insr (h.rg _) (by omega)) (insp (h.pw _) fun _ _ => by omega) ?_ (fun hs => ?_) (fun d hd => hd) fun q => absurd e q
    · split <;> omega
    · split
      · omega
      · rename_i h27
        rw [set_at, if_neg (fun q => h27 q.symm)] at hs; exact la.2.2 hs
  | @dup a l e =>
    have rg : ∀ v ∈ a :: l, -1 ≤ v ∧ v ≤ 57 := fun v hv => h.rg m.sel v (by rw [e]; exact hv)
    refine h.put (fun v hv => ?_) (fun h21 => ?_) ⟨la.1, la.2.1⟩ (keep fun hs => ?_) (fun _ h => h) fun h1 => ⟨fun hs => ?_, (h.no h1).2⟩
    · rcases List.mem_cons.1 hv with q | q
      · split at q
        · omega
        · exact q ▸ rg a (by simp)
      · exact rg v q
    · have p := h.pw m.sel h21; rw [e] at p
      refine List.pairwise_cons.2 ⟨fun b hb q => ?_, p⟩
      split
      · rename_i h27; exact la.2.2 (by rw [← h27, e, ← q]; exact hb)
      · rcases List.mem_cons.1 hb with r | r
        · omega
        · exact (List.pairwise_cons.1 p).1 b r q
    · rcases List.mem_cons.1 hs with q | q
      · split at q
        · exact .inr (by omega)
        · exact .inl (by rw [e, q]; simp)
      · exact .inl (by rw [e]; exact q)
    · rcases List.mem_cons.1 hs with q | q
      · split at q
        · exact (h.no h1).2 q.symm
        · exact (h.no h1).1 m.sel (by rw [e, q]; simp)
      · exact (h.no h1).1 m.sel (by rw [e]; exact q)
  | @op a b l v e ha hr =>
    have rb := h.rg m.sel b (by rw [e]; simp)
    have rv : 0 ≤ v ∧ v ≤ 57 := by rcases hr with q | q | q <;> omega
    refine h.put (insr (fun x hx => h.rg m.sel x (by rw [e]; simp [hx])) (by omega)) (insp (fun h21 => ?_) fun h21 hs => ?_) ⟨la.1, la.2.1⟩ (keep fun hs => ?_) (fun _ h => h) fun h1 => ⟨fun hs => ?_, (h.no h1).2⟩
    · have p := h.pw m.sel h21; rw [e] at p
      exact (List.pairwise_cons.1 (List.pairwise_cons.1 p).2).2
    · have p := h.pw m.sel h21; rw [e] at p
      have := (List.pairwise_cons.1 p).1 (-1) (by simp [hs]) rfl
      rcases hr with q | q | q
      · omega
      · have := q.2.2.2 this; omega
      · exact absurd q.1 h21
    · rcases in_ins.1 hs with q | q
      · omega
      · exact .inl (by rw [e]; simp [q])
    · rcases in_ins.1 hs with q | q
      · omega
      · exact (h.no h1).1 m.sel (by rw [e]; simp [q])


theorem mg_tab : ∀ a < 58, ∀ b < 58, a = 0 ∨ b < a ∨ ((b : Nat) : Int).fmod (a : Nat) < 48 ∧ (((b : Nat) : Int).fmod (a : Nat) ≤ 10 ∨ 10 < a ∧ a < 48) := by decide +kernel
theorem mn_tab : ∀ a < 58, a ≠ 0 → (-1 : Int).fmod (a : Nat) = a - 1 := by decide
theorem res_of (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) {m : Mem} {a b l v} (h : In m) (e : m.sto m.sel = a :: b :: l) (hv : (if a = 0 then none else some (w (b.fmod a))) = some v) :
    Res (m.sel = 21) a b v := by
  split at hv
  · cases hv
  · rename_i h0
    have ra := h.rg m.sel a (by rw [e]; simp)
    have rb := h.rg m.sel b (by rw [e]; simp)
    by_cases ha : a = -1
    · subst ha
      have := md_one (b+1).toNat (by omega)
      rw [show (((b+1).toNat : Nat) : Int) - 1 = b by omega] at this
      rw [this, hw _ (by omega) (by omega)] at hv; cases hv
      exact .inr (.inl ⟨by omega, by omega, .inl (by omega), fun _ => rfl⟩)
    · by_cases hb : b = -1
      · subst hb
        have := mn_tab a.toNat (by omega) (by omega)
        rw [show ((a.toNat : Nat) : Int) = a by omega] at this
        rw [this, hw _ (by omega) (by omega)] at hv; cases hv
        by_cases h21 : m.sel = 21
        · exact .inr (.inr ⟨h21, rfl, by omega, rfl⟩)
        · have p := h.pw m.sel h21; rw [e] at p
          have := (List.pairwise_cons.1 p).1 (-1) (by simp) rfl; omega
      · have t1 := md_tab a.toNat (by omega) b.toNat (by omega) (by omega)
        have t2 := md_lt a.toNat (by omega) b.toNat
        have t3 := ((mg_tab a.toNat (by omega) b.toNat (by omega)).resolve_left (by omega))
        rw [show ((a.toNat : Nat) : Int) = a by omega, show ((b.toNat : Nat) : Int) = b by omega] at t1 t2 t3
        rw [hw _ (by omega) (by omega)] at hv; cases hv
        by_cases hab : b < a
        · exact .inl ⟨t2 (by omega), by omega, hab⟩
        · have := t3.resolve_left (by omega)
          exact .inr (.inl ⟨t1.1, this.1, this.2.imp id (fun h => by omega), fun h => by omega⟩)

theorem mm_of (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osm j (fetch g k)) {n k m T} (hI : In m) (h : eval w g (n+1) k m = some T) :
    T = [] ∨ ∃ o m' k' T', Mm j m o m' ∧ In m' ∧ eval w g n k' m' = some T' ∧ T = o ++ T' := by
  have ok : ∀ {f o m'}, exec w (fetch g k) m = .ok f o m' → Mm j m o m' → T = [] ∨ ∃ o m' k' T', Mm j m o m' ∧ In m' ∧ eval w g n k' m' = some T' ∧ T = o ++ T' := fun {f o m'} e hm => by
    simp only [eval, e] at h
    obtain ⟨x, e2, e3⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨o, m', _, x, hm, hI.step hm, e2, e3.symm⟩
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
    · cases hv : (if a = 0 then none else some (w (b.fmod a))) with
      | none => simp only [eval, e, exec, bin, hs, hv] at h; cases h
      | some v => exact ok (by rw [e]; simp only [exec, bin, hs, hv] <;> rfl) (.op hs (hI.rg m.sel a (by rw [hs]; simp)).2 (res_of hw hI hs hv))
  · exact ok (by rw [e]; rfl) (.sel (.inl rfl))
  · exact ok (by rw [e]; rfl) (.sel (.inr rfl))

/-! ### 글자마다 있는 곳이 하나이다 -/

/-- 큐에서 t 이상의 값은 맨 앞의 여벌 말고는 하나씩이다. -/
def Cq (t : Int) (l : List Int) : Prop := ∃ i a L, l = List.replicate i a ++ L ∧ (i = 0 ∨ ∃ L', L = a :: L') ∧ L.Pairwise fun u v => u = v → u < t
theorem Cq.nil {t} : Cq t [] := ⟨0, 0, [], rfl, .inl rfl, .nil⟩
theorem Cq.up {t t' l} (h : Cq t l) (ht : t ≤ t') : Cq t' l := by
  obtain ⟨i, a, L, h1, h2, h3⟩ := h
  exact ⟨i, a, L, h1, h2, h3.imp fun h e => by have := h e; omega⟩
theorem Cq.tail {t a l} (h : Cq t (a :: l)) : Cq t l := by
  obtain ⟨i, b, L, h1, h2, h3⟩ := h
  rcases i with _ | i
  · simp only [List.replicate_zero, List.nil_append] at h1
    subst h1; exact ⟨0, a, l, rfl, .inl rfl, (List.pairwise_cons.1 h3).2⟩
  · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1
    exact ⟨i, b, L, h1.2, h2.imp (fun h => by omega) id, h3⟩
theorem Cq.snoc {t v l} (h : Cq t l) (hv : t ≤ v → v ∉ l) : Cq t (l ++ [v]) := by
  obtain ⟨i, a, L, h1, h2, h3⟩ := h
  refine ⟨i, a, L ++ [v], by rw [h1]; simp, h2.imp id fun ⟨L', e⟩ => ⟨L' ++ [v], by rw [e]; rfl⟩, List.pairwise_append.2 ⟨h3, by simp, fun u hu x hx e => ?_⟩⟩
  rw [List.mem_singleton.1 hx] at e
  subst e
  have : ¬ t ≤ u := fun h => hv h (by rw [h1]; simp [hu])
  omega
theorem Cq.dup {t a l} (h : Cq t (a :: l)) : Cq t (a :: a :: l) := by
  obtain ⟨i, b, L, h1, h2, h3⟩ := h
  rcases i with _ | i
  · simp only [List.replicate_zero, List.nil_append] at h1
    exact ⟨1, a, a :: l, rfl, .inr ⟨l, rfl⟩, h1 ▸ h3⟩
  · have hb : b = a := by simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1; exact h1.1.symm
    subst hb
    exact ⟨i+2, b, L, by rw [List.replicate_succ, List.cons_append, ← h1], .inr (h2.resolve_left (by omega)), h3⟩
/-- 맨 앞의 a 와 그 다음이 다르면 a 는 하나뿐이다. -/
theorem Cq.one {t a b l} (h : Cq t (a :: b :: l)) (hab : b ≠ a) (ha : t ≤ a) : a ∉ b :: l := by
  obtain ⟨i, c, L, h1, h2, h3⟩ := h
  rcases i with _ | i
  · simp only [List.replicate_zero, List.nil_append] at h1
    subst h1; exact fun h => by have := (List.pairwise_cons.1 h3).1 a h rfl; omega
  · exfalso
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1
    obtain ⟨rfl, h1⟩ := h1
    rcases i with _ | i
    · rcases h2 with h2 | ⟨L', rfl⟩
      · omega
      · simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h1; exact hab h1.1
    · simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h1; exact hab h1.1

/-- t 이상의 글자는 한 곳에만 있다. -/
structure Un (t : Int) (m : Mem) : Prop where
  lo : ∀ s s' v, v ∈ m.sto s → v ∈ m.sto s' → t ≤ v → s = s'
  la : t ≤ m.last → ∀ s, m.last ∈ m.sto s → s = 27
  cq : Cq t (m.sto 21)
  ip : ∀ c ∈ m.inp, t ≤ c.toNat → (∀ s, (c.toNat : Int) ∉ m.sto s) ∧ m.last ≠ c.toNat
  io : m.inp.Pairwise fun a b => t ≤ a.toNat → a ≠ b
theorem Un.up {t t' m} (h : Un t m) (ht : t ≤ t') : Un t' m :=
  ⟨fun s s' v a b c => h.lo s s' v a b (by omega), fun a => h.la (by omega), h.cq.up ht, fun c hc h' => h.ip c hc (by omega), h.io.imp fun p q => p (by omega)⟩

/-- 저장 공간 m.sel 의 내용을 l 로 바꾸어도 된다: l 의 큰 값은 전에도 거기 있었다. -/
theorem Un.set {t m l} (h : Un t m) (hl : ∀ v ∈ l, t ≤ v → v ∈ m.sto m.sel) (hq : m.sel = 21 → Cq t l) : Un t (m.set m.sel l) := by
  have mm : ∀ {s v}, v ∈ (m.set m.sel l).sto s → t ≤ v → v ∈ m.sto s := fun {s v} hv ht => by
    rw [set_at] at hv; split at hv
    · rename_i e; subst e; exact hl v hv ht
    · exact hv
  refine ⟨fun s s' v a b c => h.lo s s' v (mm a c) (mm b c) c, fun a s b => h.la a s (mm b a), ?_, fun c hc h' => ⟨fun s hs => (h.ip c hc h').1 s (mm hs h'), (h.ip c hc h').2⟩, h.io⟩
  rw [set_at]; split
  · rename_i e; exact hq e.symm
  · exact h.cq

/-- 큐에서 앞의 a 를 써서 다음 b 를 보냈다. a 가 없어진다. -/
theorem Un.lost {t m a b l v} (h : Un t m) (h21 : m.sel = 21) (e : m.sto m.sel = a :: b :: l) (ha : t ≤ a) (hab : b < a) (hv : v < a) :
    Un a (m.set m.sel (l ++ [v])) ∧ (∀ s, a ∉ (m.set m.sel (l ++ [v])).sto s) ∧ m.last ≠ a := by
  have e' : m.sto 21 = a :: b :: l := h21 ▸ e
  have one := (e' ▸ h.cq : Cq t (a :: b :: l)).one (by omega) ha
  refine ⟨(h.up ha).set (fun x hx hx' => ?_) (fun _ => ((e' ▸ (h.up ha).cq : Cq a (a :: b :: l)).tail.tail).snoc fun h => by omega), fun s hs => ?_, fun h' => ?_⟩
  · rcases List.mem_append.1 hx with q | q
    · rw [e]; simp [q]
    · rw [List.mem_singleton.1 q] at hx'; omega
  · rw [set_at] at hs; split at hs
    · rcases List.mem_append.1 hs with q | q
      · exact one (by simp [q])
      · have := List.mem_singleton.1 q; omega
    · rename_i hs'; exact hs' (h.lo s m.sel a hs (by rw [e]; simp) ha)
  · have := h.la (by omega) m.sel (by rw [h', e]; simp); omega

/-- t 이상의 값은 전에도 있었거나, 통로의 마지막 값이거나, 새로 읽은 것이거나, 큐에서 -1 을 a 로 나눈 a - 1 이다. -/
def Old (t : Int) (m m' : Mem) : Prop := ∀ v, t ≤ v → ((∃ s, v ∈ m'.sto s) ∨ v = m'.last) → (∃ s, v ∈ m.sto s) ∨ v = m.last ∨ (∃ c ∈ m.inp, v = c.toNat) ∨ ∃ a l, m.sel = 21 ∧ m.sto m.sel = a :: (-1) :: l ∧ 0 < a ∧ a ≤ 57 ∧ v = a - 1 ∧ m' = m.set m.sel (l ++ [v])
theorem Mm.old {t m o m'} (hm : Mm j m o m') (h0 : 48 ≤ t) : Old t m m' := by
  intro v ht hv
  have st : ∀ {G : Prop} {l s}, (v ∈ l → G) → ((∃ s, v ∈ m.sto s) → G) → v ∈ (m.set m.sel l).sto s → G := fun h1 h2 hv => by
    rw [set_at] at hv; split at hv
    · exact h1 hv
    · exact h2 ⟨_, hv⟩
  cases hm with
  | id => exact Or.imp _root_.id .inl hv
  | sel => exact Or.imp _root_.id .inl hv
  | pop e | pr e =>
    rcases hv with ⟨s, hv⟩ | hv
    · exact st (fun hx => .inl ⟨m.sel, by rw [e]; simp [hx]⟩) .inl hv
    · exact .inr (.inl hv)
  | @rd c r e =>
    have hc : c ∈ m.inp := by rw [e]; simp
    rcases hv with ⟨s, hv⟩ | hv
    · refine st (l := ins m.sel (c.toNat : Int) (m.sto m.sel)) (s := s) (fun hx => ?_) .inl hv
      rcases in_ins.1 hx with q | q
      · exact .inr (.inr (.inl ⟨c, hc, q⟩))
      · exact .inl ⟨_, q⟩
    · have hv : v = if m.sel = 27 then (c.toNat : Int) else m.last := hv
      split at hv
      · exact .inr (.inr (.inl ⟨c, hc, hv⟩))
      · exact .inr (.inl hv)
  | eof e =>
    rcases hv with ⟨s, hv⟩ | hv
    · refine st (l := ins m.sel (-1) (m.sto m.sel)) (s := s) (fun hx => ?_) .inl hv
      rcases in_ins.1 hx with q | q
      · omega
      · exact .inl ⟨_, q⟩
    · have hv : v = if m.sel = 27 then (-1 : Int) else m.last := hv
      split at hv
      · omega
      · exact .inr (.inl hv)
  | @dup a l e =>
    rcases hv with ⟨s, hv⟩ | hv
    · refine st (fun hx => ?_) .inl hv
      rcases List.mem_cons.1 hx with q | q
      · split at q
        · exact .inr (.inl q)
        · exact .inl ⟨m.sel, by rw [e, q]; simp⟩
      · exact .inl ⟨m.sel, by rw [e]; exact q⟩
    · exact .inr (.inl hv)
  | @op a b l u e ha hr =>
    rcases hv with ⟨s, hv⟩ | hv
    · refine st (fun hx => ?_) .inl hv
      rcases in_ins.1 hx with q | q
      · rcases hr with r | r | r
        · exact .inl ⟨m.sel, by rw [e, q, r.1]; simp⟩
        · omega
        · refine .inr (.inr (.inr ⟨a, l, r.1, by rw [e, r.2.1], r.2.2.1, ha, by rw [q, r.2.2.2], ?_⟩))
          rw [q]; unfold ins; rw [if_pos r.1]
      · exact .inl ⟨m.sel, by rw [e]; simp [q]⟩
    · exact .inr (.inl hv)

/-- 한 걸음 뒤에도 하나씩이거나, 큐에서 t 이상의 a 가 없어졌다. -/
theorem Un.step {t m o m'} (h : Un t m) (h0 : 48 ≤ t) (hm : Mm j m o m') : Un t m' ∨ ∃ a, t ≤ a ∧ a ≤ 57 ∧ Un a m' ∧ (∀ s, a ∉ m'.sto s) ∧ m'.last ≠ a ∧ m'.inp = m.inp ∧ (∃ s, a ∈ m.sto s) := by
  cases hm with
  | id => exact .inl h
  | sel => exact .inl ⟨h.lo, h.la, h.cq, h.ip, h.io⟩
  | pop e => exact .inl (h.set (fun v hv _ => by rw [e]; simp [hv]) fun h21 => (e ▸ h21 ▸ h.cq : Cq t _).tail)
  | pr e => exact .inl (h.set (fun v hv _ => by rw [e]; simp [hv]) fun h21 => (e ▸ h21 ▸ h.cq : Cq t _).tail)
  | @rd c r e =>
    have io := h.io; rw [e] at io
    have io := List.pairwise_cons.1 io
    have ipc := h.ip c (by rw [e]; simp)
    have mm : ∀ {s v}, v ∈ ({ m with inp := r }.push m.sel (c.toNat : Int)).sto s → v ∈ m.sto s ∨ s = m.sel ∧ v = c.toNat := fun {s v} hv => by
      rw [push_at] at hv; split at hv
      · rename_i e'; subst e'; exact (in_ins.1 hv).elim (fun q => .inr ⟨rfl, q⟩) .inl
      · exact .inl hv
    refine .inl ⟨fun s s' v a b ht => ?_, fun ht s hs => ?_, ?_, fun c' hc ht => ⟨fun s hs => ?_, ?_⟩, io.2⟩
    · rcases mm a with q | ⟨q1, q2⟩ <;> rcases mm b with q' | ⟨q1', q2'⟩
      · exact h.lo s s' v q q' ht
      · subst q2'; exact absurd q ((ipc ht).1 s)
      · subst q2; exact absurd q' ((ipc ht).1 s')
      · rw [q1, q1']
    · have hl : ({ m with inp := r }.push m.sel (c.toNat : Int)).last = if m.sel = 27 then (c.toNat : Int) else m.last := rfl
      rw [hl] at ht hs
      split at ht
      · rename_i h27; rw [if_pos h27] at hs
        rcases mm hs with q | ⟨q, _⟩
        · exact absurd q ((ipc ht).1 s)
        · omega
      · rename_i h27; rw [if_neg h27] at hs
        rcases mm hs with q | ⟨_, q⟩
        · exact h.la ht s q
        · exact absurd q (ipc (by omega)).2
    · rw [push_at]; split
      · rename_i e'; show Cq t (ins m.sel _ (m.sto m.sel)); rw [← e']
        exact h.cq.snoc fun ht => (ipc ht).1 21
      · exact h.cq
    · have := h.ip c' (by rw [e]; exact List.mem_cons_of_mem _ hc) ht
      rcases mm hs with q | ⟨_, q⟩
      · exact this.1 s q
      · exact io.1 c' hc (by omega) (Char.ext (UInt32.toNat_inj.1 (Int.ofNat.inj q.symm)))
    · have := h.ip c' (by rw [e]; exact List.mem_cons_of_mem _ hc) ht
      show (if m.sel = 27 then (c.toNat : Int) else m.last) ≠ _
      split
      · exact fun q => io.1 c' hc (by omega) (Char.ext (UInt32.toNat_inj.1 (Int.ofNat.inj q)))
      · exact this.2
  | eof e =>
    have h' : Un t (m.set m.sel (ins m.sel (-1) (m.sto m.sel))) := h.set (fun v hv ht => (in_ins.1 hv).resolve_left (by omega)) fun h21 => by
      rw [h21]; exact h.cq.snoc fun ht => by omega
    refine .inl ⟨h'.lo, fun ht s hs => ?_, h'.cq, fun c hc => ?_, h'.io⟩
    rotate_left
    · have hc : c ∈ m.inp := hc
      rw [e] at hc; cases hc
    have hl : (m.push m.sel (-1)).last = if m.sel = 27 then -1 else m.last := rfl
    rw [hl] at ht hs
    split at ht
    · omega
    · rename_i h27; rw [if_neg h27] at hs; exact h'.la ht s hs
  | @dup a l e =>
    by_cases h27 : m.sel = 27
    · rw [if_pos h27]
      have mm : ∀ {s v}, v ∈ (m.set m.sel (m.last :: a :: l)).sto s → v ∈ m.sto s ∨ s = 27 ∧ v = m.last := fun {s v} hv => by
        rw [set_at] at hv; split at hv
        · rename_i e'; subst e'
          rcases List.mem_cons.1 hv with q | q
          · exact .inr ⟨h27, q⟩
          · exact .inl (by rw [e]; exact q)
        · exact .inl hv
      refine .inl ⟨fun s s' v p q ht => ?_, fun ht s hs => ?_, ?_, fun c hc ht => ⟨fun s hs => ?_, (h.ip c hc ht).2⟩, h.io⟩
      · rcases mm p with r | ⟨r1, r2⟩ <;> rcases mm q with r' | ⟨r1', r2'⟩
        · exact h.lo s s' v r r' ht
        · subst r2'; rw [r1']; exact h.la ht s r
        · subst r2; rw [r1]; exact (h.la ht s' r').symm
        · rw [r1, r1']
      · rcases mm hs with r | ⟨r, _⟩
        · exact h.la ht s r
        · exact r
      · rw [set_at, if_neg (by omega)]; exact h.cq
      · rcases mm hs with r | ⟨_, r⟩
        · exact (h.ip c hc ht).1 s r
        · exact (h.ip c hc ht).2 r.symm
    · rw [if_neg h27]
      refine .inl (h.set (fun v hv _ => ?_) fun h21 => ?_)
      · rw [e]; rcases List.mem_cons.1 hv with q | q
        · simp [q]
        · exact q
      · exact (e ▸ h21 ▸ h.cq : Cq t (a :: l)).dup
  | @op a b l v e ha hr =>
    by_cases h21 : m.sel = 21
    · have hc : Cq t (a :: b :: l) := by have := h.cq; rwa [← h21, e] at this
      have hi : ins m.sel v l = l ++ [v] := by unfold ins; rw [if_pos h21]
      rw [hi]
      have small : v < t → Un t (m.set m.sel (l ++ [v])) := fun hv => h.set (fun x hx hx' => by
        rcases List.mem_append.1 hx with q | q
        · rw [e]; simp [q]
        · rw [List.mem_singleton.1 q] at hx'; omega) fun _ => hc.tail.tail.snoc fun _ => by omega
      have big : t ≤ a → b < a → v < a → _ := fun h1 h2 h3 => h.lost h21 e h1 h2 h3
      by_cases hv : v < t
      · exact .inl (small hv)
      · have : b < a ∧ v < a := by rcases hr with q | q | q <;> omega
        have := big (by omega) this.1 this.2
        exact .inr ⟨a, by rcases hr with q | q | q <;> omega, ha, this.1, this.2.1, this.2.2, rfl, m.sel, by rw [e]; simp⟩
    · have hi : ins m.sel v l = v :: l := by unfold ins; rw [if_neg h21]
      rw [hi]
      refine .inl (h.set (fun x hx hx' => ?_) fun h => absurd h h21)
      rcases List.mem_cons.1 hx with q | q
      · rcases hr with r | r | r
        · rw [e, q, r.1]; simp
        · omega
        · exact absurd r.1 h21
      · rw [e]; simp [q]


/-- p 부터 57 까지가 커지는 차례로 모두 남아 있다. -/
def Up (p : Int) (T : List Char) : Prop := (∀ x y : Int, p ≤ x → x < y → y ≤ 57 → Bfr x y T = true) ∧ ∃ d ∈ T, (d.toNat : Int) = 57
theorem Up.mono {p q T} (h : Up p T) (hq : p ≤ q) : Up q T := ⟨fun x y a => h.1 x y (by omega), h.2⟩
theorem Up.tl {p c T} (h : Up p (c :: T)) (hp : p ≤ 57) (hc : ¬ (p ≤ c.toNat ∧ (c.toNat : Int) ≤ 57)) : Up p T := by
  refine ⟨fun x y a b d => (bfr_tl (h.1 x y a b d) (by omega)).1, ?_⟩
  obtain ⟨d, hd, e⟩ := h.2
  rcases List.mem_cons.1 hd with q | q
  · subst q; omega
  · exact ⟨d, q, e⟩
/-- 맨 처음 찍히는 큰 글자는 p 이다. -/
theorem Up.hd {p c T} (h : Up p (c :: T)) (hc : p < c.toNat ∧ (c.toNat : Int) ≤ 57) : False := by
  have := h.1 p c.toNat (Int.le_refl _) hc.1 hc.2
  unfold Bfr at this; rw [if_pos rfl] at this; cases this

theorem pr_eq {a : Int} {c : Char} (h : chr a = c) (hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57) : a = c.toNat := chr_code (by omega) h

/-- 필요한 글자 하나가 없으면 끝낼 수 없다. 다시 만들면 더 큰 글자가 없어진다. -/
theorem short (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osm j (fetch g k)) :
    ∀ n k m T p, In m → 50 ≤ p → p ≤ 57 → Un p m → (∀ s, p ∉ m.sto s) → m.last ≠ p → (∀ c ∈ m.inp, (c.toNat : Int) ≠ p) → Up p T → eval w g n k m = some T → False := by
  intro n; induction n with
  | zero => intro k m T p _ _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro k m T p hI hp hp' hU h1 h2 h3 hT h
    rcases mm_of hw hok hI h with rfl | ⟨o, m', k', T', hm, hI', ev, rfl⟩
    · obtain ⟨_, d, hd, _⟩ := hT; cases hd
    have inp' : ∀ c ∈ m'.inp, c ∈ m.inp := fun c hc => by
      cases hm with
      | rd e => rw [e]; exact List.mem_cons_of_mem _ hc
      | _ => exact hc
    have h3' : ∀ c ∈ m'.inp, (c.toNat : Int) ≠ p := fun c hc => h3 c (inp' c hc)
    have hT' : Up p T' := by
      cases hm with
      | @pr a l e =>
        refine Up.tl (c := chr a) hT hp' fun hc => ?_
        have ha : a = (chr a).toNat := pr_eq rfl (by omega)
        by_cases hq : a = p
        · exact h1 m.sel (by rw [e, hq]; simp)
        · exact Up.hd (c := chr a) hT ⟨by omega, hc.2⟩
      | _ => exact hT
    rcases hU.step (by omega) hm with hU' | ⟨a, a1, a2, a3, a4, a5, a6, s, a7⟩
    · by_cases hs : (∃ s, p ∈ m'.sto s) ∨ p = m'.last
      · rcases hm.old (by omega) p (Int.le_refl _) hs with ⟨s, q⟩ | q | ⟨c, hc, q⟩ | ⟨a, l, q1, q2, _, q3, q4, q5⟩
        · exact (h1 s q).elim
        · exact (h2 q.symm).elim
        · exact (h3 c hc q.symm).elim
        · have L := hU.lost (v := p) q1 q2 (by omega) (by omega) (by omega)
          rw [← q5] at L
          have la : m'.last = m.last := by rw [q5]; rfl
          refine ih k' m' T' a hI' (by omega) q3 L.1 L.2.1 (by rw [la]; exact L.2.2) (fun c hc e => ?_) (hT'.mono (by omega)) ev
          exact (hU.ip c (inp' c hc) (by omega)).1 m.sel (by rw [q2, e]; simp)
      · exact ih k' m' T' p hI' hp hp' hU' (fun s h => hs (.inl ⟨s, h⟩)) (fun h => hs (.inr h.symm)) h3' hT' ev
    · refine ih k' m' T' a hI' (by omega) a2 a3 a4 a5 (fun c hc e => ?_) (hT'.mono a1) ev
      exact (hU.ip c (inp' c hc) (by omega)).1 s (e ▸ a7)


/-- 산술이 아닌 걸음은 `Shelf.lean` 의 걸음과 같다. -/
theorem Mm.mv {m o m'} (h : Mm j m o m') : Mv j m o m' ∨ o = [] ∧ ∃ a b l v, m.sto m.sel = a :: b :: l ∧ a ≤ 57 ∧ Res (m.sel = 21) a b v ∧ m' = m.set m.sel (ins m.sel v l) := by
  cases h with
  | id => exact .inl .id
  | sel h => exact .inl (.sel h)
  | pop e => exact .inl (.pop e)
  | pr e => exact .inl (.pr e)
  | rd e => exact .inl (.rd e)
  | eof e => exact .inl (.eof e)
  | dup e => exact .inl (.dup e)
  | op e h1 h2 => exact .inr ⟨rfl, _, _, _, _, e, h1, h2, rfl⟩

/-- 다른 값을 넣어도 막힌 것은 그대로이다. -/
theorem Blk.put {x y v : Int} {m l t} (B : Blk x y m t) (hl : l.Sublist (m.sto m.sel)) (h1 : v ≠ x) (h2 : v ≠ y) : Blk x y (m.set m.sel (ins m.sel v l)) t := by
  refine ⟨fun s u hu hq => ?_, ?_, B.la, B.ip⟩
  · rw [set_at] at hu; split at hu
    · rename_i e; subst e
      rcases in_ins.1 hu with q | q
      · subst q; exact absurd hq (by simp [h1, h2])
      · exact B.lo _ u (hl.subset q) hq
    · exact B.lo s u hu hq
  · rw [set_at]; split
    · rename_i e; subst e
      have p := B.pw.sublist hl
      unfold ins; split
      · refine List.pairwise_append.2 ⟨p, by simp, fun a _ b hb e => ?_⟩
        rw [List.mem_singleton.1 hb] at e; exact h2 e.2
      · exact List.pairwise_cons.2 ⟨fun a _ e => h1 e.1, p⟩
    · exact B.pw

/-- y 가 x 를 막고 있으면 끝낼 수 없다. -/
theorem jam (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osm j (fetch g k)) {x y : Int} (hx : 50 ≤ x) (hxy : x < y) (hy : y ≤ 57) :
    ∀ n k m T t, In m → Un x m → Blk x y m t → Up x T → eval w g n k m = some T → False := by
  intro n; induction n with
  | zero => intro k m T t _ _ _ _ h; cases h
  | succ n ih =>
    intro k m T t hI hU B hT h
    rcases mm_of hw hok hI h with rfl | ⟨o, m', k', T', hm, hI', ev, rfl⟩
    · obtain ⟨_, d, hd, _⟩ := hT; cases hd
    have inp' : ∀ c ∈ m'.inp, c ∈ m.inp := fun c hc => by
      cases hm with
      | rd e => rw [e]; exact List.mem_cons_of_mem _ hc
      | _ => exact hc
    -- 큰 글자가 없어졌으면 끝이다
    have gone : ∀ a, x ≤ a → a ≤ 57 → Un a m' → (∀ s, a ∉ m'.sto s) → m'.last ≠ a → (∃ s, a ∈ m.sto s) → Up a T' → False := fun a a1 a2 a3 a4 a5 ⟨s, a7⟩ hT' =>
      short hw hok n k' m' T' a hI' (by omega) a2 a3 a4 a5 (fun c hc e => (hU.ip c (inp' c hc) (by omega)).1 s (e ▸ a7)) hT' ev
    have hU' : (∀ a, x ≤ a → Up a T') → Un x m' := fun hT' => by
      rcases hU.step (by omega) hm with h | ⟨a, a1, a2, a3, a4, a5, a6, a7⟩
      · exact h
      · exact (gone a a1 a2 a3 a4 a5 a7 (hT' a a1)).elim
    rcases hm.mv with hv | ⟨rfl, a, b, l, v, e, ha, hr, e'⟩
    · have B' := B.step (by omega) (by omega) (by omega) hv
      cases hm with
      | @pr a l e =>
        have hT : Up x (chr a :: T') := hT
        by_cases hc : x ≤ (chr a).toNat ∧ ((chr a).toNat : Int) ≤ 57
        · have ha : a = (chr a).toNat := pr_eq rfl (by omega)
          by_cases hq : a = x
          · have hT' : Up y T' := by
              refine Up.tl (hT.mono (by omega)) hy (by omega)
            have ht : m.sel = t := B.lo m.sel a (by rw [e]; simp) (.inl hq)
            have p := B.pw; rw [← ht, e] at p
            have hU2 : Un y (m.set m.sel l) := (hU.up (by omega)).set (fun v hv _ => by rw [e]; simp [hv]) fun h21 => (e ▸ h21 ▸ (hU.up (by omega : x ≤ y)).cq : Cq y (a :: l)).tail
            refine short hw hok n k' _ T' y hI' (by omega) hy hU2 (fun s hs => ?_) B'.la.2 (fun c hc => (B'.ip c hc).2) hT' ev
            have := B'.lo s y hs (.inr rfl)
            subst this
            rw [set_at, if_pos ht.symm] at hs
            exact (List.pairwise_cons.1 p).1 _ hs ⟨hq, rfl⟩
          · exact Up.hd hT ⟨by omega, hc.2⟩
        · have hT' := Up.tl hT (by omega) hc
          exact ih k' _ T' t hI' (hU' fun a h => hT'.mono h) B' hT' ev
      | _ => exact ih k' _ T' t hI' (hU' fun a h => hT.mono h) B' hT ev
    · have hs : l.Sublist (m.sto m.sel) := by rw [e]; exact (List.sublist_cons_self ..).trans (List.sublist_cons_self ..)
      subst e'
      have hUU := hU' fun a h => hT.mono h
      by_cases h21 : m.sel = 21
      · by_cases hv : v < x
        · exact ih k' _ T' t hI' hUU (B.put hs (by omega) (by omega)) hT ev
        · have L := hU.lost (v := v) h21 e (by rcases hr with q | q | q <;> omega) (by rcases hr with q | q | q <;> omega) (by rcases hr with q | q | q <;> omega)
          rw [show l ++ [v] = ins m.sel v l by unfold ins; rw [if_pos h21]] at L
          exact gone a (by rcases hr with q | q | q <;> omega) ha L.1 L.2.1 L.2.2 ⟨m.sel, by rw [e]; simp⟩ (hT.mono (by rcases hr with q | q | q <;> omega))
      · rcases hr with q | q | q
        · have B' := B.step (j := j) (by omega) (by omega) (by omega) (.pop e)
          rw [show b :: l = ins m.sel v l by unfold ins; rw [if_neg h21, q.1]] at B'
          exact ih k' _ T' t hI' hUU B' hT ev
        · exact ih k' _ T' t hI' hUU (B.put hs (by omega) (by omega)) hT ev
        · exact absurd q.1 h21

/-! ### `-` 를 읽을 때까지 -/

/-- `-` 까지 읽은 뒤에는 이미 늦었다. -/
theorem fin_s (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osm j (fetch g k)) {n k m T} (hI : In m) (hU : Un 50 m) (O : Ord 1 j m ['1', '\n']) (hi : m.inp = ['1', '\n'])
    (hT : Up 50 T) (h : eval w g n k m = some T) : False := by
  have ni : ∀ c ∈ m.inp, (c.toNat : Int) < 50 := fun c hc => by
    rw [hi] at hc; have : ∀ c ∈ ['1', '\n'], (c.toNat : Int) < 50 := by decide
    exact this c hc
  have pres : ∀ v : Int, 50 ≤ v → v ≤ 57 → (∃ s, v ∈ m.sto s) ∨ v = m.last := fun v h1 h2 => by
    apply Classical.byContradiction; intro hn
    exact short hw hok n k m T v hI h1 h2 (hU.up h1) (fun s hs => hn (.inl ⟨s, hs⟩)) (fun q => hn (.inr q.symm)) (fun c hc => by have := ni c hc; omega) (hT.mono h1) h
  have fin : ∀ x y s, 50 ≤ x → x < y → y ≤ 57 → x ∈ m.sto s → y ∈ m.sto s → m.last ≠ x → m.last ≠ y → (if s = 21 then ix 1 y < ix 1 x else ix 1 x < ix 1 y) → False := fun x y s h1 h2 h3 h4 h5 h6 h7 h8 =>
    jam hw hok h1 h2 h3 n k m T s hI (hU.up h1)
      ⟨fun s' v hv hq => by
        rcases hq with rfl | rfl
        · exact O.uq _ _ _ hv h4 (by omega)
        · exact O.uq _ _ _ hv h5 (by omega),
       (O.pw s).imp fun {a b} p q => by
        have := p (by omega) (by omega); rw [q.1, q.2] at this
        split at h8 <;> rename_i h9 <;> simp only [h9, if_true, if_false] at this <;> omega,
       ⟨h6, h7⟩, fun c hc => by have := ni c hc; omega⟩ (hT.mono h1) h
  have blk : ∀ b : Int, b = 50 ∨ b = 54 → (∀ v, b ≤ v → v ≤ b + 3 → v ∉ m.sto 21) → False := fun b hb hq => by
    obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := four_in (P := fun v => v ∈ m.sto 0) (Q := fun v => v ∈ m.sto j) (b := b) (z := m.last) fun v h1 h2 => by
      rcases pres v (by omega) (by omega) with ⟨s, hs⟩ | q
      · rcases O.em s v hs with rfl | rfl | rfl
        · exact .inl hs
        · exact absurd hs (hq v h1 h2)
        · exact .inr (.inl hs)
      · exact .inr (.inr q)
    have hx : ix 1 x < ix 1 y := by unfold ix; split <;> split <;> omega
    rcases h6 with ⟨p, q⟩ | ⟨p, q⟩
    · exact fin x y 0 (by omega) h2 (by omega) p q h4.symm h5.symm (by rw [if_neg (by decide)]; exact hx)
    · have : j ≠ 21 := fun e => hq x h1 (by omega) (e ▸ p)
      exact fin x y j (by omega) h2 (by omega) p q h4.symm h5.symm (by rw [if_neg this]; exact hx)
  by_cases h1 : ∀ v : Int, 50 ≤ v → v ≤ 50 + 3 → v ∉ m.sto 21
  · exact blk 50 (.inl rfl) h1
  by_cases h2 : ∀ v : Int, 54 ≤ v → v ≤ 54 + 3 → v ∉ m.sto 21
  · exact blk 54 (.inr rfl) h2
  simp only [Classical.not_forall, Classical.not_not] at h1 h2
  obtain ⟨x, x1, x2, x3⟩ := h1
  obtain ⟨y, y1, y2, y3⟩ := h2
  refine fin x y 21 (by omega) (by omega) (by omega) x3 y3 (fun q => ?_) (fun q => ?_) (by rw [if_pos rfl]; unfold ix; split <;> split <;> omega)
  · have := (O.la (by omega)).2 21 (q ▸ x3); omega
  · have := (O.la (by omega)).2 21 (q ▸ y3); omega

/-- `-` 를 읽기 전에는 아무것도 찍을 수 없다. -/
theorem wait_s (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osm j (fetch g k)) {T0} (hT : Up 50 ('-' :: T0)) :
    ∀ n k m i, In m → Un 50 m → Ord 1 j m (i ++ ['-', '1', '\n']) → m.inp = i ++ ['-', '1', '\n'] → (∀ c ∈ i, (c.toNat : Int) ≤ 10 ∨ 48 ≤ (c.toNat : Int)) →
      (∀ s v, v ∈ m.sto s → v ≤ 10 ∨ 48 ≤ v) → (m.last ≤ 10 ∨ 48 ≤ m.last) → eval w g n k m = some ('-' :: T0) → False := by
  intro n; induction n with
  | zero => intro k m i _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro k m i hI hU O hi h0 h45 hl h
    rcases mm_of hw hok hI h with h | ⟨o, m', k', T', hm, hI', ev, he⟩
    · cases h
    have ne : m.inp ≠ [] := by rw [hi]; simp
    have inp' : ∀ c ∈ m'.inp, c ∈ m.inp := fun c hc => by
      cases hm with
      | rd e => rw [e]; exact List.mem_cons_of_mem _ hc
      | _ => exact hc
    have gone : ∀ a, 50 ≤ a → a ≤ 57 → Un a m' → (∀ s, a ∉ m'.sto s) → m'.last ≠ a → (∃ s, a ∈ m.sto s) → T' = '-' :: T0 → False := fun a a1 a2 a3 a4 a5 ⟨s, a7⟩ e =>
      short hw hok n k' m' T' a hI' (by omega) a2 a3 a4 a5 (fun c hc e => (hU.ip c (inp' c hc) (by omega)).1 s (e ▸ a7)) (e ▸ hT.mono a1) ev
    have hU' : T' = '-' :: T0 → Un 50 m' := fun e => by
      rcases hU.step (by omega) hm with h | ⟨a, a1, a2, a3, a4, a5, a6, a7⟩
      · exact h
      · exact (gone a a1 a2 a3 a4 a5 a7 e).elim
    have ev' : T' = '-' :: T0 → eval w g n k' m' = some ('-' :: T0) := fun e => e ▸ ev
    cases hm with
    | id => exact ih k' m i hI hU O hi h0 h45 hl (ev' he.symm)
    | @sel s hs => exact ih k' { m with sel := s } i hI' (hU' he.symm) ⟨hs.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), O.em, O.uq, O.pw, O.la, O.nw, O.io⟩ hi h0 h45 hl (ev' he.symm)
    | @pop a l q =>
      refine ih k' _ i hI' (hU' he.symm) (O.sub (by rw [q]; exact List.sublist_cons_self ..)) hi h0 (fun s v hv => ?_) hl (ev' he.symm)
      rw [set_at] at hv; split at hv
      · exact h45 m.sel v (by rw [q]; simp [hv])
      · exact h45 s v hv
    | @pr a l q =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have := chr_code (v := a) (c := '-') (by decide) he.1.symm
      have z : (('-' : Char).toNat : Int) = 45 := by decide
      have := h45 m.sel a (by rw [q]; simp); omega
    | @rd c r q =>
      rcases i with _ | ⟨d, i⟩
      · rw [hi] at q; cases q
        exact fin_s hw hok hI' (hU' he.symm) (O.read (r := ['1', '\n'])) rfl hT (ev' he.symm)
      · rw [hi] at q; cases q
        have hd := h0 c (by simp)
        refine ih k' _ i hI' (hU' he.symm) (O.read (r := i ++ ['-', '1', '\n'])) rfl (fun c h => h0 c (by simp [h])) (fun s v hv => ?_) ?_ (ev' he.symm)
        · rw [push_at] at hv; split at hv
          · rcases in_ins.1 hv with q | q
            · rw [q]; exact hd
            · exact h45 _ v q
          · exact h45 s v hv
        · show (if m.sel = 27 then (c.toNat : Int) else m.last) ≤ 10 ∨ 48 ≤ (if m.sel = 27 then (c.toNat : Int) else m.last)
          split
          · exact hd
          · exact hl
    | eof q => exact ne q
    | @dup a l q =>
      refine ih k' _ i hI' (hU' he.symm) (O.dup q) hi h0 (fun s v hv => ?_) hl (ev' he.symm)
      rw [set_at] at hv; split at hv
      · rcases List.mem_cons.1 hv with r | r
        · split at r
          · rw [r]; exact hl
          · exact h45 m.sel v (by rw [q, r]; simp)
        · exact h45 m.sel v (by rw [q]; exact r)
      · exact h45 s v hv
    | @op a b l v q ha hr =>
      have qa := h45 m.sel a (by rw [q]; simp)
      have qb := h45 m.sel b (by rw [q]; simp)
      have nb : b ≠ -1 := fun e => (hI.no ne).1 m.sel (by rw [q, e]; simp)
      have s2 : l.Sublist (m.sto m.sel) := by rw [q]; exact (List.sublist_cons_self ..).trans (List.sublist_cons_self ..)
      have hv45 : v ≤ 10 ∨ 48 ≤ v := by rcases hr with r | r | r <;> omega
      have fin : Ord 1 j (m.set m.sel (ins m.sel v l)) (i ++ ['-', '1', '\n']) → False := fun O2 => by
        refine ih k' _ i hI' (hU' he.symm) O2 hi h0 (fun s u hu => ?_) hl (ev' he.symm)
        rw [set_at] at hu; split at hu
        · rcases in_ins.1 hu with r | r
          · rw [r]; exact hv45
          · exact h45 m.sel u (by rw [q]; simp [r])
        · exact h45 s u hu
      have putv : v < 50 → False := fun hv => by
        have O2 := (O.sub s2).put (v := v) (by omega)
        have e2 : (m.set m.sel l).set m.sel (ins m.sel v ((m.set m.sel l).sto m.sel)) = m.set m.sel (ins m.sel v l) := by
          simp only [Mem.set, if_true]; congr 1; funext s; split <;> rfl
        have O2 : Ord 1 j (m.set m.sel (ins m.sel v l)) (i ++ ['-', '1', '\n']) := e2 ▸ O2
        exact fin O2
      by_cases hv : v < 50
      · exact putv hv
      · rcases hr with r | r | r
        · by_cases h21 : m.sel = 21
          · have L := hU.lost (v := v) h21 q (by omega) (by omega) (by omega)
            rw [show l ++ [v] = ins m.sel v l by unfold ins; rw [if_pos h21]] at L
            exact gone a (by omega) ha L.1 L.2.1 L.2.2 ⟨m.sel, by rw [q]; simp⟩ he.symm
          · refine fin ?_
            rw [show ins m.sel v l = b :: l by unfold ins; rw [if_neg h21, r.1]]
            exact O.sub (by rw [q]; exact List.sublist_cons_self ..)
        · omega
        · exact nb r.2.1

/-- **산술이 `라` 뿐이고 `ㅆ` 이 없으면, 저장 공간을 하나 더 골라 써도 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 이다. 글자가 몇 개든, 배치가 어떻든 그렇다. -/
theorem no_mod_shelf {src : List Char} (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Osm j (fetch (rows src) k)) : ¬ Solves w src := fun h => by
  obtain ⟨n, T, e, a⟩ := h [6, 7, 8, 9, 2, 3, 4, 5, 0, -1] (by unfold Valid; decide)
  have hi : inputText [6, 7, 8, 9, 2, 3, 4, 5, 0, -1] = "10\n6\n7\n8\n9\n2\n3\n4\n5\n0\n".toList ++ ['-', '1', '\n'] := by decide
  have hT : ∃ T0, T = '-' :: T0 ∧ Up 50 ('-' :: T0) := by
    have fin : ∀ T : List Char, (∀ x ∈ [50, 51, 52, 53, 54, 55, 56, (57 : Int)], ∀ y ∈ [50, 51, 52, 53, 54, 55, 56, (57 : Int)], x < y → Bfr x y T = true) ∧ (∃ d ∈ T, (d.toNat : Int) = 57) → Up 50 T :=
      fun T h => ⟨fun x y h1 h2 h3 => h.1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) y (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) h2, h.2⟩
    obtain ⟨v, hv⟩ := acc a
    have hs : text (sort [6, 7, 8, 9, 2, 3, 4, 5, 0, -1]) = "-1\n0\n2\n3\n4\n5\n6\n7\n8\n9".toList ++ ['\n'] := by decide
    rw [hs] at hv
    cases v
    · have := List.append_cancel_right (show T ++ ['\n'] = _ from hv)
      exact ⟨_, this, fin _ ⟨by decide, '9', by decide, by decide⟩⟩
    · have : T = "-1\n0\n2\n3\n4\n5\n6\n7\n8\n9".toList ++ ['\n'] := (List.append_nil T).symm.trans hv
      exact ⟨_, this, fin _ ⟨by decide, '9', by decide, by decide⟩⟩
  obtain ⟨T0, rfl, hT⟩ := hT
  refine wait_s hw hok hT n start (mem0 _) "10\n6\n7\n8\n9\n2\n3\n4\n5\n0\n".toList
    ⟨(fun s v h => by cases h), (fun s _ => .nil), ⟨by decide, by decide, fun h => by cases h⟩, by decide, fun _ => ⟨(fun s h => by cases h), by decide⟩⟩
    ⟨(fun s s' v h => by cases h), (fun h => absurd h (by decide)), .nil, (fun c _ h => ⟨(fun s h => by cases h), fun e => by have : (0 : Int) = c.toNat := e; omega⟩), ?_⟩
    ⟨.inl rfl, (fun s v h => by cases h), (fun s s' v h => by cases h), (fun s => .nil), (fun h => absurd h (by decide)), fun c hc hs => ⟨(fun s v h => by cases h), fun h => absurd h (by decide)⟩, ?_⟩ hi (by decide) (fun s v h => by cases h) (by decide) e
  · rw [show (mem0 [6, 7, 8, 9, 2, 3, 4, 5, 0, -1]).inp = _ from hi]; decide
  · decide

end Aheui
#print axioms Aheui.no_mod_shelf
