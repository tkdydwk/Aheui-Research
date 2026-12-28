import Lower64
/-! # `다` 만 쓰는 코드 (1): 큐가 자라려면 자라는 순환이 있어야 한다 -/
namespace Aheui

/-! ### 늘 앞으로만 갈 때의 길 -/

def nx (g : List (List Char)) (k : Ctl) : Ctl := next g k true
def it (g : List (List Char)) (k : Ctl) : Nat → Ctl
  | 0 => k
  | n+1 => nx g (it g k n)

/-- 명령 하나가 길이를 바꾸는 양 -/
def dl : Op → Int
  | .readChr => 1 | .dup => 1
  | .add => -1 | .br => -1 | .printChr => -1 | .pop => -1
  | _ => 0
/-- 명령이 실패하지 않으려면 있어야 하는 원소 수 -/
def nd : Op → Nat
  | .add => 2 | .br => 1 | .printChr => 1 | .pop => 1 | .dup => 1
  | _ => 0

def Sm (g : List (List Char)) (k : Ctl) : Nat → Int
  | 0 => 0
  | n+1 => Sm g k n + dl (fetch g (it g k n))

variable {g : List (List Char)}

theorem it_add (k a b) : it g k (a + b) = it g (it g k a) b := by
  induction b with
  | zero => rfl
  | succ b ih => show nx g (it g k (a+b)) = nx g (it g (it g k a) b); rw [ih]

theorem sm_add (k a b) : Sm g k (a + b) = Sm g k a + Sm g (it g k a) b := by
  induction b with
  | zero => simp [Sm]
  | succ b ih =>
    show Sm g k (a+b) + dl (fetch g (it g k (a+b))) = Sm g k a + (Sm g (it g k a) b + dl (fetch g (it g (it g k a) b)))
    rw [ih, it_add]; omega

theorem dl_le (o) : dl o ≤ 1 := by cases o <;> simp [dl]

/-- 길을 따라 `f` 를 더한 값 -/
def Su (f : Op → Int) (g : List (List Char)) (k : Ctl) : Nat → Int
  | 0 => 0
  | n+1 => Su f g k n + f (fetch g (it g k n))
/-- 큐의 앞에서 빠지는 양. `다` 가 넣는 합과 `밯` 이 넣는 글자는 뒤로 간다. -/
def cs : Op → Int
  | .add => 2 | .br => 1 | .printChr => 1 | .pop => 1 | .dup => -1
  | _ => 0
def ip : Op → Int | .printChr => 1 | _ => 0
def ir : Op → Int | .readChr => 1 | _ => 0

theorem su_add {f} (k a b) : Su f g k (a + b) = Su f g k a + Su f g (it g k a) b := by
  induction b with
  | zero => simp [Su]
  | succ b ih =>
    show Su f g k (a+b) + f (fetch g (it g k (a+b))) = Su f g k a + (Su f g (it g k a) b + f (fetch g (it g (it g k a) b)))
    rw [ih, it_add]; omega
theorem su_front {f} (k n) : Su f g k (n+1) = f (fetch g k) + Su f g (nx g k) n := by
  rw [Nat.add_comm, su_add]; simp [Su, it]
theorem su_mono {f : Op → Int} (h : ∀ o, 0 ≤ f o) (k) {a b} (hab : a ≤ b) : Su f g k a ≤ Su f g k b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction c with
  | zero => exact Int.le_refl _
  | succ c ih =>
    have h1 := ih (by omega)
    have h2 := h (fetch g (it g k (a+c)))
    exact Int.le_trans h1 (Int.le_add_of_nonneg_right h2)
theorem it_per {k L} (h : it g k L = k) : ∀ w, it g k (L * w) = k := by
  intro w; induction w with
  | zero => rfl
  | succ w ih => rw [Nat.mul_succ, it_add, ih, h]
theorem su_per {f k L} (h : it g k L = k) : ∀ w : Nat, Su f g k (L * w) = w * Su f g k L := by
  intro w; induction w with
  | zero => simp [Su]
  | succ w ih => rw [Nat.mul_succ, su_add, it_per h, ih]; simp [Int.add_mul]
theorem sm_su (k) : ∀ n, Sm g k n + Su cs g k n = Su (fun o => dl o + cs o) g k n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp only [Sm, Su]; omega

/-- 되풀이되는 길에서 자라는 순환이 없으면 길이가 `M` 보다 많이 늘지 않는다. -/
theorem comb {U : Ctl → Prop} {M : Nat} (hU : Card U M) (k : Ctl) (hup : ∀ n, dl (fetch g (it g k n)) = 1 → U (it g k n)) :
    ∀ m, (∀ i j, i < j → j ≤ m → it g k i = it g k j → Sm g k j ≤ Sm g k i) → Sm g k m ≤ M := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hn
    by_cases hd : ∃ i j, i < j ∧ j < m ∧ it g k i = it g k j
    · obtain ⟨i, j, h1, h2, h3⟩ := hd
      have h4 := hn i j h1 (by omega) h3
      have h5 := ih (i + (m - j)) (by omega) (fun a b c d => hn a b c (by omega))
      have h6 := sm_add (g := g) k i (m - j)
      have h7 := sm_add (g := g) k j (m - j)
      rw [show j + (m - j) = m by omega] at h7
      rw [h3] at h6; omega
    · classical
      let L := ((List.range m).map (it g k)).filter (fun x => decide (dl (fetch g x) = 1))
      have nd : ((List.range m).map (it g k)).Nodup := by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := m))
        intro a b _ hb hab e
        exact hd ⟨a, b, hab, List.mem_range.1 hb, e⟩
      have h1 : L.length ≤ M := hU.len L (nd.filter _) (by
        intro x hx
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
        obtain ⟨n, _, e⟩ := List.mem_map.1 h1
        subst e; exact hup n (by simpa using h2))
      have h2 : ∀ m, Sm g k m ≤ ((((List.range m).map (it g k)).filter (fun x => decide (dl (fetch g x) = 1))).length : Int) := by
        intro m
        induction m with
        | zero => simp [Sm]
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.filter_append, List.length_append]
          simp only [Sm, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
          have := dl_le (fetch g (it g k m))
          split
          · simp; omega
          · rename_i h; simp at h; simp; omega
      have := h2 m
      have : (L.length : Int) ≤ M := by exact_mod_cast h1
      simp only [L] at this; omega

/-- 자라는 순환. 처음으로 되돌아오기 전에는 같은 곳을 두 번 지나지 않고, 큐를 늘리며, `다` 와 `ㅊ` 과 `밯` 을 모두 지나고 `맣` 은 지나지 않는다. 한 바퀴에 큐의 앞에서 빠지는 양은 1 이상이다. -/
def GBody (g : List (List Char)) (k : Ctl) (L : Nat) : Prop :=
  0 < L ∧ it g k L = k ∧ (∀ a b, a < b → b < L → it g k a ≠ it g k b) ∧ 1 ≤ Sm g k L ∧
    (∃ t, t < L ∧ fetch g (it g k t) = .add) ∧ (∃ t, t < L ∧ fetch g (it g k t) = .br) ∧ (∃ t, t < L ∧ fetch g (it g k t) = .readChr) ∧
    (∀ t, t < L → fetch g (it g k t) ≠ .halt ∧ fetch g (it g k t) ≠ .printChr) ∧
    1 ≤ Su cs g k L ∧ 1 ≤ k.s ∧ k.s ≤ 2

def GLoop (g : List (List Char)) : Prop := ∃ k L, GBody g k L

/-- 지금 `k` 가 자라는 순환 위에 있고, 앞으로만 가면 원소가 모자라는 일이 없다. -/
def GAt (g : List (List Char)) (k : Ctl) (l : List Int) : Prop :=
  ∃ K L u, GBody g K L ∧ k = it g K u ∧ ∀ t, (nd (fetch g (it g k t)) : Int) ≤ l.length + Sm g k t

/-- 입력 I0 을 넣고 돌려, 입력이 남아 있는 동안의 걸음만으로 다다르는 상태 -/
inductive Rch (g : List (List Char)) (I0 : List Char) : Ctl → Nat → List Int → List Char → Prop where
  | st : Rch g I0 start 0 [] I0
  | go {k s l i f out s' l' i'} : Rch g I0 k s l i → i ≠ [] → vexec wrap64 (fetch g k) s l i = .ok f out s' l' i' → Rch g I0 (next g k f) s' l' i'

theorem min_loop {k m} (h : ∃ i j, i < j ∧ j ≤ m ∧ it g k i = it g k j ∧ Sm g k i < Sm g k j) :
    ∃ i L, 0 < L ∧ i + L ≤ m ∧ it g k i = it g k (i+L) ∧ Sm g k i < Sm g k (i+L) ∧
      ∀ a b, a < b → b < L → it g k (i+a) ≠ it g k (i+b) := by
  classical
  let Q : Nat → Prop := fun L => ∃ i, 0 < L ∧ i + L ≤ m ∧ it g k i = it g k (i+L) ∧ Sm g k i < Sm g k (i+L)
  have hq : ∃ L, Q L := by
    obtain ⟨i, j, h1, h2, h3, h4⟩ := h
    refine ⟨j - i, i, by omega, by omega, ?_, ?_⟩ <;> rw [show i + (j - i) = j by omega] <;> assumption
  have key : ∀ L, Q L → ∃ L, Q L ∧ ∀ L' < L, ¬ Q L' := by
    intro L
    induction L using Nat.strongRecOn with
    | ind L ih =>
      intro hL
      by_cases hs : ∃ L' < L, Q L'
      · obtain ⟨L', h1, h2⟩ := hs; exact ih L' h1 h2
      · exact ⟨L, hL, fun L' h1 h2 => hs ⟨L', h1, h2⟩⟩
  obtain ⟨L0, h0⟩ := hq
  obtain ⟨L, ⟨i, h1, h2, h3, h4⟩, hmin⟩ := key L0 h0
  refine ⟨i, L, h1, h2, h3, h4, ?_⟩
  intro a b hab hb e
  -- 안쪽 순환을 잘라 내면 더 짧은 자라는 순환이 남는다
  have s1 := sm_add (g := g) k (i+a) (b-a)
  rw [show i + a + (b - a) = i + b by omega] at s1
  have s2 := sm_add (g := g) k (i+b) (L-b)
  rw [show i + b + (L - b) = i + L by omega] at s2
  have s3 := sm_add (g := g) k (i+a) (L-b)
  have i2 := it_add (g := g) k (i+b) (L-b)
  rw [show i + b + (L - b) = i + L by omega] at i2
  have i3 := it_add (g := g) k (i+a) (L-b)
  have n1 : ¬ Sm g k (i+a) < Sm g k (i+b) := by
    intro hlt
    refine hmin (b-a) (by omega) ⟨i+a, by omega, by omega, ?_, ?_⟩ <;> rw [show i + a + (b - a) = i + b by omega] <;> assumption
  refine hmin (a + (L-b)) (by omega) ⟨i, by omega, by omega, ?_, ?_⟩
  · rw [show i + (a + (L-b)) = i + a + (L-b) by omega, i3, e, ← i2]; exact h3
  · rw [show i + (a + (L-b)) = i + a + (L-b) by omega, s3, e]; omega

/-! ### 한 걸음 -/

theorem wrap_vb {v : Int} (h : VB v) : wrap64 v = v := by unfold VB at h; unfold wrap64; omega

abbrev AddOp (o : Op) : Prop := Okay [.add] o

/-- 한 걸음의 모양: 원소가 모자라 되돌아가거나, 길이가 `dl` 만큼 바뀌거나, 스택에서 큐로 옮긴다. -/
theorem ex {o s l i f out s' l' i'} (ho : AddOp o) (hs : s = 0 ∨ s = 21) (h : vexec wrap64 o s l i = .ok f out s' l' i') :
    o ≠ .halt ∧ ((l.length < nd o ∧ s' = s ∧ l' = l) ∨
      (nd o ≤ l.length ∧ (f = true ∨ ∃ t, o = .br ∧ l = 0 :: t) ∧
        ((s' = s ∧ (l'.length : Int) = l.length + dl o ∧ (s = 21 ∨ ∀ j, o ≠ .sel j)) ∨ (s' = 21 ∧ s = 0 ∧ l' = [])))) := by
  rcases ho with e | e | e | e | e | e | e | e | ⟨eA, _⟩
  · subst e; cases h; simp [nd, dl]
  · subst e; cases h
  · subst e; cases l with
    | nil => cases h; simp [nd]
    | cons a l => cases h; simp [nd, dl]; omega
  · subst e; cases l with
    | nil => cases h; simp [nd]
    | cons a l => cases h; simp [nd, dl]; omega
  · subst e; cases l with
    | nil => cases h; simp [nd]
    | cons a l =>
      simp only [vexec, VEff.ok.injEq] at h
      obtain ⟨h1, _, h2, h3, _⟩ := h
      subst h2; subst h3
      refine ⟨by simp, .inr ⟨by simp [nd], ?_, .inl ⟨rfl, by simp [dl]; omega, .inr (by simp)⟩⟩⟩
      by_cases ha : a = 0
      · exact .inr ⟨l, rfl, by rw [ha]⟩
      · left; rw [← h1]; simp [ha]
  · subst e
    have key : ∀ v : Int, ((ins s v l).length : Int) = l.length + 1 := by intro v; unfold ins; split <;> simp
    cases i with
    | nil => cases h; simp [nd, dl, key]
    | cons c i => cases h; simp [nd, dl, key]
  · subst e; cases l with
    | nil => cases h; simp [nd]
    | cons a l => cases h; simp [nd, dl]
  · subst e
    cases h
    rcases hs with hs | hs <;> subst hs <;> simp [nd, dl]
  · have e : o = .add := by simpa using eA
    subst e
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · cases h; simp [nd]
    · cases h; simp [nd]
    · cases h
      have key : ((ins s (wrap64 (b + a)) l).length : Int) = l.length + 1 := by unfold ins; split <;> simp
      simp [nd, dl, key]; omega

theorem ex_s {o s l i f out s' l' i'} (ho : AddOp o) (hs : s = 0 ∨ s = 21) (h : vexec wrap64 o s l i = .ok f out s' l' i') : s' = 0 ∨ s' = 21 := by
  rcases (ex ho hs h).2 with ⟨_, e, _⟩ | ⟨_, _, ⟨e, _⟩ | ⟨e, _⟩⟩
  · rw [e]; exact hs
  · rw [e]; exact hs
  · exact .inr e

/-- 값의 성질이 이어진다: `다` 가 넘치지 않고, 입력을 읽는다면 남은 입력이 있을 때 -/
theorem ex_val {Q : Int → Prop} {o s l i f out s' l' i'} (ho : AddOp o) (h : vexec wrap64 o s l i = .ok f out s' l' i')
    (hl : ∀ v ∈ l, Q v) (hi : ∀ c ∈ i, Q (c.toNat : Int)) (h1 : o = .readChr → i = [] → Q (-1))
    (h2 : o = .add → ∀ a b t, l = a :: b :: t → Q (wrap64 (b + a))) : (∀ v ∈ l', Q v) ∧ (∀ c ∈ i', Q (c.toNat : Int)) := by
  rcases ho with e | e | e | e | e | e | e | e | ⟨eA, _⟩
  · subst e; cases h; exact ⟨hl, hi⟩
  · subst e; cases h
  · subst e; cases l with
    | nil => cases h; exact ⟨hl, hi⟩
    | cons a l => cases h; exact ⟨fun v hv => hl v (by simp [hv]), hi⟩
  · subst e; cases l with
    | nil => cases h; exact ⟨hl, hi⟩
    | cons a l => cases h; exact ⟨fun v hv => hl v (by simp [hv]), hi⟩
  · subst e; cases l with
    | nil => cases h; exact ⟨hl, hi⟩
    | cons a l => cases h; exact ⟨fun v hv => hl v (by simp [hv]), hi⟩
  · subst e; cases i with
    | nil => cases h; exact ⟨ins_all (h1 rfl rfl) hl, by simp⟩
    | cons c i => cases h; exact ⟨ins_all (hi c (by simp)) hl, fun c hc => hi c (by simp [hc])⟩
  · subst e; cases l with
    | nil => cases h; exact ⟨hl, hi⟩
    | cons a l => cases h; exact ⟨fun v hv => hl v (by simpa using hv), hi⟩
  · subst e; cases h
    refine ⟨?_, hi⟩
    intro v hv; split at hv
    · exact hl v hv
    · cases hv
  · have e : o = .add := by simpa using eA
    subst e
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · cases h; exact ⟨hl, hi⟩
    · cases h; exact ⟨hl, hi⟩
    · cases h; exact ⟨ins_all (h2 rfl a b l rfl) (fun v hv => hl v (by simp [hv])), hi⟩

/-! ### 끝없이 도는 길 -/

theorem add_trap (hok : ∀ k, AddOp (fetch g k)) (V : Ctl → Nat → List Int → List Char → Prop)
    (h0 : ∀ k s l i t, V k s l i → fetch g k = .br → l ≠ 0 :: t)
    (hV : ∀ k s l i out s' l' i', V k s l i → vexec wrap64 (fetch g k) s l i = .ok true out s' l' i' → V (nx g k) s' l' i') :
    ∀ n k s l i, (s = 0 ∨ s = 21) → V k s l i → (∀ t, fetch g (it g k t) ≠ .halt) →
      (s = 21 ∨ ∀ t j, fetch g (it g k t) ≠ .sel j) →
      (∀ t, (nd (fetch g (it g k t)) : Int) ≤ l.length + Sm g k t) → veval wrap64 g n k s l i = none := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k s l i hs hv hh hsel hn
    simp only [veval]
    cases e : vexec wrap64 (fetch g k) s l i with
    | halt =>
      exfalso
      rcases hok k with e' | e' | e' | e' | e' | e' | e' | e' | ⟨eA, _⟩
      · rw [e'] at e; cases e
      · exact hh 0 e'
      · rw [e'] at e; cases l <;> cases e
      · rw [e'] at e; cases l <;> cases e
      · rw [e'] at e; cases l <;> cases e
      · rw [e'] at e; cases i <;> cases e
      · rw [e'] at e; cases l <;> cases e
      · rw [e'] at e; cases e
      · have e' : fetch g k = .add := by simpa using eA
        rw [e'] at e; rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> cases e
    | stuck => rfl
    | ok f out s' l' i' =>
      simp only
      have hx := (ex (hok k) hs e).2
      have hn0 := hn 0
      simp only [it, Sm] at hn0
      rcases hx with ⟨h1, _⟩ | ⟨_, hf, h3⟩
      · omega
      · have hf : f = true := by
          rcases hf with hf | ⟨t, h4, h5⟩
          · exact hf
          · exact absurd h5 (h0 _ _ _ _ t hv h4)
        subst hf
        rcases h3 with ⟨h4, h5, h6⟩ | ⟨h4, h5, _⟩
        · subst h4
          have i1 : ∀ t, it g (nx g k) t = it g k (t+1) := by intro t; rw [Nat.add_comm, it_add]; rfl
          rw [show next g k true = nx g k from rfl, ih (nx g k) s' l' i' hs (hV _ _ _ _ _ _ _ _ hv e) (fun t => by rw [i1]; exact hh _)
            (hsel.imp id (fun h t => by rw [i1]; exact h _)) (fun t => by
              rw [i1]
              have := hn (t+1)
              rw [Nat.add_comm t 1, sm_add] at this
              have e1 : Sm g k 1 = dl (fetch g k) := by simp [Sm, it]
              have e2 : it g k 1 = nx g k := rfl
              rw [e1, e2] at this; rw [Nat.add_comm t 1]; omega)]
          rfl
        · exfalso
          rcases hsel with h | h
          · omega
          · -- 스택에서 큐로 옮기는 것은 `상` 뿐이다
            have : ∃ j, fetch g k = .sel j := by
              rcases hok k with e' | e' | e' | e' | e' | e' | e' | e' | ⟨eA, _⟩
              · rw [e'] at e; cases e; omega
              · rw [e'] at e; cases e
              · rw [e'] at e; cases l <;> cases e <;> omega
              · rw [e'] at e; cases l <;> cases e <;> omega
              · rw [e'] at e; cases l with
                | nil => cases e
                | cons a l => simp only [vexec, VEff.ok.injEq] at e; omega
              · rw [e'] at e; cases i <;> cases e <;> omega
              · rw [e'] at e; cases l <;> cases e <;> omega
              · exact ⟨21, e'⟩
              · have e' : fetch g k = .add := by simpa using eA
                rw [e'] at e; rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> cases e <;> omega
            obtain ⟨j, hj⟩ := this
            exact h 0 j hj

end Aheui
