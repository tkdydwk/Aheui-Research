import OneWord
/-! # `맣` 에 닿기 전까지의 갈림길을 세는 법
  코드의 자리와 큐 맨 앞의 값에 대해 아는 것을 함께 상태(`Front`)로 놓는다. 아는 것은 다음 셋이다.
  * 그 값이 몇 번 잇달아 있는가, * 입력에 따라 달라지는 값인가, * 0 인지 아닌지를 이미 아는가.
  상태마다 수 `φ` 를 매긴다. 저절로 움직이면(`Drift`) `φ` 가 늘지 않고, 달라지는 값을 `ㅊ` 이 처음 볼 때 어느 한쪽으로 나가면 `φ` 가 준다(`Rank`).
  `맣` 에 더는 닿을 수 없는 상태로 나가는 것도 준 것으로 친다. 그 값이 한 번뿐이면 저절로 막히므로 아무 조건도 없다.
  그 값을 0 아닌 쪽으로만 따라갔을 때 다른 값과 만나기 전에 잃는다면 역시 저절로 막힌다. 그래서 살아남는 자리(`Wins`)에만 조건을 둔다.
  또 두 글자를 찍기 전까지 값이 늘 둘 이상인 실행(`Fat`)은 `맣` 에 닿을 수 없는 상태에서 더 찍지 못한다(`mute`). -/
namespace Aheui
variable {g : List (List Char)}

/-- 자리 k, 맨 앞의 값이 잇달아 있는 횟수 m, 입력에 따라 달라지는가 t, 0 이 아닌지 아는가 c -/
structure Front where
  k : Ctl
  m : Nat
  t : Bool
  c : Option Bool

/-- 맨 앞에서 j 개를 꺼낸 뒤의 (m, t, c). 달라지는 값은 다 꺼낼 수 없다. 다 꺼내면 새 값이 맨 앞에 온다. -/
def Pop (j m : Nat) (t : Bool) (c : Option Bool) (m' : Nat) (t' : Bool) (c' : Option Bool) : Prop :=
  j < m ∧ m' = m - j ∧ t' = t ∧ c' = c ∨ m ≤ j ∧ t = false ∧ m' = 1 ∧ c' = none

/-- 저절로 움직이기. 달라지는 값은 `ㅊ` 에서 0 이 아닌 쪽으로만 저절로 간다. -/
inductive Drift (g : List (List Char)) : Front → Front → Prop where
  | st {k m t c} : fetch g k = .nop ∨ fetch g k = .readChr ∨ fetch g k = .sel 21 → Drift g ⟨k, m, t, c⟩ ⟨next g k true, m, t, c⟩
  | du {k m t c} : fetch g k = .dup → Drift g ⟨k, m, t, c⟩ ⟨next g k true, m+1, t, c⟩
  | po {k m t c m' t' c'} : fetch g k = .pop → Pop 1 m t c m' t' c' → Drift g ⟨k, m, t, c⟩ ⟨next g k true, m', t', c'⟩
  | s1 {k t c t'} : fetch g k = .sub → Drift g ⟨k, 1, t, c⟩ ⟨next g k true, 1, t', none⟩
  | s2 {k m t c m' t' c'} : fetch g k = .sub → 2 ≤ m → Pop 2 m t c m' t' c' → Drift g ⟨k, m, t, c⟩ ⟨next g k true, m', t', c'⟩
  | pr {k m c m' t' c'} : fetch g k = .printChr → Pop 1 m false (some true) m' t' c' → Drift g ⟨k, m, false, c⟩ ⟨next g k true, m', t', c'⟩
  | br {k m t c m' t' c' f} : fetch g k = .br → c = none ∨ c = some f → (t = true → f = true) → Pop 1 m t (some f) m' t' c' → Drift g ⟨k, m, t, c⟩ ⟨next g k f, m', t', c'⟩

/-- 입력 하나로 실행할 때 `맣` 에 닿을 수 있다. 모든 값을 상수로 본다. -/
inductive Can (g : List (List Char)) : Front → Prop where
  | pr {x} : fetch g x.k = .printChr → Can g x
  | go {x y} : Drift g ⟨x.k, x.m, false, x.c⟩ y → Can g y → Can g x

/-- 명령 o 를 지나며 f 로 나갈 수 있다. 끝난 뒤에는 못 가고, 빈칸, `밯`, `상` 에서는 뒤집히지 않는다. -/
def Pass (o : Op) (f : Bool) : Prop := o ≠ .halt ∧ (f = false → o ≠ .nop ∧ o ≠ .readChr ∧ o ≠ .sel 21)
theorem pass_of {o s l i f out s' l' i'} (e : vexec wrap64 o s l i = .ok f out s' l' i') : Pass o f := by
  refine ⟨fun h => ?_, fun hf => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩ <;> subst h
  · cases e
  · subst hf; cases e
  · subst hf; cases i <;> cases e
  · subst hf; cases e

/-- 시작점에서 갈 수 있는 자리 -/
inductive Reach (g : List (List Char)) : Ctl → Prop where
  | st : Reach g start
  | go {k f} : Reach g k → Pass (fetch g k) f → Reach g (next g k f)

/-- 놀이에서 나올 수 있는 상태 -/
inductive Seen (g : List (List Char)) : Front → Prop where
  | st {k t} : Reach g k → Seen g ⟨k, 1, t, none⟩
  | go {x y} : Seen g x → Drift g x y → Seen g y
  | pay {k m f} : Seen g ⟨k, m, true, none⟩ → fetch g k = .br → 2 ≤ m → Seen g ⟨next g k f, m-1, false, some f⟩

/-- 살아남는다: 자리 k 에서 맨 앞의 값이 m 번 있고 그 값이 0 이 아닐 때, 그 값은 마지막 하나가 `타` 에서 다른 값과 만난다.
  만나기 전에 모두 잃거나, 그 값을 찍거나, 끝나거나, 끝없이 돌면 살아남지 못한 것이다. -/
inductive Wins (g : List (List Char)) : Ctl → Nat → Prop where
  | sub {k} : fetch g k = .sub → Wins g k 1
  | st {k m} : fetch g k = .nop ∨ fetch g k = .readChr ∨ fetch g k = .sel 21 → Wins g (next g k true) (m+1) → Wins g k (m+1)
  | du {k m} : fetch g k = .dup → Wins g (next g k true) (m+2) → Wins g k (m+1)
  | po {k m} : fetch g k = .pop ∨ fetch g k = .br → Wins g (next g k true) (m+1) → Wins g k (m+2)
  | s2 {k m} : fetch g k = .sub → Wins g (next g k true) (m+1) → Wins g k (m+3)

/-- 갈림길의 깊이가 2 이하이다. -/
structure Rank (g : List (List Char)) (φ : Front → Nat) : Prop where
  le : ∀ x, φ x ≤ 2
  fw : ∀ x y, Seen g x → fetch g x.k ≠ .printChr → Drift g x y → Can g y → φ y ≤ φ x
  br : ∀ k m, Seen g ⟨k, m, true, none⟩ → fetch g k = .br → 2 ≤ m → Can g ⟨k, m, true, none⟩ → Wins g k m →
    ∃ f, Can g ⟨next g k f, m-1, false, some f⟩ → φ ⟨next g k f, m-1, false, some f⟩ < φ ⟨k, m, true, none⟩

/-! ### 자리만 보는 갈림길

  상태에서 자리만 남겨도 되는 코드에는 이것으로 충분하다. -/

/-- `ㅊ` 에서는 어느 쪽으로든, 나머지에서는 앞으로 가서 `맣` 에 닿을 수 있다. -/
inductive Can1 (g : List (List Char)) : Ctl → Prop where
  | pr {k} : fetch g k = .printChr → Can1 g k
  | fw {k} : fetch g k ≠ .halt → Can1 g (next g k true) → Can1 g k
  | br {k} : fetch g k = .br → Can1 g (next g k false) → Can1 g k
structure Rank1 (g : List (List Char)) (φ : Ctl → Nat) : Prop where
  le : ∀ k, φ k ≤ 2
  fw : ∀ k, Reach g k → fetch g k ≠ .br → fetch g k ≠ .printChr → fetch g k ≠ .halt → Can1 g (next g k true) → φ (next g k true) ≤ φ k
  br : ∀ k, Reach g k → fetch g k = .br → Can1 g k → (∀ f, Can1 g (next g k f) → φ (next g k f) ≤ φ k) ∧ ∃ f, Can1 g (next g k f) → φ (next g k f) < φ k

theorem Drift.dir {x y} (h : Drift g x y) : ∃ f, y.k = next g x.k f ∧ (f = false → fetch g x.k = .br) ∧ Pass (fetch g x.k) f := by
  have p : ∀ {o}, o ≠ .halt → Pass o true := fun h => ⟨h, fun h => nomatch h⟩
  cases h with
  | st h => exact ⟨true, rfl, (fun h => nomatch h), p (by rcases h with h | h | h <;> rw [h] <;> decide)⟩
  | du h => exact ⟨true, rfl, (fun h => nomatch h), p (by rw [h]; decide)⟩
  | po h => exact ⟨true, rfl, (fun h => nomatch h), p (by rw [h]; decide)⟩
  | s1 h => exact ⟨true, rfl, (fun h => nomatch h), p (by rw [h]; decide)⟩
  | s2 h => exact ⟨true, rfl, (fun h => nomatch h), p (by rw [h]; decide)⟩
  | pr h => exact ⟨true, rfl, (fun h => nomatch h), p (by rw [h]; decide)⟩
  | @br _ _ _ _ _ _ _ f h => exact ⟨f, rfl, fun _ => h, by rw [h]; exact ⟨by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩⟩
theorem Seen.reach {x} (h : Seen g x) : Reach g x.k := by
  induction h with
  | st h => exact h
  | go _ h ih => obtain ⟨f, e, _, p⟩ := h.dir; rw [e]; exact .go ih p
  | pay _ h _ ih => exact .go ih (by rw [h]; exact ⟨by decide, fun _ => ⟨by decide, by decide, by decide⟩⟩)
theorem Can.pos {x} (h : Can g x) : Can1 g x.k := by
  induction h with
  | pr h => exact .pr h
  | go h _ ih =>
    obtain ⟨f, e, hf, hp⟩ := h.dir
    rw [e] at ih
    cases f
    · exact .br (hf rfl) ih
    · exact .fw hp.1 ih
theorem Rank1.up {φ} (K : Rank1 g φ) : Rank g fun x => φ x.k where
  le x := K.le x.k
  fw x y hr hp h hc := by
    obtain ⟨f, e, hf, h0⟩ := h.dir
    have hc1 := hc.pos
    show φ y.k ≤ φ x.k
    rw [e] at hc1 ⊢
    by_cases hb : fetch g x.k = .br
    · refine (K.br _ hr.reach hb ?_).1 f hc1
      cases f
      · exact .br hb hc1
      · exact .fw (by rw [hb]; decide) hc1
    · cases f
      · exact absurd (hf rfl) hb
      · exact K.fw _ hr.reach hb hp h0.1 hc1
  br k m hr hb _ hc _ := by
    obtain ⟨f, h⟩ := (K.br k hr.reach hb hc.pos).2
    exact ⟨f, fun h' => h h'.pos⟩

/-! ### 실행 -/

/-- x 에서 p 를 찍고 y 에 이른다. -/
inductive Goes (g : List (List Char)) (x : Conf) : List Char → Conf → Prop where
  | rf : Goes g x [] x
  | st {p y f o s l i} : Goes g x p y → vexec wrap64 (fetch g y.1) y.2.1 y.2.2.1 y.2.2.2 = .ok f o s l i → Goes g x (p ++ o) (next g y.1 f, s, l, i)
theorem Goes.head {x : Conf} {f o s l i p y} (e : vexec wrap64 (fetch g x.1) x.2.1 x.2.2.1 x.2.2.2 = .ok f o s l i) (h : Goes g (next g x.1 f, s, l, i) p y) : Goes g x (o ++ p) y := by
  induction h with
  | rf => have := Goes.st (.rf (g := g) (x := x)) e; rwa [List.nil_append, ← List.append_nil o] at this
  | st _ e' ih => rw [← List.append_assoc]; exact .st ih e'
theorem Goes.left {x y : Conf} {p n T} (h : Goes g x p y) (hT : veval wrap64 g n x.1 x.2.1 x.2.2.1 x.2.2.2 = some T) :
    ∃ m T', veval wrap64 g m y.1 y.2.1 y.2.2.1 y.2.2.2 = some T' ∧ T = p ++ T' := by
  induction h with
  | rf => exact ⟨n, T, hT, rfl⟩
  | st _ e ih =>
    obtain ⟨m, T1, a, rfl⟩ := ih
    obtain ⟨m', T2, b, rfl⟩ := vstep a e
    exact ⟨m', T2, b, by rw [List.append_assoc]⟩
theorem Goes.reach {x y : Conf} {p} (h : Goes g x p y) (hr : Reach g x.1) : Reach g y.1 := by
  induction h with
  | rf => exact hr
  | st _ e ih => exact .go ih (pass_of e)

/-- 큐를 고른 뒤 늘 맞는 것 -/
structure Qok (x : Conf) : Prop where
  s : x.2.1 = 21
  l : ∀ v ∈ x.2.2.1, VB v
  k : x.1.s ≤ 2
theorem good_ex {A o l i f out s' l' i'} (ho : Okay A o) (hl : ∀ v ∈ l, VB v) (e : vexec wrap64 o 21 l i = .ok f out s' l' i') : s' = 21 ∧ ∀ v ∈ l', VB v := by
  have ins_vb : ∀ {v : Int} {l : List Int}, VB v → (∀ x ∈ l, VB x) → ∀ x ∈ ins 21 v l, VB x := fun h1 h2 x hx => by
    rcases mem_ins hx with e | e
    · exact e ▸ h1
    · exact h2 x e
  rcases ho with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · subst h; cases e; exact ⟨rfl, hl⟩
  · subst h; cases e
  · subst h; cases l <;> cases e
    · exact ⟨rfl, hl⟩
    · exact ⟨rfl, fun v hv => hl v (List.mem_cons_of_mem _ hv)⟩
  · subst h; cases l <;> cases e
    · exact ⟨rfl, hl⟩
    · exact ⟨rfl, fun v hv => hl v (List.mem_cons_of_mem _ hv)⟩
  · subst h; cases l <;> cases e
    · exact ⟨rfl, hl⟩
    · exact ⟨rfl, fun v hv => hl v (List.mem_cons_of_mem _ hv)⟩
  · subst h; cases i <;> cases e
    · exact ⟨rfl, ins_vb (by unfold VB; omega) hl⟩
    · exact ⟨rfl, ins_vb (vb_ch _) hl⟩
  · subst h; cases l <;> cases e
    · exact ⟨rfl, hl⟩
    · exact ⟨rfl, fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · exact hl _ (List.mem_cons_self ..)
        · exact hl v hv⟩
  · subst h; cases e
    refine ⟨rfl, fun v hv => ?_⟩
    split at hv
    · exact hl v hv
    · cases hv
  · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
    rw [vexec_bin hp] at e; unfold vbin at e
    split at e
    · split at e
      · cases e
      · rename_i hv; cases e
        exact ⟨rfl, ins_vb (bin_vb hp hv) fun x hx => hl x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))⟩
    · cases e; exact ⟨rfl, hl⟩
  · subst h; cases l <;> cases e
    · exact ⟨rfl, hl⟩
    · exact ⟨rfl, fun v hv => hl v (List.mem_cons_of_mem _ (by simpa using hv))⟩
theorem Goes.good {A x y p} (hok : ∀ k, Okay A (fetch g k)) (h : Goes g x p y) (G : Qok x) : Qok y ∧ y.2.2.2 <:+ x.2.2.2 := by
  induction h with
  | rf => exact ⟨G, List.suffix_refl _⟩
  | @st p y f o s l i _ e ih =>
    obtain ⟨⟨a, b, c⟩, d⟩ := ih
    have hs := (suf_ex (hok _) e).trans d
    rw [a] at e
    obtain ⟨e1, e2⟩ := good_ex (hok _) b e
    exact ⟨⟨e1, e2, next_s c⟩, hs⟩

/-- 두 글자를 찍기 전에는 명령마다 값이 둘 이상 있다. P 는 이미 찍은 것이다. -/
def Fat (g : List (List Char)) (P : List Char) (x : Conf) : Prop := ∀ p y, Goes g x p y → (P ++ p).length ≤ 1 → fetch g y.1 ≠ .nop → 2 ≤ y.2.2.1.length
theorem Fat.step {P x f o s l i} (F : Fat g P x) (e : vexec wrap64 (fetch g x.1) x.2.1 x.2.2.1 x.2.2.2 = .ok f o s l i) : Fat g (P ++ o) (next g x.1 f, s, l, i) :=
  fun p y h hp hn => F _ y (.head e h) (by rw [← List.append_assoc]; exact hp) hn
theorem Fat.now {P x} (F : Fat g P x) (hP : P.length ≤ 1) (hn : fetch g x.1 ≠ .nop) : 2 ≤ x.2.2.1.length := F [] x .rf (by rw [List.append_nil]; exact hP) hn

theorem out_nil {A o s l i f out s' l' i'} (ho : Okay A o) (hp : o ≠ .printChr) (e : vexec wrap64 o s l i = .ok f out s' l' i') : out = [] := by
  rcases ho with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · subst h; cases e; rfl
  · subst h; cases e
  · exact absurd h hp
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases i <;> cases e <;> rfl
  · subst h; cases l <;> cases e <;> rfl
  · subst h; cases e; rfl
  · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
    rw [vexec_bin hp] at e; unfold vbin at e
    split at e
    · split at e <;> cases e; rfl
    · cases e; rfl
  · subst h; cases l <;> cases e <;> rfl

theorem st_21 {A o l i f out s l' i'} (ho : Okay A o) (e : vexec wrap64 o 21 l i = .ok f out s l' i') : s = 21 := by
  rcases ho with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
  · rw [h] at e; cases e; rfl
  · rw [h] at e; cases e
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases i <;> cases e <;> rfl
  · rw [h] at e; cases l <;> cases e <;> rfl
  · rw [h] at e; cases e; rfl
  · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
    rw [vexec_bin hp] at e; unfold vbin at e
    split at e
    · split at e <;> cases e; rfl
    · cases e; rfl
  · rw [h] at e; cases l <;> cases e <;> rfl

/-- 큐 l 의 맨 앞이 x 가 말하는 대로이다. -/
def Rl (m : Nat) (c : Option Bool) (l : List Int) : Prop :=
  m = 1 ∧ c = none ∨ 1 ≤ m ∧ ∃ v l', l = List.replicate m v ++ l' ∧ ∀ f, c = some f → decide (v ≠ 0) = f
/-- 맨 앞의 값 하나를 꺼낸다. -/
theorem Rl.pop {m c v l} (h : Rl m c (v :: l)) : (∀ f, c = some f → decide (v ≠ 0) = f) ∧
    ∀ c1, (∀ f, c1 = some f → decide (v ≠ 0) = f) → ∃ m' t' c', Pop 1 m false c1 m' t' c' ∧ Rl m' c' l := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, v', l', e, hc⟩
  · exact ⟨(fun _ h => nomatch h), fun c1 _ => ⟨1, false, none, .inr ⟨Nat.le_refl _, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.replicate_succ, List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨hc, fun c1 h => ?_⟩
    by_cases h0 : m = 0
    · subst h0; exact ⟨1, false, none, .inr ⟨Nat.le_refl _, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨m, false, c1, .inl ⟨by omega, by omega, rfl, rfl⟩, .inr ⟨by omega, v, l', rfl, h⟩⟩
theorem Rl.app {m c l} (h : Rl m c l) (l2) : Rl m c (l ++ l2) := by
  rcases h with h | ⟨h1, v, l', rfl, hc⟩
  · exact .inl h
  · exact .inr ⟨h1, v, l' ++ l2, List.append_assoc .., hc⟩

/-- 한 입력의 실행은 `Drift` 를 따른다. -/
theorem real_step {k m c l i f o s' l' i'} (ho : Okay' [.sub] (fetch g k)) (h : Rl m c l) (hl : fetch g k ≠ .nop → 2 ≤ l.length) (hp : fetch g k ≠ .printChr)
    (e : vexec wrap64 (fetch g k) 21 l i = .ok f o s' l' i') : ∃ m' t' c', Drift g ⟨k, m, false, c⟩ ⟨next g k f, m', t', c'⟩ ∧ Rl m' c' l' := by
  have two : fetch g k ≠ .nop → ∃ a b r, l = a :: b :: r := fun hn => by
    have := hl hn
    rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp at this
    · simp at this
    · exact ⟨a, b, r, rfl⟩
  rcases ho with q | q | q | q | q | q | q | q | ⟨q, _⟩
  · rw [q] at e; cases e; exact ⟨m, false, c, .st (.inl q), h⟩
  · rw [q] at e; cases e
  · exact absurd q hp
  · obtain ⟨a, b, r, rfl⟩ := two (by rw [q]; decide)
    rw [q] at e; cases e
    obtain ⟨h1, h2⟩ := h.pop
    obtain ⟨m', t', c', a1, a2⟩ := h2 c h1
    exact ⟨m', t', c', .po q a1, a2⟩
  · obtain ⟨a, b, r, rfl⟩ := two (by rw [q]; decide)
    rw [q] at e; cases e
    obtain ⟨h1, h2⟩ := h.pop
    obtain ⟨m', t', c', a1, a2⟩ := h2 (some (decide (a ≠ 0))) (fun f h => Option.some.inj h)
    refine ⟨m', t', c', .br q ?_ (fun h => nomatch h) a1, a2⟩
    cases c with
    | none => exact .inl rfl
    | some f => exact .inr (by rw [h1 f rfl])
  · rw [q] at e
    cases i <;> cases e <;> exact ⟨m, false, c, .st (.inr (.inl q)), h.app _⟩
  · obtain ⟨a, b, r, rfl⟩ := two (by rw [q]; decide)
    rw [q] at e; cases e
    refine ⟨m+1, false, c, .du q, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨h1, v, l', e, hc⟩
    · exact .inr ⟨by omega, a, b :: r, rfl, fun _ h => nomatch h⟩
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [List.replicate_succ, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact .inr ⟨by omega, a, l', by rw [e]; rfl, hc⟩
  · rw [q] at e; cases e; exact ⟨m, false, c, .st (.inr (.inr q)), h⟩
  · have q : fetch g k = .sub := by simpa using q
    obtain ⟨a, b, r, rfl⟩ := two (by rw [q]; decide)
    rw [q] at e
    replace e : VEff.ok true [] 21 (r ++ [wrap64 (b - a)]) i = .ok f o s' l' i' := e
    cases e
    by_cases h1 : m = 1
    · subst h1; exact ⟨1, false, none, .s1 q, .inl ⟨rfl, rfl⟩⟩
    · rcases h with ⟨h, _⟩ | ⟨h2, v, l', e, hc⟩
      · exact absurd h h1
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append, List.cons.injEq, List.cons.injEq] at e
      obtain ⟨_, _, rfl⟩ := e
      by_cases h0 : m = 0
      · subst h0; exact ⟨1, false, none, .s2 q (by omega) (.inr ⟨Nat.le_refl _, rfl, rfl, rfl⟩), .inl ⟨rfl, rfl⟩⟩
      · exact ⟨m, false, c, .s2 q (by omega) (.inl ⟨by omega, by omega, rfl, rfl⟩), Rl.app (.inr ⟨by omega, v, l', rfl, hc⟩) _⟩

/-- 값이 모자라지 않으면, `맣` 에 닿을 수 없는 상태에서는 더 찍지 못한다. -/
theorem mute (hok : ∀ k, Okay' [.sub] (fetch g k)) {P} (hP : P.length ≤ 1) : ∀ n k l i m t c T, ¬ Can g ⟨k, m, t, c⟩ → Rl m c l → Fat g P (k, 21, l, i) → veval wrap64 g n k 21 l i = some T → T = [] := by
  intro n; induction n with
  | zero => intro k l i m t c T _ _ _ h; cases h
  | succ n ih =>
    intro k l i m t c T hc hr F h
    cases e : vexec wrap64 (fetch g k) 21 l i with
    | halt => simp only [veval, e] at h; cases h; rfl
    | stuck => simp [veval, e] at h
    | ok f o s l' i' =>
      have hp : fetch g k ≠ .printChr := fun h => hc (.pr h)
      have := out_nil (hok _).up hp e
      subst this
      have hs : s = 21 := st_21 (hok _).up e
      subst hs
      obtain ⟨T', h1, rfl⟩ := veval_ok e h
      obtain ⟨m', t', c', a1, a2⟩ := real_step (hok k) hr (F.now hP) hp e
      exact ih (next g k f) l' i' m' t' c' _ (fun h => hc (.go a1 h)) a2 (by have := F.step e; rwa [List.append_nil] at this) h1

/-- 입력의 앞부분 I 를 다 읽을 때까지는 뒤와 상관없이 움직인다. 다 읽지 않고 끝나면 답도 뒤와 상관없다. -/
theorem walk_on {A} (hok : ∀ k, Okay A (fetch g k)) (w : List Char) : ∀ n k l I T, veval wrap64 g n k 21 l (I ++ w) = some T →
    (∃ k0 l0 p0, ∀ w', Goes g (k, 21, l, I ++ w') p0 (k0, 21, l0, w')) ∨ ∀ w', ∃ m, veval wrap64 g m k 21 l (I ++ w') = some T := by
  intro n; induction n with
  | zero => intro k l I T h; cases h
  | succ n ih =>
    intro k l I T h
    by_cases h0 : I = []
    · subst h0; exact .inl ⟨k, l, [], fun w' => .rf⟩
    cases e : vexec wrap64 (fetch g k) 21 l (I ++ w) with
    | halt =>
      simp only [veval, e] at h; cases h
      right; intro w'
      have : fetch g k = .halt := by
        rcases hok k with h | h | h | h | h | h | h | h | ⟨_, h⟩ | h
        all_goals first | exact h | skip
        · rw [h] at e; cases e
        · rw [h] at e; cases l <;> cases e
        · rw [h] at e; cases l <;> cases e
        · rw [h] at e; cases l <;> cases e
        · rw [h] at e; cases hi : I ++ w <;> rw [hi] at e <;> cases e
        · rw [h] at e; cases l <;> cases e
        · rw [h] at e; cases e
        · obtain ⟨p, hp⟩ := arith_bin (w := wrap64) h
          rw [vexec_bin hp] at e; unfold vbin at e
          split at e
          · split at e <;> cases e
          · cases e
        · rw [h] at e; cases l <;> cases e
      exact ⟨1, by simp only [veval, this, vexec]⟩
    | stuck => simp [veval, e] at h
    | ok f o s l' i =>
      obtain ⟨T', h1, rfl⟩ := veval_ok e h
      obtain ⟨I', hI, e'⟩ : ∃ I', i = I' ++ w ∧ ∀ w', vexec wrap64 (fetch g k) 21 l (I ++ w') = .ok f o s l' (I' ++ w') := by
        by_cases hr : fetch g k = .readChr
        · cases I with
          | nil => exact absurd rfl h0
          | cons c I => rw [hr] at e ⊢; cases e; exact ⟨I, rfl, fun _ => rfl⟩
        · obtain ⟨a, b⟩ := ex_inp (hok k) hr e
          exact ⟨I, a, fun w' => b _⟩
      have hs : s = 21 := st_21 (hok k) e
      subst hs; subst hI
      rcases ih _ _ _ _ h1 with ⟨k0, l0, p0, a⟩ | a
      · exact .inl ⟨k0, l0, o ++ p0, fun w' => .head (e' w') (a w')⟩
      · right; intro w'
        obtain ⟨m, hm⟩ := a w'
        exact ⟨m+1, ok_step hm (e' w')⟩

end Aheui
#print axioms Aheui.mute
#print axioms Aheui.walk_on
