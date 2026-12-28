import AddD
/-! # `다` 만 쓰는 코드 (5): 7자 코드에 적용 -/
namespace Aheui
variable {src : List Char}

theorem cell_of : ∀ (src : List Char) (c : Char), c ∈ src → c ≠ '\n' → ∃ r j, cellAt (rows src) r j = some c := by
  intro src; induction src with
  | nil => intro c h; cases h
  | cons a cs ih =>
    intro c h hn
    by_cases ha : a = '\n'
    · rcases List.mem_cons.1 h with e | e
      · exact absurd (e.trans ha) hn
      · obtain ⟨r, j, h1⟩ := ih c e hn
        exact ⟨r+1, j, by unfold rows; rw [if_pos ha]; simpa [cellAt] using h1⟩
    · cases e : rows cs with
      | nil =>
        have : c = a := by
          rcases List.mem_cons.1 h with h | h
          · exact h
          · obtain ⟨r, j, h1⟩ := ih c h hn; rw [e] at h1; simp [cellAt] at h1
        exact ⟨0, 0, by unfold rows; rw [if_neg ha, e, this]; simp [cellAt]⟩
      | cons l ls =>
        rcases List.mem_cons.1 h with h | h
        · exact ⟨0, 0, by unfold rows; rw [if_neg ha, e, h]; simp [cellAt]⟩
        · obtain ⟨r, j, h1⟩ := ih c h hn
          rw [e] at h1
          cases r with
          | zero => exact ⟨0, j+1, by unfold rows; rw [if_neg ha, e]; simpa [cellAt] using h1⟩
          | succ r => exact ⟨r+1, j, by unfold rows; rw [if_neg ha, e]; simpa [cellAt] using h1⟩

def HasOp (g : List (List Char)) (o : Op) (p : Nat × Nat) : Prop := ∃ ch, cellAt g p.1 p.2 = some ch ∧ opOf ch = o

theorem hasop_of_uses {o : Op} (h0 : o ≠ .nop) (h : Uses src o) : ∃ p, HasOp (rows src) o p := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨r, j, h3⟩ := cell_of src c h1 (by intro e; subst e; exact h0 (h2 ▸ by decide))
  exact ⟨(r, j), c, h3, h2⟩

/-- 서로 다른 명령 L 가 글자 수만큼 있으면 명령마다 칸이 하나뿐이다. -/
theorem cell_uniq {L : List Op} (hL : L.Nodup) (hu : ∀ o ∈ L, o ≠ .nop ∧ Uses src o) (hc : hangulCount src ≤ L.length)
    {o p p'} (ho : o ∈ L) (h1 : HasOp (rows src) o p) (h2 : HasOp (rows src) o p') : p = p' := by
  classical
  apply Classical.byContradiction
  intro hne
  obtain ⟨P, hP, hin⟩ := positions src
  let f : Op → Nat × Nat := fun x => if h : ∃ p, HasOp (rows src) x p then h.choose else (0, 0)
  have hf : ∀ x ∈ L, HasOp (rows src) x (f x) := by
    intro x hx
    have h := hasop_of_uses (hu x hx).1 (hu x hx).2
    simp only [f, dif_pos h]; exact h.choose_spec
  have un : ∀ {x y q}, HasOp (rows src) x q → HasOp (rows src) y q → x = y := by
    rintro x y q ⟨c, a, b⟩ ⟨c', a', b'⟩; rw [a] at a'; cases a'; rw [← b, ← b']
  have hex : ∃ q, HasOp (rows src) o q ∧ q ≠ f o := by
    by_cases h : p = f o
    · exact ⟨p', h2, fun e => hne (h.trans e.symm)⟩
    · exact ⟨p, h1, h⟩
  obtain ⟨q, hq, hqn⟩ := hex
  have inP : ∀ {x r}, x ≠ .nop → HasOp (rows src) x r → r ∈ P := by
    rintro x ⟨r, c⟩ hx ⟨ch, a, b⟩
    refine hin r c ch a ?_
    apply Classical.byContradiction
    intro hh; apply hx; rw [← b]; simp only [Bool.not_eq_true] at hh; simp [opOf, hh]
  have nd : (q :: L.map f).Nodup := by
    refine List.nodup_cons.2 ⟨?_, ?_⟩
    · intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      have := un (hf x hx) (e ▸ hq)
      subst this; exact hqn e.symm
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.1 hL).imp_of_mem ?_
      intro a b ha hb hab e
      exact hab (un (hf a ha) (e ▸ hf b hb))
  have := (Card.list P).len _ nd (by
    intro x hx
    rcases List.mem_cons.1 hx with e | e
    · subst e; exact inP (hu o ho).1 hq
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
      subst e; exact inP (hu y hy).1 (hf y hy))
  simp at this; omega

theorem hasop_fetch {g : List (List Char)} {k o} (h0 : o ≠ .nop) (h : fetch g k = o) : HasOp g o (k.r, k.c) := by
  unfold fetch at h
  cases e : cellAt g k.r k.c with
  | none => rw [e] at h; exact absurd h.symm h0
  | some ch => rw [e] at h; exact ⟨ch, e, h⟩

/-- 7자이고 `다` 를 쓰는 풀이의 꼴 -/
structure Seven (src : List Char) : Prop where
  ok : ∀ k, AddOp (fetch (rows src) k)
  uniq : ∀ k k' o, (o = .readChr ∨ o = .dup ∨ o = .add ∨ o = .br) → fetch (rows src) k = o → fetch (rows src) k' = o → k.r = k'.r ∧ k.c = k'.c

theorem seven_add (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (hs : Uses src .add) : Seven src := by
  obtain ⟨o, ho, h1, h2⟩ := seven_only h h7
  have ho : o = .add := by
    rcases ho with e | e
    · exact e
    · subst e; have := h2 _ hs; simp at this
  subst ho
  constructor
  · intro k
    rcases fetch_uses src k with e | e
    · exact .inl e
    · rcases h2 _ e with e | e
      · exact .inl e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
        unfold AddOp Okay
        rcases e with e | e | e | e | e | e | e <;> rw [e] <;> simp [arith]
  · intro k k' o ho e e'
    have hn : o ≠ .nop := by rcases ho with e | e | e | e <;> subst e <;> decide
    have := cell_uniq (src := src) (L := [.halt, .printChr, .readChr, .br, .dup, .sel 21, .add]) (by decide)
      (fun x hx => ⟨by intro e; subst e; simp at hx, h1 x hx⟩) h7
      (o := o) (by rcases ho with e | e | e | e <;> subst e <;> simp) (hasop_fetch hn e) (hasop_fetch hn e')
    simpa using this

theorem card_up (S : Seven src) : Card (Up (rows src)) 16 := by
  classical
  refine ((card_bool.prod (card_dir.prod (Card.nat 2))) : Card _ (2 * (4 * 2))).comap
    (fun k : Ctl => (decide (fetch (rows src) k = .dup), k.d, k.s - 1)) ?_ ?_
  · rintro k ⟨_, _, h⟩; exact ⟨trivial, trivial, by simp only; omega⟩
  · rintro k k' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have cs : ∀ o : Op, dl o = 1 → o = .readChr ∨ o = .dup := by intro o h; cases o <;> simp [dl] at h ⊢
    have key : ∃ o, (o = .readChr ∨ o = .dup ∨ o = .add ∨ o = .br) ∧ fetch (rows src) k = o ∧ fetch (rows src) k' = o := by
      rcases cs _ h1 with a | a <;> rcases cs _ h1' with b | b
      · exact ⟨_, .inl rfl, a, b⟩
      · rw [a, b] at e1; simp at e1
      · rw [a, b] at e1; simp at e1
      · exact ⟨_, .inr (.inl rfl), a, b⟩
    obtain ⟨o, ho, a, b⟩ := key
    obtain ⟨u1, u2⟩ := S.uniq k k' o ho a b
    cases k; cases k'; simp only at *; subst u1; subst u2; subst e2
    congr 1; omega

/-- **`다` 의 첫 단계.** 입력을 읽는 동안 넘침이 없는 7자 `다` 풀이에는 `다` `ㅊ` `밯` 을 모두 지나고 `맣` 은 지나지 않으며 큐가 자라는 순환이 있다. -/
theorem add_loop (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (hs : Uses src .add) (hq : NoOv src) : GLoop (rows src) :=
  let S := seven_add h h7 hs
  let ⟨_, _, _, _, _, _, K, L, _, h, _⟩ := need_loop h h7 S.ok (card_up S) hq
  ⟨K, L, h⟩

/-! ### 순환 한 바퀴의 수지 -/

def cn (g : List (List Char)) (k : Ctl) (o : Op) : Nat → Nat
  | 0 => 0
  | n+1 => cn g k o n + (if fetch g (it g k n) = o then 1 else 0)

theorem sm_cn (g k) : ∀ n, Sm g k n ≤ cn g k .readChr n + cn g k .dup n - cn g k .add n - cn g k .br n := by
  intro n; induction n with
  | zero => simp [Sm, cn]
  | succ n ih =>
    simp only [Sm, cn]
    generalize fetch g (it g k n) = o at *
    cases o <;> simp [dl] <;> omega

theorem cn_pos {g k o} : ∀ {n t}, t < n → fetch g (it g k t) = o → 1 ≤ cn g k o n := by
  intro n; induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t h e
    by_cases h1 : t = n
    · subst h1; simp [cn, e]
    · have := ih (t := t) (by omega) e; simp only [cn]; omega

theorem cn_zero {g k o} : ∀ {n}, (∀ t, t < n → fetch g (it g k t) ≠ o) → cn g k o n = 0 := by
  intro n; induction n with
  | zero => intro _; rfl
  | succ n ih => intro h; simp [cn, ih (fun t ht => h t (by omega)), h n (by omega)]

theorem cn_one {g k o} : ∀ {n}, (∀ a b, a < b → b < n → fetch g (it g k a) = o → fetch g (it g k b) ≠ o) → cn g k o n ≤ 1 := by
  intro n; induction n with
  | zero => intro _; simp [cn]
  | succ n ih =>
    intro h
    have h1 := ih (fun a b hab hb => h a b hab (by omega))
    simp only [cn]; split
    · rename_i e
      have : cn g k o n = 0 := cn_zero (fun t ht e' => h t n ht (by omega) e' e)
      omega
    · omega

theorem cs_cn (g k) : ∀ n, (∀ t, t < n → fetch g (it g k t) ≠ .printChr ∧ fetch g (it g k t) ≠ .pop) →
    Su cs g k n = cn g k .br n + 2 * cn g k .add n - cn g k .dup n := by
  intro n; induction n with
  | zero => intro _; simp [Su, cn]
  | succ n ih =>
    intro h
    have h1 := h n (by omega)
    simp only [Su, cn, ih (fun t ht => h t (by omega))]
    generalize fetch g (it g k n) = o at *
    cases o <;> simp [cs] at h1 ⊢ <;> omega

/-- 순환 한 바퀴의 수지. b, a, r, d 는 `ㅊ` `다` `밯` `ㅃ` 을 지나는 횟수이다. -/
structure Budget (g : List (List Char)) (k : Ctl) (L : Nat) : Prop where
  pos : 0 < L
  cyc : it g k L = k
  dis : ∀ a b, a < b → b < L → it g k a ≠ it g k b
  grow : cn g k .add L + cn g k .br L + 1 ≤ cn g k .readChr L + cn g k .dup L
  add : 1 ≤ cn g k .add L
  br : 1 ≤ cn g k .br L
  read : 1 ≤ cn g k .readChr L
  noPrint : ∀ t, t < L → fetch g (it g k t) ≠ .halt ∧ fetch g (it g k t) ≠ .printChr
  cons : cn g k .dup L + 1 ≤ cn g k .br L + 2 * cn g k .add L

/-- **7자 `다` 풀이의 순환이 지켜야 하는 수지** (입력을 읽는 동안 넘침이 없을 때) -/
theorem add_budget (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (hs : Uses src .add) (hq : NoOv src) : ∃ k L, Budget (rows src) k L := by
  obtain ⟨k, L, h1, h2, h3, h4, ⟨t1, a1, b1⟩, ⟨t2, a2, b2⟩, ⟨t3, a3, b3⟩, h5, h6, _⟩ := add_loop h h7 hs hq
  have := sm_cn (rows src) k L
  have np : ∀ k, fetch (rows src) k ≠ .pop := by
    intro k e
    obtain ⟨o, ho, _, u⟩ := seven_only h h7
    rcases fetch_uses src k with e1 | e1
    · rw [e] at e1; cases e1
    · rw [e] at e1; have := u _ e1; rcases ho with x | x <;> subst x <;> simp at this
  refine ⟨k, L, h1, h2, h3, by omega, cn_pos a1 b1, cn_pos a2 b2, cn_pos a3 b3, h5, ?_⟩
  rw [cs_cn (rows src) k L (fun t ht => ⟨(h5 t ht).2, np _⟩)] at h6; omega

/-- 모음이 방향과 걸음을 정한다 (ㅏㅑㅓㅕㅗㅛㅜㅠ). -/
def Fixed (ch : Char) : Prop := ∀ d s d' s', turn ch d s = turn ch d' s'
def FixedOp (src : List Char) (o : Op) : Prop := ∀ r c ch, cellAt (rows src) r c = some ch → opOf ch = o → Fixed ch

theorem fixed_nx {g : List (List Char)} {k k' : Ctl} (e : k.r = k'.r ∧ k.c = k'.c) {ch} (h : cellAt g k.r k.c = some ch) (hf : Fixed ch) : nx g k = nx g k' := by
  have h' : cellAt g k'.r k'.c = some ch := by rw [← e.1, ← e.2]; exact h
  simp only [nx, next, h', e.1, e.2]
  rw [hf k.d k.s k'.d k'.s]

theorem fixed_once (S : Seven src) {o} (ho : o = .readChr ∨ o = .dup) (hf : FixedOp src o) {k L}
    (hc : it (rows src) k L = k) (hd : ∀ a b, a < b → b < L → it (rows src) k a ≠ it (rows src) k b) : cn (rows src) k o L ≤ 1 := by
  refine cn_one (fun a b hab hb e e' => ?_)
  have hn : o ≠ .nop := by rcases ho with e | e <;> subst e <;> decide
  obtain ⟨ch, h1, h2⟩ := hasop_fetch hn e
  have := S.uniq _ _ o (by rcases ho with e | e <;> simp [e]) e e'
  have h3 : it (rows src) k (a+1) = it (rows src) k (b+1) := fixed_nx this h1 (hf _ _ ch h1 h2)
  by_cases hbL : b + 1 = L
  · rw [hbL, hc] at h3
    exact hd 0 (a+1) (by omega) (by omega) h3.symm
  · exact hd (a+1) (b+1) (by omega) (by omega) h3

/-- **`밯` 과 `ㅃ` 이 둘 다 방향이 정해진 모음이면, 입력을 읽는 동안 넘침이 없는 7자 `다` 코드는 풀이가 아니다.** -/
theorem add_not_fixed (h7 : hangulCount src ≤ 7) (hs : Uses src .add) (hq : NoOv src)
    (h1 : FixedOp src .readChr) (h2 : FixedOp src .dup) : ¬ Solves wrap64 src := by
  intro h
  have S := seven_add h h7 hs
  obtain ⟨k, L, a1, a2, a3, a4, ⟨t1, b1, c1⟩, ⟨t2, b2, c2⟩, _⟩ := add_loop h h7 hs hq
  have := sm_cn (rows src) k L
  have p1 := cn_pos b1 c1; have p2 := cn_pos b2 c2
  have q1 := fixed_once S (.inl rfl) h1 a2 a3
  have q2 := fixed_once S (.inr rfl) h2 a2 a3
  omega

/-- 여덟 모음은 실제로 `Fixed` 이다 (가정이 헛되지 않은지 확인). -/
example : ∀ ch ∈ ['밯', '뱧', '벟', '볗', '봏', '뵿', '붛', '븋', '빠', '뺘', '뻐', '뼈', '뽀', '뾰', '뿌', '쀼'],
    ∀ d ∈ [Dir.right, .down, .left, .up], ∀ s < 3, turn ch d s = turn ch .down 1 := by decide +kernel

end Aheui
#print axioms Aheui.add_loop
#print axioms Aheui.add_budget
#print axioms Aheui.add_not_fixed
