import Event
/-! # `ㅃ` 을 지나 나가는 길이 셋 이하이면 풀이가 없다
  값 하나를 다루는 동안 서로 다른 값이 하나 늘 수 있는 꼴은 여섯 가지이다(`Ty`). 한 번 늘고 나면, 도로 하나 줄기 전에는 다시 늘지 못한다(`Lo`).
  그래서 느는 양의 합은 늘 1 이하이다. `ㅊ` 의 수와 배치에 조건이 없다. -/
namespace Aheui.Wall
variable {g : List (List Char)} {p a b : Ctl}

/-- 출구는 p, a, b 셋뿐이다. -/
def Thr (g : List (List Char)) (p a b : Ctl) : Prop := ∀ k c j m z, S g c (next g k true) j m z → fetch g k = .dup → next g k true = p ∨ next g k true = a ∨ next g k true = b
theorem Thr.sw (T : Thr g p a b) : Thr g p b a := fun k c j m z h h' => (T k c j m z h h').imp id Or.symm
theorem Thr.rot (T : Thr g p a b) : Thr g a p b := fun k c j m z h h' => by rcases T k c j m z h h' with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h)

/-- 다음 사건이 `ㅃ` 이고 f 로 나간다. -/
def Dr (g : List (List Char)) (k f : Ctl) : Prop := ∃ t, Clean g k t ∧ fetch g t = .dup ∧ next g t true = f
/-- 다음 사건이 자리 t 의 `타` 이다. -/
def Or' (g : List (List Char)) (k t : Ctl) : Prop := Clean g k t ∧ fetch g t = .sub
/-- 다음 사건이 자리 t 에서 하나를 꺼내는 것이다. -/
def Pr (g : List (List Char)) (k t : Ctl) : Prop := Clean g k t ∧ Pl g t

/-- 지금까지 지난 출구와 그때의 여벌 수 -/
def V (g : List (List Char)) (c : Bool) (L : List (Ctl × Nat)) (k : Ctl) (j : Nat) : Prop := ∀ e i, (e, i) ∈ L → ∃ n, Kp g c n e i k j
variable {c : Bool} {k t f z : Ctl} {j i : Nat} {m : Int} {L : List (Ctl × Nat)}
theorem V.hop (v : V g c L k j) {k' j'} (h : Hop g c k j k' j') : V g c L k' j' := fun e i he => by
  obtain ⟨n, a⟩ := v e i he; obtain ⟨n', b⟩ := h; exact ⟨_, kp_trans a b⟩
theorem v0 : V g c [] k j := fun _ _ h => nomatch h
theorem v1 : V g c [(k, j)] k j := fun e i h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨0, .z⟩

theorem S.dd (h : S g c k j m z) (v : V g c L k j) (hd : Dr g k f) : S g c f (j+1) m z ∧ V g c ((f, j+1) :: L) f (j+1) ∧ ∀ i, (f, i) ∈ L → j + 1 < i := by
  obtain ⟨t, h1, h2, rfl⟩ := hd
  obtain ⟨s, q⟩ := h.dup h1 h2
  refine ⟨s, fun e i he => ?_, fun i hi => ?_⟩
  · rcases List.mem_cons.1 he with he | he
    · cases he; exact ⟨0, .z⟩
    · exact v.hop q e i he
  · apply Classical.byContradiction; intro hn
    obtain ⟨n, hk⟩ := v _ i hi
    obtain ⟨n', q⟩ := q
    exact s.no ⟨n + n', by have := kp_trans hk q; exact this⟩ (by omega)
theorem S.nx (T : Thr g p a b) (h : S g c k j m z) (v : V g c L k j) :
    (∃ t, Or' g k t) ∨ (∃ t, Pr g k t) ∨ ∃ f, (f = p ∨ f = a ∨ f = b) ∧ Dr g k f ∧ S g c f (j+1) m z ∧ V g c ((f, j+1) :: L) f (j+1) ∧ ∀ i, (f, i) ∈ L → j + 1 < i := by
  obtain ⟨t, h1, h2 | h2 | h2⟩ := h.ev
  · have d : Dr g k (next g t true) := ⟨t, h1, h2, rfl⟩
    have q := h.dd v d
    exact .inr (.inr ⟨_, T _ _ _ _ _ q.1 h2, d, q⟩)
  · exact .inl ⟨t, h1, h2⟩
  · exact .inr (.inl ⟨t, h1, h2⟩)
theorem S.o0 (h : S g c k 0 m z) (o : Or' g k t) : m = -1 ∧ z = next g t true := by
  rcases h.sub o.1 o.2 with ⟨_, a, b⟩ | ⟨a, _⟩ | ⟨i, _, a, _⟩
  · exact ⟨a, b⟩
  · omega
  · omega
theorem S.o1 (h : S g c k 1 m z) (o : Or' g k t) : m = 0 ∧ z = next g t true := by
  rcases h.sub o.1 o.2 with ⟨a, _⟩ | ⟨_, a, b⟩ | ⟨i, _, a, _⟩
  · omega
  · exact ⟨a, b⟩
  · omega
theorem S.o2 (h : S g c k (i+2) m z) (v : V g c L k (i+2)) (o : Or' g k t) : ∃ m', m = 1 + m' ∧ S g c (next g t true) i m' z ∧ V g c L (next g t true) i := by
  rcases h.sub o.1 o.2 with ⟨a, _⟩ | ⟨a, _⟩ | ⟨i', m', a, b, d, e⟩
  · omega
  · omega
  · obtain rfl : i = i' := by omega
    exact ⟨m', b, d, v.hop e⟩
theorem S.p0 (h : S g c k 0 m z) (o : Pr g k t) : m = -1 ∧ z = ex g c t := by
  rcases h.pl o.1 o.2 with ⟨_, a, b⟩ | ⟨i, a, _⟩
  · exact ⟨a, b⟩
  · omega
theorem S.p1 (h : S g c k (i+1) m z) (v : V g c L k (i+1)) (o : Pr g k t) : S g c (ex g c t) i m z ∧ V g c L (ex g c t) i := by
  rcases h.pl o.1 o.2 with ⟨a, _⟩ | ⟨i', a, d, e⟩
  · omega
  · obtain rfl : i = i' := by omega
    exact ⟨d, v.hop e⟩

/-! ### 출구가 A 뿐인 길 -/

/-- k 에서 값 하나를 다루는 동안 지나는 `ㅃ` 의 출구는 모두 A 이다. -/
def Only (g : List (List Char)) (A : Ctl → Prop) (c : Bool) (k : Ctl) (j : Nat) : Prop := ∀ n k' j', Kp g c n k j k' j' → fetch g k' = .dup → A (next g k' true)
variable {A : Ctl → Prop}
theorem Only.kp {n k' j'} (o : Only g A c k j) (h : Kp g c n k j k' j') : Only g A c k' j' := fun _ _ _ a b => o _ _ _ (kp_trans h a) b
theorem Only.dd (o : Only g A c k j) (d : Dr g k f) : A f ∧ Only g A c f (j+1) := by
  obtain ⟨t, a, b, rfl⟩ := d
  obtain ⟨n, h⟩ := a.kp (c := c) (j := j)
  exact ⟨o _ _ _ h b, o.kp (.s h (by simp [ke, b]))⟩
theorem Only.oo (o : Only g A c k (i+2)) (h : Or' g k t) : Only g A c (next g t true) i := by
  obtain ⟨n, a⟩ := h.1.kp (c := c) (j := i+2)
  exact o.kp (.s a (by simp [ke, h.2]))
theorem Only.pp (o : Only g A c k (i+1)) (h : Pr g k t) : Only g A c (ex g c t) i := by
  obtain ⟨n, a⟩ := h.1.kp (c := c) (j := i+1)
  refine o.kp (.s a ?_)
  rcases h.2 with e | e | e <;> simp [ke, ex, e]
/-- 값 n 개를 차례로 다루는 동안 늘 A 로만 나갈 때 느는 양의 합 -/
inductive WkA (g : List (List Char)) (A : Ctl → Prop) : Nat → Ctl → Int → Prop where
  | z {k} : WkA g A 0 k 0
  | s {n c k m z t} : S g c k 0 m z → Only g A c k 0 → WkA g A n z t → WkA g A (n+1) k (m + t)

/-- `ㅃ` 과 `타` 만 되풀이하는 바퀴 -/
theorem S.oloop (h : S g c b 1 m z) (o : Or' g b t) (d : Dr g (next g t true) b) : False := by
  obtain ⟨tb, d1, d2, d3⟩ := d
  refine h.ring (L := [(t, 1), (tb, 0)]) (fun t' μ ht => ?_) (List.mem_cons_self ..) o.1 (Nat.le_refl _)
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨o.2, by omega, tb, 0, by simp, d1, by omega⟩)
  · exact .inl ⟨d2, t, 1, by simp, by rw [d3]; exact o.1, by omega⟩

/-! ### 값 하나를 다루는 동안 -/

/-- p 를 이미 지났고 여벌이 없으면 더 늘지 않는다. a 로 나간 경우. -/
theorem flat0a (T : Thr g p a b) (h : S g c a 1 m z) (v : V g c [(a, 1), (p, 1)] a 1) : m ≤ 0 := by
  rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
  · have := h.o1 ho; omega
  · obtain ⟨h, v⟩ := h.p1 (i := 0) v ho
    rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
    · have := h.o0 ho; omega
    · have := h.p0 ho; omega
    · have := n 1 (by simp); omega
    · have := n 1 (by simp); omega
    · rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
      · have := h.o1 ho; omega
      · obtain ⟨h, v⟩ := h.p1 (i := 0) v ho
        rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
        · have := h.o0 ho; omega
        · have := h.p0 ho; omega
        · have := n 1 (by simp); omega
        · have := n 1 (by simp); omega
        · have := n 1 (by simp); omega
      · have := n 1 (by simp); omega
      · have := n 1 (by simp); omega
      · have := n 1 (by simp); omega
  · have := n 1 (by simp); omega
  · have := n 1 (by simp); omega
  · rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
    · obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 0) v ho
      rcases h.nx T v with ⟨t', ho'⟩ | ⟨t', ho'⟩ | ⟨f, rfl | rfl | rfl, hd', h, v, n⟩
      · have := h.o0 ho'; omega
      · have := h.p0 ho'; omega
      · have := n 1 (by simp); omega
      · have := n 1 (by simp); omega
      · exact (h.oloop ho hd').elim
    · obtain ⟨h, v⟩ := h.p1 (i := 1) v ho
      rcases h.nx T v with ⟨t', ho'⟩ | ⟨t', ho'⟩ | ⟨f, rfl | rfl | rfl, hd', h, v, n⟩
      · have := h.o1 ho'; omega
      · obtain ⟨h, v⟩ := h.p1 (i := 0) v ho'
        rcases h.nx T v with ⟨t', ho''⟩ | ⟨t', ho''⟩ | ⟨f, rfl | rfl | rfl, hd', h, v, n⟩
        · have := h.o0 ho''; omega
        · have := h.p0 ho''; omega
        · have := n 1 (by simp); omega
        · have := n 1 (by simp); omega
        · obtain ⟨h, v⟩ := h.p1 (i := 0) v ho
          have := h.p0 ho'; omega
      · have := n 1 (by simp); omega
      · have := n 1 (by simp); omega
      · have := n 2 (by simp); omega
    · have := n 1 (by simp); omega
    · have := n 1 (by simp); omega
    · have := n 2 (by simp); omega

/-- p 를 이미 지났고 여벌이 없으면 더 늘지 않는다. -/
theorem flat0 (T : Thr g p a b) (h : S g c k 0 m z) (v : V g c [(p, 1)] k 0) : m ≤ 0 := by
  rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
  · have := h.o0 ho; omega
  · have := h.p0 ho; omega
  · have := n 1 (by simp); omega
  · exact flat0a T h v
  · exact flat0a T.sw h v

/-- 하나가 느는 여섯 가지 꼴. z 는 그 값을 다 다룬 자리이다. -/
def Ty (g : List (List Char)) (p a b : Ctl) (c : Bool) (z : Ctl) : Prop :=
  (∃ t1 t2, Dr g p a ∧ Or' g a t1 ∧ Dr g (next g t1 true) b ∧ Or' g b t2 ∧ z = next g t2 true) ∨
  (∃ t2 t3, Dr g p a ∧ Dr g a b ∧ Or' g b t2 ∧ Or' g (next g t2 true) t3 ∧ z = next g t3 true) ∨
  (∃ t3, Pr g z t3) ∨
  (∃ t1 t2, Dr g p a ∧ Or' g a t1 ∧ Dr g (next g t1 true) b ∧ Pr g b t2 ∧ z = next g t1 true) ∨
  (∃ t1 t3, Dr g p a ∧ Pr g a t1 ∧ Or' g b t3 ∧ Dr g (next g t3 true) a ∧ z = next g t3 true) ∨
  (∃ t2 t3, Dr g p a ∧ Dr g a b ∧ Or' g b t2 ∧ Pr g (next g t2 true) t3 ∧ Dr g (ex g c t3) a ∧ z = ex g c t3) ∨
  (∃ t2 t3, Dr g p a ∧ Dr g a b ∧ Pr g b t2 ∧ Or' g (ex g c t2) t3 ∧ Dr g (next g t3 true) a ∧ z = next g t3 true)

/-- `ㅃ` `ㅃ` 뒤에 여벌이 셋일 때 -/
theorem pos3 (T : Thr g p a b) (d1 : Dr g p a) (d2 : Dr g a b) (h : S g c b 3 m z) (v : V g c [(b, 3), (a, 2), (p, 1)] b 3) : m ≤ 0 ∨ m = 1 ∧ Ty g p a b c z := by
  rcases h.nx T v with ⟨t2, h2⟩ | ⟨t2, h2⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
  · obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 1) v h2
    rcases h.nx T v with ⟨t3, h3⟩ | ⟨t3, h3⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
    · obtain ⟨rfl, rfl⟩ := h.o1 h3
      exact .inr ⟨rfl, .inr (.inl ⟨t2, t3, d1, d2, h2, h3, rfl⟩)⟩
    · obtain ⟨h, v⟩ := h.p1 (i := 0) v h3
      rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
      · have := h.o0 ho; left; omega
      · have := h.p0 ho; left; omega
      · have := n 1 (by simp); omega
      · obtain ⟨h, v, n⟩ := h.dd v d2
        obtain ⟨m'', rfl, h, v⟩ := h.o2 (i := 0) v h2
        obtain ⟨rfl, rfl⟩ := h.p0 h3
        exact .inr ⟨rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨t2, t3, d1, d2, h2, h3, hd, rfl⟩)))))⟩
      · obtain ⟨rfl, rfl⟩ := h.o1 h2
        exact .inr ⟨rfl, .inr (.inr (.inl ⟨t3, h3⟩))⟩
    · have := n 1 (by simp); omega
    · have := n 2 (by simp); omega
    · -- `ㅃ` `타` 바퀴: 여벌이 둘이어도 갇힌다
      obtain ⟨m'', rfl, h, v⟩ := h.o2 (i := 0) v h2
      obtain ⟨h, _, _⟩ := h.dd v hd
      exact (h.oloop h2 hd).elim
  · obtain ⟨h, v⟩ := h.p1 (i := 2) v h2
    rcases h.nx T v with ⟨t3, h3⟩ | ⟨t3, h3⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
    · obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 0) v h3
      rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
      · have := h.o0 ho; left; omega
      · have := h.p0 ho; left; omega
      · have := n 1 (by simp); omega
      · obtain ⟨h, v, n⟩ := h.dd v d2
        obtain ⟨h, v⟩ := h.p1 (i := 1) v h2
        obtain ⟨rfl, rfl⟩ := h.o1 h3
        exact .inr ⟨rfl, .inr (.inr (.inr (.inr (.inr (.inr ⟨t2, t3, d1, d2, h2, h3, hd, rfl⟩)))))⟩
      · obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
        have := h.o0 h3; left; omega
    · obtain ⟨h, v⟩ := h.p1 (i := 1) v h3
      rcases h.nx T v with ⟨t4, h4⟩ | ⟨t4, h4⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
      · have := h.o1 h4; left; omega
      · obtain ⟨h, v⟩ := h.p1 (i := 0) v h4
        rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
        · have := h.o0 ho; left; omega
        · have := h.p0 ho; left; omega
        · have := n 1 (by simp); omega
        · obtain ⟨h, v, n⟩ := h.dd v d2
          obtain ⟨h, v⟩ := h.p1 (i := 1) v h2
          obtain ⟨h, v⟩ := h.p1 (i := 0) v h3
          have := h.p0 h4; left; omega
        · obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
          have := h.p0 h3; left; omega
      · have := n 1 (by simp); omega
      · have := n 2 (by simp); omega
      · obtain ⟨h, v⟩ := h.p1 (i := 1) v h2
        obtain ⟨h, v⟩ := h.p1 (i := 0) v h3
        obtain ⟨h, v, n⟩ := h.dd v hd
        obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
        have := h.p0 h3; left; omega
    · have := n 1 (by simp); omega
    · have := n 2 (by simp); omega
    · have := n 3 (by simp); omega
  · have := n 1 (by simp); omega
  · have := n 2 (by simp); omega
  · have := n 3 (by simp); omega

/-- p 바로 뒤에 a 를 지났을 때 -/
theorem pos2 (T : Thr g p a b) (d1 : Dr g p a) (h : S g c a 2 m z) (v : V g c [(a, 2), (p, 1)] a 2) : m ≤ 0 ∨ m = 1 ∧ Ty g p a b c z := by
  rcases h.nx T v with ⟨t1, h1⟩ | ⟨t1, h1⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
  · obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 0) v h1
    rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, d2, h, v, n⟩
    · have := h.o0 ho; left; omega
    · have := h.p0 ho; left; omega
    · have := n 1 (by simp); omega
    · exact (h.oloop h1 d2).elim
    · rcases h.nx T v with ⟨t2, h2⟩ | ⟨t2, h2⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
      · obtain ⟨rfl, rfl⟩ := h.o1 h2
        exact .inr ⟨rfl, .inl ⟨t1, t2, d1, h1, d2, h2, rfl⟩⟩
      · obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
        rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
        · have := h.o0 ho; left; omega
        · have := h.p0 ho; left; omega
        · have := n 1 (by simp); omega
        · obtain ⟨rfl, rfl⟩ := h.o1 h1
          exact .inr ⟨rfl, .inr (.inr (.inr (.inl ⟨t1, t2, d1, h1, d2, h2, rfl⟩)))⟩
        · have := n 1 (by simp); omega
      · have := n 1 (by simp); omega
      · have := n 2 (by simp); omega
      · have := n 1 (by simp); omega
  · obtain ⟨h, v⟩ := h.p1 (i := 1) v h1
    rcases h.nx T v with ⟨t, ho⟩ | ⟨t2, h2⟩ | ⟨f, rfl | rfl | rfl, d2, h, v, n⟩
    · have := h.o1 ho; left; omega
    · obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
      rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
      · have := h.o0 ho; left; omega
      · have := h.p0 ho; left; omega
      · have := n 1 (by simp); omega
      · obtain ⟨h, v⟩ := h.p1 (i := 0) v h1
        have := h.p0 h2; left; omega
      · rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
        · have := h.o1 ho; left; omega
        · obtain ⟨h, v⟩ := h.p1 (i := 0) v ho
          rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
          · have := h.o0 ho; left; omega
          · have := h.p0 ho; left; omega
          · have := n 1 (by simp); omega
          · obtain ⟨h, v⟩ := h.p1 (i := 0) v h1
            have := h.p0 h2; left; omega
          · have := n 1 (by simp); omega
        · have := n 1 (by simp); omega
        · have := n 2 (by simp); omega
        · have := n 1 (by simp); omega
    · have := n 1 (by simp); omega
    · have := n 2 (by simp); omega
    · rcases h.nx T v with ⟨t3, h3⟩ | ⟨t3, h3⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
      · obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 0) v h3
        rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, d3, h, v, n⟩
        · have := h.o0 ho; left; omega
        · have := h.p0 ho; left; omega
        · have := n 1 (by simp); omega
        · obtain ⟨h, v⟩ := h.p1 (i := 0) v h1
          obtain ⟨h, v, n⟩ := h.dd v d2
          obtain ⟨rfl, rfl⟩ := h.o1 h3
          exact .inr ⟨rfl, .inr (.inr (.inr (.inr (.inl ⟨t1, t3, d1, h1, h3, d3, rfl⟩))))⟩
        · exact (h.oloop h3 d3).elim
      · obtain ⟨h, v⟩ := h.p1 (i := 1) v h3
        rcases h.nx T v with ⟨t, ho⟩ | ⟨t4, h4⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
        · have := h.o1 ho; left; omega
        · obtain ⟨h, v⟩ := h.p1 (i := 0) v h4
          rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
          · have := h.o0 ho; left; omega
          · have := h.p0 ho; left; omega
          · have := n 1 (by simp); omega
          · obtain ⟨h, v⟩ := h.p1 (i := 0) v h1
            obtain ⟨h, v, n⟩ := h.dd v d2
            obtain ⟨h, v⟩ := h.p1 (i := 0) v h3
            have := h.p0 h4; left; omega
          · obtain ⟨h, v⟩ := h.p1 (i := 0) v h3
            have := h.p0 h4; left; omega
        · have := n 1 (by simp); omega
        · have := n 2 (by simp); omega
        · have := n 2 (by simp); omega
      · have := n 1 (by simp); omega
      · have := n 2 (by simp); omega
      · have := n 2 (by simp); omega
  · have := n 1 (by simp); omega
  · have := n 2 (by simp); omega
  · exact pos3 T d1 hd h v

/-- 처음 지난 출구가 p 이면, 늘지 않거나 하나 늘고 그 꼴은 `Ty` 이다. -/
theorem pos1 (T : Thr g p a b) (h : S g c p 1 m z) : m ≤ 0 ∨ m = 1 ∧ (Ty g p a b c z ∨ Ty g p b a c z) := by
  rcases h.nx T v1 with ⟨t1, h1⟩ | ⟨t1, h1⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, n⟩
  · have := h.o1 h1; left; omega
  · obtain ⟨h, v⟩ := h.p1 (i := 0) v1 h1
    exact .inl (flat0 T h v)
  · have := n 1 (by simp); omega
  · exact (pos2 T hd h v).imp id fun h => ⟨h.1, .inl h.2⟩
  · exact (pos2 T.sw hd h v).imp id fun h => ⟨h.1, .inr h.2⟩

/-! ### 한 번 늘고 난 뒤 -/

/-- 값을 N 개보다 적게 다루는 동안에는 느는 양의 합이 1 이하이다. 되풀이의 가정이다. -/
def Hy (g : List (List Char)) (N : Nat) : Prop := ∀ n, n < N → ∀ k t, Wk g n k t → t ≤ 1
/-- z 부터 값을 N 개까지 다루는 동안 더 늘지 않는다. -/
def Lo (g : List (List Char)) (N : Nat) (z : Ctl) : Prop := ∀ n, n ≤ N → ∀ t, Wk g n z t → t ≤ 0
variable {N : Nat}

/-- 다음 사건이 `ㅃ` 이 아니면 바로 하나 준다. -/
theorem loE (hy : Hy g N) (h : (∃ t, Or' g z t) ∨ ∃ t, Pr g z t) : Lo g N z := by
  intro n hn T w
  cases w with
  | z => exact Int.le_refl _
  | @s n c _ m y t s w =>
    have := hy n (by omega) _ _ w
    rcases h with ⟨t, h⟩ | ⟨t, h⟩
    · have := s.o0 h; omega
    · have := s.p0 h; omega
/-- 첫 값에서 하나 주는 경우 -/
theorem first (hy : Hy g N) {n t} (hn : n < N) (w : Wk g n z t) (h : m ≤ -1) : m + t ≤ 0 := by have := hy n hn _ _ w; omega

theorem lo2 (T : Thr g p a b) (hy : Hy g N) {t1 t2} (d1 : Dr g p a) (h1 : Or' g a t1) (d2 : Dr g (next g t1 true) b) (h2 : Or' g b t2) : Lo g N (next g t2 true) := by
  intro n hn tt w
  cases w with
  | z => exact Int.le_refl _
  | @s n c _ m y t s w =>
    obtain ⟨tb, b1, b2, b3⟩ := d2
    obtain ⟨tp, p1, p2, p3⟩ := d1
    rcases s.nx T v0 with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, ⟨tz, z1, z2, z3⟩, h, v, _⟩
    · exact first hy (by omega) w (by have := s.o0 ho; omega)
    · exact first hy (by omega) w (by have := s.p0 ho; omega)
    all_goals exfalso
    · refine h.ring (L := [(tz, 0), (tp, 1), (t1, 2), (tb, 0), (t2, 1)]) (fun t μ ht => ?_) (t := tp) (μ := 1) (by simp) p1 (Nat.le_refl _)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨z2, tp, 1, by simp, by rw [z3]; exact p1, by omega⟩
      · exact .inl ⟨p2, t1, 2, by simp, by rw [p3]; exact h1.1, by omega⟩
      · exact .inr (.inl ⟨h1.2, by omega, tb, 0, by simp, b1, by omega⟩)
      · exact .inl ⟨b2, t2, 1, by simp, by rw [b3]; exact h2.1, by omega⟩
      · exact .inr (.inl ⟨h2.2, by omega, tz, 0, by simp, z1, by omega⟩)
    · refine h.ring (L := [(tz, 0), (t1, 1), (tb, 0), (t2, 1)]) (fun t μ ht => ?_) (t := t1) (μ := 1) (by simp) h1.1 (Nat.le_refl _)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨z2, t1, 1, by simp, by rw [z3]; exact h1.1, by omega⟩
      · exact .inr (.inl ⟨h1.2, by omega, tb, 0, by simp, b1, by omega⟩)
      · exact .inl ⟨b2, t2, 1, by simp, by rw [b3]; exact h2.1, by omega⟩
      · exact .inr (.inl ⟨h2.2, by omega, tz, 0, by simp, z1, by omega⟩)
    · exact h.oloop h2 ⟨tz, z1, z2, z3⟩

theorem lo3 (T : Thr g p a b) (hy : Hy g N) {t2 t3} (d1 : Dr g p a) (d2 : Dr g a b) (h2 : Or' g b t2) (h3 : Or' g (next g t2 true) t3) : Lo g N (next g t3 true) := by
  intro n; induction n with
  | zero => intro _ tt w; cases w; exact Int.le_refl _
  | succ n ih =>
    intro hn tt w
    cases w with
    | @s _ c _ m y t s w =>
      rcases s.nx T v0 with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, ⟨tz, z1, z2, z3⟩, h, v, _⟩
      · exact first hy (by omega) w (by have := s.o0 ho; omega)
      · exact first hy (by omega) w (by have := s.p0 ho; omega)
      · exfalso
        obtain ⟨tb, b1, b2, b3⟩ := d2
        obtain ⟨tp, p1, p2, p3⟩ := d1
        refine h.ring (L := [(tz, 0), (tp, 1), (tb, 2), (t2, 3), (t3, 1)]) (fun t μ ht => ?_) (t := tp) (μ := 1) (by simp) p1 (Nat.le_refl _)
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨z2, tp, 1, by simp, by rw [z3]; exact p1, by omega⟩
        · exact .inl ⟨p2, tb, 2, by simp, by rw [p3]; exact b1, by omega⟩
        · exact .inl ⟨b2, t2, 3, by simp, by rw [b3]; exact h2.1, by omega⟩
        · exact .inr (.inl ⟨h2.2, by omega, t3, 1, by simp, h3.1, by omega⟩)
        · exact .inr (.inl ⟨h3.2, by omega, tz, 0, by simp, z1, by omega⟩)
      · obtain ⟨h, v, _⟩ := h.dd v d2
        obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 0) v h2
        obtain ⟨rfl, rfl⟩ := h.o0 h3
        have := ih (by omega) _ w; omega
      · obtain ⟨rfl, rfl⟩ := h.o1 h2
        have := loE hy (.inl ⟨t3, h3⟩) n (by omega) _ w; omega

theorem lo6 (T : Thr g p a b) (hy : Hy g N) {t1 t2} (d1 : Dr g p a) (h1 : Or' g a t1) (d2 : Dr g (next g t1 true) b) (h2 : Pr g b t2) : Lo g N (next g t1 true) := by
  intro n; induction n with
  | zero => intro _ tt w; cases w; exact Int.le_refl _
  | succ n ih =>
    intro hn tt w
    cases w with
    | @s _ c _ m y t s w =>
      obtain ⟨h, v, _⟩ := s.dd v0 d2
      obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
      rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, k⟩
      · exact first hy (by omega) w (by have := h.o0 ho; omega)
      · exact first hy (by omega) w (by have := h.p0 ho; omega)
      · obtain ⟨h, v, _⟩ := h.dd v d1
        obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 0) v h1
        obtain ⟨_, _, k⟩ := h.dd v d2
        have := k 1 (by simp); omega
      · obtain ⟨rfl, rfl⟩ := h.o1 h1
        have := ih (by omega) _ w; omega
      · have := k 1 (by simp); omega

theorem lo10 (T : Thr g p a b) (hy : Hy g N) {t1 t3} (d1 : Dr g p a) (h1 : Pr g a t1) (h3 : Or' g b t3) (d3 : Dr g (next g t3 true) a) : Lo g N (next g t3 true) := by
  intro n; induction n with
  | zero => intro _ tt w; cases w; exact Int.le_refl _
  | succ n ih =>
    intro hn tt w
    cases w with
    | @s _ c _ m y t s w =>
      obtain ⟨h, v, _⟩ := s.dd v0 d3
      obtain ⟨h, v⟩ := h.p1 (i := 0) v h1
      rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, hd, h, v, k⟩
      · exact first hy (by omega) w (by have := h.o0 ho; omega)
      · exact first hy (by omega) w (by have := h.p0 ho; omega)
      · obtain ⟨_, _, k⟩ := h.dd v d1
        have := k 1 (by simp); omega
      · have := k 1 (by simp); omega
      · obtain ⟨rfl, rfl⟩ := h.o1 h3
        have := ih (by omega) _ w; omega

/-- 출구 p 와 a 가 같을 수 없다: 둘이 같으면 같은 자리를 여벌이 는 채 다시 지난다. -/
theorem S.pa (h : S g c p 1 m z) (d1 : Dr g p a) (e : a = p) : False := by
  subst e; obtain ⟨_, _, k⟩ := h.dd v1 d1; have := k 1 (by simp); omega
theorem Dr.det {f'} (h : Dr g k f) (h' : Dr g k f') : f = f' := by
  obtain ⟨t, a, b, c⟩ := h; obtain ⟨t', a', b', c'⟩ := h'
  rw [← c, ← c', a.det a' (idle_dup b) (idle_dup b')]

theorem lo11 (T : Thr g p a b) (hy : Hy g N) {t2 t3} (d1 : Dr g p a) (d2 : Dr g a b) (h2 : Or' g b t2) (h3 : Pr g (next g t2 true) t3) {c0} (d3 : Dr g (ex g c0 t3) a) : ∀ c1, Lo g N (ex g c1 t3) := by
  intro c1 n; induction n generalizing c1 with
  | zero => intro _ tt w; cases w; exact Int.le_refl _
  | succ n ih =>
    intro hn tt w
    cases w with
    | @s _ c _ m y t s w =>
      rcases s.nx T v0 with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, d4, h, v, _⟩
      · exact first hy (by omega) w (by have := s.o0 ho; omega)
      · exact first hy (by omega) w (by have := s.p0 ho; omega)
      · exfalso
        by_cases hc : c1 = c0
        · subst hc; exact h.pa d1 (d3.det d4)
        obtain ⟨tb, b1, b2, b3⟩ := d2
        obtain ⟨tp, p1, p2, p3⟩ := d1
        obtain ⟨ta, a1, a2, a3⟩ := d3
        obtain ⟨tz, z1, z2, z3⟩ := d4
        refine h.ring (L := [(ta, 0), (tz, 0), (tp, 1), (tb, 1), (t2, 2), (t3, 0)]) (fun t μ ht => ?_) (t := tp) (μ := 1) (by simp) p1 (Nat.le_refl _)
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨a2, tb, 1, by simp, by rw [a3]; exact b1, by omega⟩
        · exact .inl ⟨z2, tp, 1, by simp, by rw [z3]; exact p1, by omega⟩
        · exact .inl ⟨p2, tb, 1, by simp, by rw [p3]; exact b1, by omega⟩
        · exact .inl ⟨b2, t2, 2, by simp, by rw [b3]; exact h2.1, by omega⟩
        · exact .inr (.inl ⟨h2.2, by omega, t3, 0, by simp, h3.1, by omega⟩)
        · refine .inr (.inr ⟨h3.2, fun c2 => ?_⟩)
          by_cases hc2 : c2 = c0
          · subst hc2; exact ⟨ta, 0, by simp, a1, by omega⟩
          · obtain rfl : c2 = c1 := by cases c2 <;> cases c1 <;> cases c0 <;> simp_all
            exact ⟨tz, 0, by simp, z1, by omega⟩
      · obtain ⟨h, v, _⟩ := h.dd v d2
        obtain ⟨m', rfl, h, v⟩ := h.o2 (i := 0) v h2
        obtain ⟨rfl, rfl⟩ := h.p0 h3
        have := ih _ (by omega) _ w; omega
      · obtain ⟨rfl, rfl⟩ := h.o1 h2
        have := loE hy (.inr ⟨t3, h3⟩) n (by omega) _ w; omega

theorem lo12 (T : Thr g p a b) (hy : Hy g N) {t2 t3} (d1 : Dr g p a) (d2 : Dr g a b) (h2 : Pr g b t2) {c0} (h3 : Or' g (ex g c0 t2) t3) (d3 : Dr g (next g t3 true) a) :
    ∀ c1 t4, Or' g (ex g c1 t2) t4 → Lo g N (next g t4 true) := by
  intro c1 t4 h4 n; induction n generalizing c1 t4 with
  | zero => intro _ tt w; cases w; exact Int.le_refl _
  | succ n ih =>
    intro hn tt w
    cases w with
    | @s _ c _ m y t s w =>
      rcases s.nx T v0 with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, d4, h, v, _⟩
      · exact first hy (by omega) w (by have := s.o0 ho; omega)
      · exact first hy (by omega) w (by have := s.p0 ho; omega)
      · exfalso
        by_cases hc : c1 = c0
        · subst hc
          rw [← h3.1.det h4.1 (idle_sub h3.2) (idle_sub h4.2)] at d4
          exact h.pa d1 (d3.det d4)
        obtain ⟨tb, b1, b2, b3⟩ := d2
        obtain ⟨tp, p1, p2, p3⟩ := d1
        obtain ⟨ta, a1, a2, a3⟩ := d3
        obtain ⟨tz, z1, z2, z3⟩ := d4
        refine h.ring (L := [(ta, 0), (tz, 0), (tp, 1), (tb, 1), (t2, 2), (t3, 1), (t4, 1)]) (fun t μ ht => ?_) (t := tp) (μ := 1) (by simp) p1 (Nat.le_refl _)
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ht
        rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨a2, tb, 1, by simp, by rw [a3]; exact b1, by omega⟩
        · exact .inl ⟨z2, tp, 1, by simp, by rw [z3]; exact p1, by omega⟩
        · exact .inl ⟨p2, tb, 1, by simp, by rw [p3]; exact b1, by omega⟩
        · exact .inl ⟨b2, t2, 2, by simp, by rw [b3]; exact h2.1, by omega⟩
        · refine .inr (.inr ⟨h2.2, fun c2 => ?_⟩)
          by_cases hc2 : c2 = c0
          · subst hc2; exact ⟨t3, 1, by simp, h3.1, by omega⟩
          · obtain rfl : c2 = c1 := by cases c2 <;> cases c1 <;> cases c0 <;> simp_all
            exact ⟨t4, 1, by simp, h4.1, by omega⟩
        · exact .inr (.inl ⟨h3.2, by omega, ta, 0, by simp, a1, by omega⟩)
        · exact .inr (.inl ⟨h4.2, by omega, tz, 0, by simp, z1, by omega⟩)
      · obtain ⟨h, v, _⟩ := h.dd v d2
        obtain ⟨h, v⟩ := h.p1 (i := 1) v h2
        rcases h.nx T v with ⟨t5, h5⟩ | ⟨t5, h5⟩ | ⟨f, rfl | rfl | rfl, d5, h, v, k⟩
        · obtain ⟨rfl, rfl⟩ := h.o1 h5
          have := ih _ _ h5 (by omega) _ w; omega
        · obtain ⟨h, v⟩ := h.p1 (i := 0) v h5
          rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, d5, h, v, k⟩
          · exact first hy (by omega) w (by have := h.o0 ho; omega)
          · exact first hy (by omega) w (by have := h.p0 ho; omega)
          · obtain ⟨_, _, k⟩ := h.dd v d1; have := k 1 (by simp); omega
          · have := k 1 (by simp); omega
          · obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
            exact first hy (by omega) w (by have := h.p0 h5; omega)
        · obtain ⟨_, _, k⟩ := h.dd v d1; have := k 1 (by simp); omega
        · have := k 1 (by simp); omega
        · have := k 2 (by simp); omega
      · obtain ⟨h, v⟩ := h.p1 (i := 0) v h2
        rcases h.nx T v with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, d5, h, v, k⟩
        · exact first hy (by omega) w (by have := h.o0 ho; omega)
        · exact first hy (by omega) w (by have := h.p0 ho; omega)
        · obtain ⟨h, v, _⟩ := h.dd v d1
          obtain ⟨_, _, k⟩ := h.dd v d2; have := k 1 (by simp); omega
        · obtain ⟨_, _, k⟩ := h.dd v d2; have := k 1 (by simp); omega
        · have := k 1 (by simp); omega

/-- 하나 늘고 나면, 도로 하나 줄기 전에는 늘지 않는다. -/
theorem lo (T : Thr g p a b) (hy : Hy g N) (h : Ty g p a b c z) : Lo g N z := by
  rcases h with ⟨t1, t2, d1, h1, d2, h2, rfl⟩ | ⟨t2, t3, d1, d2, h2, h3, rfl⟩ | ⟨t3, h3⟩ | ⟨t1, t2, d1, h1, d2, h2, rfl⟩ | ⟨t1, t3, d1, h1, h3, d3, rfl⟩ | ⟨t2, t3, d1, d2, h2, h3, d3, rfl⟩ | ⟨t2, t3, d1, d2, h2, h3, d3, rfl⟩
  · exact lo2 T hy d1 h1 d2 h2
  · exact lo3 T hy d1 d2 h2 h3
  · exact loE hy (.inr ⟨t3, h3⟩)
  · exact lo6 T hy d1 h1 d2 h2
  · exact lo10 T hy d1 h1 h3 d3
  · exact lo11 T hy d1 d2 h2 h3 d3 _
  · exact lo12 T hy d1 d2 h2 h3 d3 _ _ h3

/-- 값을 차례로 다루는 동안 느는 양의 합은 늘 1 이하이다. -/
theorem walk3 (T : Thr g p a b) : ∀ N, Hy g N := by
  intro N; induction N with
  | zero => intro n hn; omega
  | succ N hy =>
    intro n hn k tt w
    by_cases hN : n < N
    · exact hy n hN k tt w
    obtain rfl : n = N := by omega
    cases w with
    | z => omega
    | @s n c _ m y t s w =>
      have w1 := hy n (by omega) _ _ w
      have key : ∀ {p a b}, Thr g p a b → S g c p 1 m y → m + t ≤ 1 := fun T h => by
        rcases pos1 T h with h | ⟨h, q | q⟩
        · omega
        · have := lo T hy q n (by omega) _ w; omega
        · have := lo T.sw hy q n (by omega) _ w; omega
      rcases s.nx T v0 with ⟨t, ho⟩ | ⟨t, ho⟩ | ⟨f, rfl | rfl | rfl, _, h, _⟩
      · have := s.o0 ho; omega
      · have := s.p0 ho; omega
      · exact key T h
      · exact key T.rot h
      · exact key T.sw.rot h

variable {src : List Char}

/-- **산술이 `타` 뿐이고 `ㅃ` 을 지나 나가는 길이 셋 이하이면 풀이가 없다.** 글자가 지나갈 수 있는 자리에서만 센다. `ㅊ` 의 수와 모음, 배치에 조건이 없고, 한글은 2^20 자까지 된다. -/
theorem no_three (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Okay [.sub] (fetch (rows src) k)) (T : Thr (rows src) p a b) : False :=
  no_room h hc hok (room_of_walk (G := 1) fun n k t _ w => walk3 T (n+1) n (Nat.lt_succ_self _) k t w) (by decide)

end Aheui.Wall
#print axioms Aheui.Wall.no_three
