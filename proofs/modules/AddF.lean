import AddE
/-! # `다` 만 쓰는 코드 (6): 걸음 수를 제한한 풀이 — **약한 정리**

이 파일의 `SolvesIn N` 으로 얻는 불가능 정리는 모두 *약한 정리* 다. "N 걸음 안에 푸는 코드가 없다" 는 뜻일 뿐,
"푸는 코드가 없다"(`¬ Solves`)는 뜻이 아니다. 하한의 완전한 증명에는 걸음 제한이 없어야 한다.

`Solves` 에는 걸음 제한이 없다. 여기서는 모든 입력에서 N 걸음 안에 끝나는 풀이 `SolvesIn N` 을 다룬다.
7자 `다` 풀이가 있다면, 충분히 긴 모든 입력에서 정해진 순환을 돌다가 N 걸음 안에 `ㅊ` 이 0 을 봐야 한다. -/
namespace Aheui
variable {src : List Char}

/-- 모든 입력에서 N 걸음 안에 정답을 내고 끝난다. `Solves` 보다 강한 조건이라, 이것이 없다는 정리는 약한 정리다. -/
def SolvesIn (N : Nat) (w : Int → Int) (src : List Char) : Prop :=
  ∀ xs, Valid xs → ∃ n out, n ≤ N ∧ eval w (rows src) n start (mem0 xs) = some out ∧ Accept xs out

theorem SolvesIn.solves {N w} (h : SolvesIn N w src) : Solves w src := by
  intro xs hv
  obtain ⟨n, out, _, e, a⟩ := h xs hv
  exact ⟨n, out, e, a⟩

theorem SolvesIn.mono {N M w} (hNM : N ≤ M) (h : SolvesIn N w src) : SolvesIn M w src := by
  intro xs hv
  obtain ⟨n, out, h1, e, a⟩ := h xs hv
  exact ⟨n, out, Nat.le_trans h1 hNM, e, a⟩

/-- 큐를 고른 채 `k` 에서 앞으로만 갈 때, n 걸음 안에 `ㅊ` 이 0 을 본다. -/
def SeesZero (g : List (List Char)) : Nat → Ctl → List Int → List Char → Prop
  | 0, _, _, _ => False
  | n+1, k, l, i => (fetch g k = .br ∧ ∃ t, l = 0 :: t) ∨
      ∃ f out s' l' i', vexec wrap64 (fetch g k) 21 l i = .ok f out s' l' i' ∧ SeesZero g n (nx g k) l' i'

variable {g : List (List Char)}

theorem SeesZero.mono : ∀ {n m k l i}, n ≤ m → SeesZero g n k l i → SeesZero g m k l i := by
  intro n; induction n with
  | zero => intro m k l i _ h; exact h.elim
  | succ n ih =>
    intro m k l i hm h
    cases m with
    | zero => omega
    | succ m =>
      rcases h with h | ⟨f, out, s', l', i', h1, h2⟩
      · exact .inl h
      · exact .inr ⟨f, out, s', l', i', h1, ih (by omega) h2⟩

/-- 멈추지 않는 길에서 끝나려면 `ㅊ` 이 0 을 봐야 한다. -/
theorem must_see (hok : ∀ k, AddOp (fetch g k)) : ∀ n k l i T, (∀ t, fetch g (it g k t) ≠ .halt) →
    (∀ t, (nd (fetch g (it g k t)) : Int) ≤ l.length + Sm g k t) → veval wrap64 g n k 21 l i = some T → SeesZero g n k l i := by
  intro n; induction n with
  | zero => intro k l i T _ _ h; simp [veval] at h
  | succ n ih =>
    intro k l i T hh hn h
    by_cases hz : fetch g k = .br ∧ ∃ t, l = 0 :: t
    · exact .inl hz
    · right
      cases e : vexec wrap64 (fetch g k) 21 l i with
      | halt => exact absurd (ex_halt (hok k) e) (hh 0)
      | stuck => simp [veval, e] at h
      | ok f out s' l' i' =>
        refine ⟨f, out, s', l', i', rfl, ?_⟩
        have hx := (ex (hok k) (.inr rfl) e).2
        have hn0 := hn 0
        simp only [it, Sm] at hn0
        rcases hx with ⟨h1, _⟩ | ⟨_, hf, h3⟩
        · omega
        · have hf : f = true := by
            rcases hf with hf | ⟨t, h4, h5⟩
            · exact hf
            · exact absurd ⟨h4, t, h5⟩ hz
          subst hf
          rcases h3 with ⟨h4, h5, _⟩ | ⟨_, h4, _⟩
          · subst h4
            have i1 : ∀ t, it g (nx g k) t = it g k (t+1) := by intro t; rw [Nat.add_comm, it_add]; rfl
            simp only [veval, e] at h
            cases e1 : veval wrap64 g n (next g k true) 21 l' i' with
            | none => rw [e1] at h; cases h
            | some T1 =>
              refine ih (nx g k) l' i' T1 (fun t => by rw [i1]; exact hh _) (fun t => ?_) e1
              rw [i1]
              have := hn (t+1)
              rw [Nat.add_comm t 1, sm_add] at this
              have e2 : Sm g k 1 = dl (fetch g k) := by simp [Sm, it]
              have e3 : it g k 1 = nx g k := rfl
              rw [e2, e3] at this; rw [Nat.add_comm t 1]; omega
          · exact absurd h4 (by decide)

/-- 길이가 같은 양수 두 줄은 입력이 남아 있는 동안 똑같이 움직인다. -/
theorem twin {o s l i f out s1 l1 i1 l' i'} (ho : AddOp o) (hl : l'.length = l.length) (h1 : ∀ v ∈ l, P1 v) (h2 : ∀ v ∈ l', P1 v)
    (hi : i ≠ []) (hi' : i' ≠ []) (e : vexec wrap64 o s l i = .ok f out s1 l1 i1) :
    ∃ out' l1' i1', vexec wrap64 o s l' i' = .ok f out' s1 l1' i1' ∧ l1'.length = l1.length ∧ i1'.length + i.length = i1.length + i'.length := by
  have li : ∀ v v' l l', (l' : List Int).length = (l : List Int).length → (ins s v' l').length = (ins s v l).length := by
    intro v v' l l' h; unfold ins; split <;> simp [h]
  rcases ho with e' | e' | e' | e' | e' | e' | e' | e' | ⟨eA, _⟩
  · subst e'; cases e; exact ⟨_, _, _, rfl, hl, by omega⟩
  · subst e'; cases e
  · subst e'; cases l <;> cases l' <;> simp at hl <;> cases e
    · exact ⟨_, _, _, rfl, rfl, by omega⟩
    · exact ⟨_, _, _, rfl, hl, by omega⟩
  · subst e'; cases l <;> cases l' <;> simp at hl <;> cases e
    · exact ⟨_, _, _, rfl, rfl, by omega⟩
    · exact ⟨_, _, _, rfl, hl, by omega⟩
  · subst e'; rcases l with _ | ⟨a, l⟩ <;> rcases l' with _ | ⟨a', l'⟩ <;> simp at hl
    · cases e; exact ⟨_, _, _, rfl, rfl, by omega⟩
    · have p1 := (h1 a (by simp)).1
      have p2 := (h2 a' (by simp)).1
      have q1 : decide (a ≠ 0) = true := by simp; omega
      have q2 : decide (a' ≠ 0) = true := by simp; omega
      simp only [vexec, q1, VEff.ok.injEq] at e
      obtain ⟨e1, _, e3, e4, e5⟩ := e
      subst e1; subst e3; subst e4; subst e5
      exact ⟨[], l', i', by simp only [vexec, q2], hl, by omega⟩
  · subst e'
    rcases i with _ | ⟨c, i⟩
    · exact absurd rfl hi
    rcases i' with _ | ⟨c', i'⟩
    · exact absurd rfl hi'
    cases e; exact ⟨_, _, _, rfl, li _ _ _ _ hl, by simp; omega⟩
  · subst e'; cases l <;> cases l' <;> simp at hl <;> cases e
    · exact ⟨_, _, _, rfl, rfl, by omega⟩
    · exact ⟨_, _, _, rfl, by simp [hl], by omega⟩
  · subst e'; cases e; exact ⟨_, _, _, rfl, by split <;> simp [hl], by omega⟩
  · have e' : o = .add := by simpa using eA
    subst e'
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rcases l' with _ | ⟨a', _ | ⟨b', l'⟩⟩ <;> simp at hl <;> cases e
    · exact ⟨_, _, _, rfl, rfl, by omega⟩
    · exact ⟨_, _, _, rfl, rfl, by omega⟩
    · exact ⟨_, _, _, rfl, li _ _ _ _ hl, by omega⟩

/-- 읽는 동안의 상태가 지키는 것 -/
structure Posv (g : List (List Char)) (k : Ctl) (s : Nat) (l : List Int) (i : List Char) : Prop where
  pl : ∀ v ∈ l, P1 v
  pi : ∀ c ∈ i, P1 (c.toNat : Int)
  q : QA g k s l i

theorem Posv.step (hok : ∀ k, AddOp (fetch g k)) {k s l i f out s' l' i'} (h : Posv g k s l i) (hi : i ≠ [])
    (e : vexec wrap64 (fetch g k) s l i = .ok f out s' l' i') : Posv g (next g k f) s' l' i' := by
  obtain ⟨h1, h2⟩ := ex_val (Q := P1) (hok k) e h.pl h.pi (fun _ h => absurd h hi) (fun ha a b t hl2 => by
    have hv := h.q.add ha hi a b t hl2
    have ha' := h.pl a (by simp [hl2]); have hb' := h.pl b (by simp [hl2])
    rw [wrap_vb hv]; exact ⟨by have := ha'.1; have := hb'.1; omega, hv⟩)
  exact ⟨h1, h2, h.q.step e⟩

/-- 더 긴 다른 입력도 같은 위치에 같은 큐 길이로 다다른다. -/
theorem same_path (hok : ∀ k, AddOp (fetch g k)) {I J : List Char} (hI : Posv g start 0 [] I) (hJ : Posv g start 0 [] J) (hIJ : I.length ≤ J.length)
    {k s l i} (h : Rch g I k s l i) : i ≠ [] → Posv g k s l i ∧
      ∃ l' i', Rch g J k s l' i' ∧ Posv g k s l' i' ∧ l'.length = l.length ∧ i'.length + I.length = i.length + J.length := by
  induction h with
  | st => intro _; exact ⟨hI, [], J, .st, hJ, rfl, by omega⟩
  | go h hi e ih =>
    intro _
    obtain ⟨p, l', i', r, p', h1, h2⟩ := ih hi
    have hi' : i' ≠ [] := by
      intro e'; subst e'
      have := List.length_pos_iff.2 hi
      simp at h2; omega
    obtain ⟨out', l1', i1', e1, e2, e3⟩ := twin (hok _) h1 p.pl p'.pl hi hi' e
    exact ⟨p.step hok hi e, l1', i1', r.go hi' e1, p'.step hok hi' e1, e2, by omega⟩

/-- 다다른 상태에서 남은 걸음은 처음부터의 걸음보다 많지 않다. -/
theorem rch_run {I k s l i} (h : Rch g I k s l i) {n T} (e : veval wrap64 g n start 0 [] I = some T) :
    ∃ m T', m ≤ n ∧ veval wrap64 g m k s l i = some T' := by
  induction h with
  | st => exact ⟨n, T, Nat.le_refl _, e⟩
  | go _ _ e1 ih =>
    obtain ⟨m, T', h1, h2⟩ := ih
    cases m with
    | zero => simp [veval] at h2
    | succ m =>
      simp only [veval, e1] at h2
      cases e3 : veval wrap64 g m (next g _ _) _ _ _ with
      | none => rw [e3] at h2; cases h2
      | some T3 => exact ⟨m, T3, by omega, e3⟩

theorem len_inp (x : Nat) : (inputText (ba x ++ [1000])).length = 4059 := by
  have h : ba x = bl 225 0 x ++ bl 225 225 (x / 6^225) := bl_app 225 225 0 x
  rw [inp1, h, text_app]
  have h1 : (text (bl 225 0 x)).length = 2250 := len_tA x
  have h2 : (text (bl 225 225 (x / 6^225))).length = 1800 := by
    rw [domB.text_len _ (fun v hv => mB (by omega) (by omega) hv), bl_len]
  simp only [List.length_append, h1, h2]; decide

theorem budget_of (h7 : ∀ k, fetch g k ≠ .pop) {k L} (h : GBody g k L) : Budget g k L := by
  obtain ⟨h1, h2, h3, h4, ⟨t1, a1, b1⟩, ⟨t2, a2, b2⟩, ⟨t3, a3, b3⟩, h5, h6, _⟩ := h
  have := sm_cn g k L
  refine ⟨h1, h2, h3, by omega, cn_pos a1 b1, cn_pos a2 b2, cn_pos a3 b3, h5, ?_⟩
  rw [cs_cn g k L (fun t ht => ⟨(h5 t ht).2, h7 _⟩)] at h6; omega

/-- **(약한 정리) 걸음을 제한한 7자 `다` 풀이의 환원.** 입력을 읽는 동안 넘침이 없다고 하자. N 걸음 안에 끝나는 풀이가 있다면,
  수지를 지키는 순환 하나와 그 위의 한 자리, 큐 길이 j 가 정해져 있어서, 입력 글자가 4059자 이상인 **모든** 입력이
  입력을 남긴 채 그 자리에 큐 길이 j 로 다다르고, 거기서 순환을 돌다가 N 걸음 안에 `ㅊ` 이 0 을 본다. -/
theorem add_exit {N : Nat} (h : SolvesIn N wrap64 src) (h7 : hangulCount src ≤ 7) (hs : Uses src .add) (hq : NoOv src) :
    ∃ K L u j, Budget (rows src) K L ∧ ∀ xs, Valid xs → 4059 ≤ (inputText xs).length →
      ∃ l i, Rch (rows src) (inputText xs) (it (rows src) K u) 21 l i ∧ l.length = j ∧ (∀ v ∈ l, P1 v) ∧ i ≠ [] ∧
        SeesZero (rows src) N (it (rows src) K u) l i := by
  have S := seven_add h.solves h7 hs
  obtain ⟨x, k, l0, i0, hr, hi, K, L, u, hG, hk, hnd⟩ := need_loop h.solves h7 S.ok (card_up S) hq
  have np : ∀ k, fetch (rows src) k ≠ .pop := by
    intro k e
    obtain ⟨o, ho, _, u⟩ := seven_only h.solves h7
    rcases fetch_uses src k with e1 | e1
    · rw [e] at e1; cases e1
    · rw [e] at e1; have := u _ e1; rcases ho with x | x <;> subst x <;> simp at this
  have pos : ∀ xs, Valid xs → Posv (rows src) start 0 [] (inputText xs) := fun xs hv => ⟨by simp, input_pos xs, hq xs hv⟩
  refine ⟨K, L, u, l0.length, budget_of np hG, fun xs hv hlen => ?_⟩
  obtain ⟨_, l, i, r1, r2, r3, r4⟩ := same_path S.ok (pos _ (valid_ba x 1000 (.inl rfl))) (pos xs hv) (by rw [len_inp]; exact hlen) hr hi
  have hi' : i ≠ [] := by
    intro e; subst e
    have := List.length_pos_iff.2 hi
    rw [len_inp] at r4; simp at r4; omega
  subst hk
  refine ⟨l, i, r1, r3, r2.pl, hi', ?_⟩
  obtain ⟨n, out, h1, h2, _⟩ := h xs hv
  rw [eval_view (w := wrap64) S.ok n start (mem0 xs) 0 [] (inputText xs) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩] at h2
  obtain ⟨m, T, h3, h4⟩ := rch_run r1 h2
  refine (must_see S.ok m _ l i T (fun t => ?_) (fun t => by rw [r3]; exact hnd t) h4).mono (Nat.le_trans h3 h1)
  -- 순환에는 멈추는 자리가 없다
  obtain ⟨g1, g2, _, _, _, _, _, g5, _⟩ := hG
  have hper : ∀ n, it (rows src) K n = it (rows src) K (n % L) := by
    intro n
    have e1 : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
    have e2 := it_add (g := rows src) K (L * (n / L)) (n % L)
    rw [← e1, it_per g2] at e2; exact e2
  rw [← it_add, hper]
  exact (g5 _ (Nat.mod_lt _ g1)).1

end Aheui
#print axioms Aheui.add_exit
