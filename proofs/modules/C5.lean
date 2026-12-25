import C4
/-!
  # 같은 흐름도를 구현하는 코드들
  `code23` 의 흐름도(노드 23개, 실제로 쓰이는 갈래 33개)를 구현하는 모든 원시 코드의 모임을 정의한다.
  격자 모양, 글자 배치, 방향, 복제, 길 안내용 ㅇ 은 자유다.
-/
namespace Aheui
open Nd

/-- k 에서 출발해 아무 일도 하지 않는 칸(ㅇ, 한글이 아닌 글자, 빈칸)만 지나 k' 의 명령에 닿는다. -/
inductive Lands (g : List (List Char)) : Ctl → Ctl → Prop
  | here {k} : fetch g k ≠ .nop → Lands g k k
  | pass {k k'} : fetch g k = .nop → Lands g (next g k true) k' → Lands g k k'

/-- `src` 가 흐름도를 구현한다. `R k p` : 제어 상태 k (위치, 방향, 걸음) 가 노드 p 의 역할을 한다. -/
def Implements (src : List Char) (R : Ctl → Nd → Prop) : Prop :=
  (∃ k, Lands (rows src) start k ∧ R k n0) ∧
  ∀ k p, R k p → fetch (rows src) k = ops p ∧
    ∀ f, live p f = true → ∃ k', Lands (rows src) (next (rows src) k f) k' ∧ R k' (nxt p f)

/-- 한 글자가 서로 다른 두 노드의 역할을 겸하지 않는다. -/
def NoShare (R : Ctl → Nd → Prop) : Prop :=
  ∀ k k' p p', R k p → R k' p' → k.r = k'.r → k.c = k'.c → p = p'

theorem lands_eval {g k k'} (h : Lands g k k') : ∃ n, ∀ w j m, eval w g (n + j) k m = eval w g j k' m := by
  induction h with
  | here _ => exact ⟨0, fun w j m => by rw [Nat.zero_add]⟩
  | pass hf _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun w j m => ?_⟩
    rw [show n + 1 + j = (n + j) + 1 from by omega]
    simp only [eval, hf, exec, hn]
    cases eval w g j _ m <;> simp

theorem impl_eval {src R w} (h : Implements src R) {p t out} (hr : Run w p t out) : ∀ k last, R k p →
    ∃ n, eval w (rows src) n k (conc t last) = some out := by
  have key : ∀ {p t f o t' out}, live p f = true → (aop p).run w t = some (f, o, t') →
      (∀ k last, R k (nxt p f) → ∃ n, eval w (rows src) n k (conc t' last) = some out) →
      ∀ k last, R k p → ∃ n, eval w (rows src) n k (conc t last) = some (o ++ out) := by
    intro p t f o t' out hl h1 ih k last hk
    obtain ⟨last', h2⟩ := run_sound h1 last
    obtain ⟨hf, hx⟩ := h.2 k p hk
    obtain ⟨k', hk1, hk2⟩ := hx f hl
    obtain ⟨n, hn⟩ := lands_eval hk1
    obtain ⟨j, hj⟩ := ih k' last' hk2
    refine ⟨n + j + 1, ?_⟩
    rw [aop_op] at h2
    simp only [eval, hf, h2, hn, hj, Option.map]
  induction hr with
  | halt _ =>
    intro k last hk
    refine ⟨1, ?_⟩
    simp only [eval, (h.2 k _ hk).1]; rfl
  | tau hl h1 _ ih => exact key hl h1 ih
  | emit hl h1 _ ih => exact key hl h1 ih

/-- 흐름도를 구현하는 코드는 모두 BOJ 2750 을 푼다. -/
theorem implements_solves {src R w} (hw : Small w) (h : Implements src R) : Solves w src := by
  intro xs hv
  obtain ⟨h1, h2, _, hn⟩ := hv
  obtain ⟨k, hk1, hk2⟩ := h.1
  obtain ⟨n, hn1⟩ := lands_eval hk1
  obtain ⟨j, hj⟩ := impl_eval h (code23_run hw xs h1 h2 hn) k 0 hk2
  exact ⟨n + j, _, by rw [hn1, mem0_conc]; exact hj, Or.inl rfl⟩

/-! ## 실례는 이 모임에 속한다 -/

theorem hop_lands {g d s q'} : ∀ {f q}, hop g d s f q = some q' → fetch g ⟨q'.1, q'.2, d, s⟩ ≠ .nop →
    Lands g ⟨q.1, q.2, d, s⟩ ⟨q'.1, q'.2, d, s⟩ := by
  intro f
  induction f with
  | zero => intro q h; cases h
  | succ f ih =>
    intro q h hq
    unfold hop at h
    split at h
    · injection h with h; subst h; exact .here hq
    · rename_i hc
      have hf : fetch g ⟨q.1, q.2, d, s⟩ = .nop := by simp only [fetch, hc]
      have hx : next g ⟨q.1, q.2, d, s⟩ true
          = ⟨(advance g q.1 q.2 d s).1, (advance g q.1 q.2 d s).2, d, s⟩ := by
        simp only [next, hc]; rfl
      exact .pass hf (by rw [hx]; exact ih h hq)

theorem ops_ne_nop (p : Nd) : ops p ≠ .nop := by cases p <;> decide

theorem grid_lands (p : Nd) (f : Bool) (d : Dir) (s : Nat) : ∃ d' s',
    Lands (rows code23) (next (rows code23) ⟨(pos p).1, (pos p).2, d, s⟩ f)
      ⟨(pos (nxt p f)).1, (pos (nxt p f)).2, d', s'⟩ := by
  have h := node_ok p
  unfold nodeOK at h
  split at h
  · cases h
  · rename_i ch hc
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    split at h2
    · cases h2
    · rename_i d0 s0 ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have ne : ∀ q d s, fetch (rows code23) ⟨(pos q).1, (pos q).2, d, s⟩ ≠ .nop := by
        intro q d s; rw [grid_fetch]; exact ops_ne_nop q
      unfold next
      simp only [hc, turn_of_set ht]
      cases f with
      | true => exact ⟨d0, s0, hop_lands h2.1 (ne _ _ _)⟩
      | false => exact ⟨d0.rev, s0, hop_lands h2.2 (ne _ _ _)⟩

def unpos : Nat × Nat → Nd
  | (0, 0) => n0 | (0, 1) => n1 | (0, 2) => n19 | (0, 3) => n17 | (0, 4) => n16 | (0, 5) => n11 | (0, 6) => n14 | (0, 7) => n2
  | (1, 0) => n5 | (1, 1) => n3 | (1, 2) => n6 | (1, 3) => n20 | (1, 4) => n10 | (1, 5) => n12 | (1, 6) => n9
  | (2, 0) => n7 | (2, 1) => n22 | (2, 2) => n21 | (2, 3) => n18 | (2, 4) => n15 | (2, 5) => n8 | (2, 6) => n13 | (2, 7) => n4
  | _ => n0
theorem unpos_pos (p : Nd) : unpos (pos p) = p := by cases p <;> rfl

def role23 (k : Ctl) (p : Nd) : Prop := (k.r, k.c) = pos p

theorem code23_implements : Implements code23 role23 := by
  refine ⟨⟨start, .here ?_, rfl⟩, ?_⟩
  · rw [start_pos, grid_fetch]; exact ops_ne_nop _
  · intro k p hk
    obtain ⟨r, c, d, s⟩ := k
    have hr : r = (pos p).1 := congrArg Prod.fst hk
    have hc : c = (pos p).2 := congrArg Prod.snd hk
    subst hr; subst hc
    refine ⟨grid_fetch p d s, fun f _ => ?_⟩
    obtain ⟨d', s', h⟩ := grid_lands p f d s
    exact ⟨_, h, rfl⟩

theorem code23_noshare : NoShare role23 := by
  intro k k' p p' h h' e1 e2
  unfold role23 at h h'
  rw [e1, e2, h'] at h
  have := congrArg unpos h
  rw [unpos_pos, unpos_pos] at this
  exact this.symm

/-! ## 종료 코드 0
  rpaheui 의 종료 코드는 끝날 때 현재 저장 공간의 맨 위 값(비었으면 0)이다. -/

/-- 끝났을 때의 출력과 메모리 -/
def evalM (w : Int → Int) (g : List (List Char)) : Nat → Ctl → Mem → Option (List Char × Mem)
  | 0, _, _ => none
  | n+1, k, m =>
    match exec w (fetch g k) m with
    | .halt => some ([], m)
    | .stuck => none
    | .ok fwd out m' => (evalM w g n (next g k fwd) m').map (fun x => (out ++ x.1, x.2))

theorem lands_evalM {g k k'} (h : Lands g k k') : ∃ n, ∀ w j m, evalM w g (n + j) k m = evalM w g j k' m := by
  induction h with
  | here _ => exact ⟨0, fun w j m => by rw [Nat.zero_add]⟩
  | pass hf _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, fun w j m => ?_⟩
    rw [show n + 1 + j = (n + j) + 1 from by omega]
    simp only [evalM, hf, exec, hn]
    cases evalM w g j _ m <;> simp

theorem impl_exit {src R w} (h : Implements src R) {p t out} (hr : Run w p t out) : ∀ k last, R k p →
    ∃ n m', evalM w (rows src) n k (conc t last) = some (out, m') ∧ m'.sto m'.sel = [] := by
  have key : ∀ {p t f o t' out}, live p f = true → (aop p).run w t = some (f, o, t') →
      (∀ k last, R k (nxt p f) → ∃ n m', evalM w (rows src) n k (conc t' last) = some (out, m') ∧ m'.sto m'.sel = []) →
      ∀ k last, R k p → ∃ n m', evalM w (rows src) n k (conc t last) = some (o ++ out, m') ∧ m'.sto m'.sel = [] := by
    intro p t f o t' out hl h1 ih k last hk
    obtain ⟨last', h2⟩ := run_sound h1 last
    obtain ⟨hf, hx⟩ := h.2 k p hk
    obtain ⟨k', hk1, hk2⟩ := hx f hl
    obtain ⟨n, hn⟩ := lands_evalM hk1
    obtain ⟨j, m', hj, he⟩ := ih k' last' hk2
    refine ⟨n + j + 1, m', ?_, he⟩
    rw [aop_op] at h2
    simp only [evalM, hf, h2, hn, hj, Option.map]
  induction hr with
  | @halt t0 he =>
    intro k last hk
    refine ⟨1, conc t0 last, ?_, ?_⟩
    · simp only [evalM, (h.2 k _ hk).1]; rfl
    · rw [conc_sel, conc_sto]; exact he
  | tau hl h1 _ ih => exact key hl h1 ih
  | emit hl h1 _ ih => exact key hl h1 ih

/-- 23자 코드는 정답을 마지막 줄바꿈까지 정확히 출력하고 종료 코드 0 으로 끝난다. -/
theorem code23_exit {w} (hw : Small w) {xs : List Int} (hv : Valid xs) :
    ∃ n m', evalM w (rows code23) n start (mem0 xs) = some (text (sort xs), m') ∧ m'.sto m'.sel = [] := by
  obtain ⟨h1, h2, _, hn⟩ := hv
  rw [mem0_conc]
  exact impl_exit code23_implements (code23_run hw xs h1 h2 hn) start 0 rfl

end Aheui
