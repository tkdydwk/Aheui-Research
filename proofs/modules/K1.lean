import Lower
import C3
/-!
  # 결정 나무를 아희 코드로 옮기기
  유한한 결정 나무(직선 명령 + ㅊ 분기)는 언제나 아희 격자로 배치할 수 있다.
-/
namespace Aheui

inductive Tree where
  | halt : Tree
  | op (o : Op) (t : Tree) : Tree
  | br (t1 t0 : Tree) : Tree

/-- 나무의 실행. 명령이 실패하면(원소 부족) 다루지 않는다. -/
def Tree.run (w : Int → Int) : Tree → Mem → Option (List Char)
  | .halt, _ => some []
  | .op o t, m =>
    match exec w o m with
    | .ok true out m' => (t.run w m').map (out ++ ·)
    | _ => none
  | .br t1 t0, m =>
    match exec w .br m with
    | .ok true out m' => (t1.run w m').map (out ++ ·)
    | .ok false out m' => (t0.run w m').map (out ++ ·)
    | _ => none

/-- 명령 o 를 하고 아래로 한 칸 가는 글자 -/
def chOf : Op → Char
  | .dup => '뿌' | .sub => '투' | .cmp => '주' | .readNum => '붕' | .readChr => '붛'
  | .printNum => '뭉' | .printChr => '뭏' | _ => '우'

def simpleOps : List Op := [.dup, .sub, .cmp, .readNum, .readChr, .printNum, .printChr]

theorem chOf_ok {o : Op} (h : o ∈ simpleOps) :
    opOf (chOf o) = o ∧ turn (chOf o) .down 1 = (.down, 1) := by
  simp only [simpleOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with e | e | e | e | e | e | e <;> subst e <;> decide +kernel

structure Blk where
  h : Nat
  w : Nat
  e : Nat
  f : Nat → Nat → Char

/-- 나무의 배치. 위에서 e 열로 내려와 들어온다. ㅊ 의 오른쪽에 `t1`(≠0), 왼쪽에 `t0`(=0). -/
def lay : Tree → Blk
  | .halt => ⟨1, 1, 0, fun _ _ => '하'⟩
  | .op o t => ⟨(lay t).h + 1, (lay t).w, (lay t).e,
      fun r c => match r with
        | 0 => if c = (lay t).e then chOf o else ' '
        | r+1 => (lay t).f r c⟩
  | .br t1 t0 => ⟨(lay t0).h + (lay t1).h + 1, (lay t0).w + 1 + (lay t1).w, (lay t0).w,
      fun r c => match r with
        | 0 => if c = (lay t0).w then '차'
               else if c = (lay t0).e ∨ c = (lay t0).w + 1 + (lay t1).e then '우' else ' '
        | r+1 => if c < (lay t0).w then (if r < (lay t0).h then (lay t0).f r c else ' ')
                 else if c = (lay t0).w then ' '
                 else (if r < (lay t1).h then (lay t1).f r (c - ((lay t0).w + 1)) else ' ')⟩

theorem lay_e (t : Tree) : (lay t).e < (lay t).w ∧ 0 < (lay t).h := by
  induction t with
  | halt => simp [lay]
  | op o t ih => simp only [lay]; exact ⟨ih.1, by omega⟩
  | br t1 t0 h1 h0 => simp only [lay]; omega

/-- 격자 g 의 (r0, c0) 자리에 블록 b 가 놓여 있다. -/
def Emb (g : List (List Char)) (r0 c0 : Nat) (b : Blk) : Prop :=
  ∀ r c, r < b.h → c < b.w → cellAt g (r0 + r) (c0 + c) = some (b.f r c)

/-! ## 격자 위의 이동 -/

theorem cell_row {g : List (List Char)} {r c ch} (h : cellAt g r c = some ch) :
    r < g.length ∧ ∃ l, l ∈ g ∧ c < l.length := by
  unfold cellAt at h
  cases hg : g[r]? with
  | none => rw [hg] at h; cases h
  | some l =>
    rw [hg] at h
    have h' : l[c]? = some ch := h
    exact ⟨(List.getElem?_eq_some_iff.1 hg).1, l, List.mem_of_getElem? hg, (List.getElem?_eq_some_iff.1 h').1⟩

theorem foldl_max (g : List (List Char)) : ∀ a, a ≤ g.foldl (fun m l => max m l.length) a ∧
    ∀ l ∈ g, l.length ≤ g.foldl (fun m l => max m l.length) a := by
  induction g with
  | nil => intro a; exact ⟨Nat.le_refl _, fun l h => by cases h⟩
  | cons x g ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (max a x.length)
    simp only [List.foldl_cons]
    refine ⟨by omega, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with e | hl
    · subst e; omega
    · exact h2 l hl

theorem adv_down {g : List (List Char)} {r c ch} (h : cellAt g (r+1) c = some ch) :
    advance g r c .down 1 = (r+1, c) := by
  have := (cell_row h).1
  simp only [advance]
  rw [if_neg (by omega)]

theorem adv_right {g : List (List Char)} {r c ch} (h : cellAt g r (c+1) = some ch) :
    advance g r c .right 1 = (r, c+1) := by
  obtain ⟨_, l, hl, hc⟩ := cell_row h
  have := (foldl_max g 0).2 l hl
  simp only [advance]
  rw [if_neg (by omega)]

theorem adv_left {g : List (List Char)} {r c} : advance g r (c+1) .left 1 = (r, c) := by
  simp only [advance]
  rw [if_neg (by omega)]; rfl

theorem eval_step {w g r c ch d s f out m m' d' s' r' c'} (n : Nat)
    (h : cellAt g r c = some ch) (he : exec w (opOf ch) m = .ok f out m')
    (ht : turn ch d s = (d', s')) (ha : advance g r c (if f then d' else d'.rev) s' = (r', c')) :
    eval w g (n+1) ⟨r, c, d, s⟩ m = (eval w g n ⟨r', c', if f then d' else d'.rev, s'⟩ m').map (out ++ ·) := by
  have hf : fetch g ⟨r, c, d, s⟩ = opOf ch := by simp only [fetch, h]
  have hn : next g ⟨r, c, d, s⟩ f = ⟨r', c', if f then d' else d'.rev, s'⟩ := by
    simp only [next, h, ht, ha]
  simp only [eval, hf, he, hn]

theorem map_nil (x : Option (List Char)) : x.map (([] : List Char) ++ ·) = x := by
  cases x <;> simp

theorem eval_nop {w g r c ch d s d' s' r' c'} (n : Nat) (m : Mem)
    (h : cellAt g r c = some ch) (ho : opOf ch = .nop)
    (ht : turn ch d s = (d', s')) (ha : advance g r c d' s' = (r', c')) :
    eval w g (n+1) ⟨r, c, d, s⟩ m = eval w g n ⟨r', c', d', s'⟩ m := by
  rw [eval_step (f := true) (out := []) (m' := m) n h (by rw [ho]; rfl) ht ha, map_nil]
  rfl

theorem blank_op : opOf ' ' = .nop := by decide +kernel
theorem blank_turn (d s) : turn ' ' d s = (d, s) := by
  unfold turn; rw [if_neg (by decide +kernel)]
theorem u_op : opOf '우' = .nop := by decide +kernel
theorem u_turn (d s) : turn '우' d s = (.down, 1) := by
  unfold turn; rw [if_pos (by decide +kernel), show ('우'.toNat - 0xAC00) / 28 % 21 = 13 from by decide +kernel]; rfl
theorem h_op : opOf '하' = .halt := by decide +kernel

theorem walk_right {w g r m} : ∀ (k c : Nat) (ch : Char),
    (∀ i, i < k → cellAt g r (c + i) = some ' ') → cellAt g r (c + k) = some ch →
    ∃ n, ∀ j, eval w g (n + j) ⟨r, c, .right, 1⟩ m = eval w g j ⟨r, c + k, .right, 1⟩ m := by
  intro k
  induction k with
  | zero => intro c ch _ _; exact ⟨0, fun j => by rw [Nat.zero_add]; rfl⟩
  | succ k ih =>
    intro c ch h1 h2
    obtain ⟨n, hn⟩ := ih (c+1) ch (fun i hi => by
      have := h1 (i+1) (by omega); rwa [show c + (i+1) = c + 1 + i from by omega] at this)
      (by rwa [show c + (k+1) = c + 1 + k from by omega] at h2)
    refine ⟨n+1, fun j => ?_⟩
    have h0 : cellAt g r c = some ' ' := h1 0 (by omega)
    have hx : ∃ ch', cellAt g r (c+1) = some ch' := by
      cases k with
      | zero => exact ⟨ch, h2⟩
      | succ k => exact ⟨' ', h1 1 (by omega)⟩
    obtain ⟨ch', hx⟩ := hx
    rw [show n + 1 + j = (n + j) + 1 from by omega,
        eval_nop (n+j) m h0 blank_op (blank_turn _ _) (adv_right hx), hn j,
        show c + 1 + k = c + (k+1) from by omega]

theorem walk_left {w g r m} : ∀ (k c : Nat),
    (∀ i, i < k → cellAt g r (c + 1 + i) = some ' ') →
    ∃ n, ∀ j, eval w g (n + j) ⟨r, c + k, .left, 1⟩ m = eval w g j ⟨r, c, .left, 1⟩ m := by
  intro k
  induction k with
  | zero => intro c _; exact ⟨0, fun j => by rw [Nat.zero_add]; rfl⟩
  | succ k ih =>
    intro c h1
    obtain ⟨n, hn⟩ := ih c (fun i hi => h1 i (by omega))
    refine ⟨n+1, fun j => ?_⟩
    have h0 := h1 k (by omega)
    rw [show n + 1 + j = (n + j) + 1 from by omega, show c + (k+1) = c + 1 + k from by omega,
        eval_nop (n+j) m h0 blank_op (blank_turn _ _) (r' := r) (c' := c + k)
          (by rw [show c + 1 + k = (c + k) + 1 from by omega]; exact adv_left), hn j]

/-! ## 배치의 정당성 -/

def Tree.Simple : Tree → Prop
  | .halt => True
  | .op o t => o ∈ simpleOps ∧ t.Simple
  | .br t1 t0 => t1.Simple ∧ t0.Simple

theorem lay_run {w} : ∀ (T : Tree), T.Simple → ∀ m out, T.run w m = some out →
    ∀ g r0 c0, Emb g r0 c0 (lay T) → ∃ n, eval w g n ⟨r0, c0 + (lay T).e, .down, 1⟩ m = some out := by
  intro T
  induction T with
  | halt =>
    intro _ m out h g r0 c0 hE
    have h0 := hE 0 0 (by simp [lay]) (by simp [lay])
    simp only [Tree.run, Option.some.injEq] at h
    subst h
    refine ⟨1, ?_⟩
    have hf : fetch g ⟨r0, c0 + (lay .halt).e, .down, 1⟩ = .halt := by
      have h0' : cellAt g r0 (c0 + (lay .halt).e) = some '하' := h0
      simp only [fetch, h0', h_op]
    simp only [eval, hf, exec]
  | op o t ih =>
    intro hS m out h g r0 c0 hE
    obtain ⟨hl, hh⟩ := lay_e t
    have h0 : cellAt g r0 (c0 + (lay t).e) = some (chOf o) := by
      have := hE 0 (lay t).e (by simp only [lay]; omega) (by simp only [lay]; exact hl)
      simpa [lay] using this
    have hE' : Emb g (r0+1) c0 (lay t) := by
      intro r c hr hc
      have := hE (r+1) c (by simp only [lay]; omega) (by simp only [lay]; exact hc)
      rwa [show r0 + (r+1) = r0 + 1 + r from by omega] at this
    have h1 := hE' 0 (lay t).e hh hl
    simp only [Tree.run] at h
    split at h
    · rename_i out1 m1 he
      cases hr : t.run w m1 with
      | none => rw [hr] at h; cases h
      | some out2 =>
        rw [hr] at h
        obtain ⟨n, hn⟩ := ih hS.2 m1 out2 hr g (r0+1) c0 hE'
        refine ⟨n+1, ?_⟩
        have ho := chOf_ok hS.1
        show eval w g (n+1) ⟨r0, c0 + (lay t).e, .down, 1⟩ m = _
        rw [eval_step (f := true) n h0 (by rw [ho.1]; exact he) ho.2 (r' := r0+1) (c' := c0 + (lay t).e) (adv_down h1)]
        show Option.map _ (eval w g n ⟨r0+1, c0 + (lay t).e, .down, 1⟩ m1) = _
        rw [hn]; exact h
    · cases h
  | br t1 t0 ih1 ih0 =>
    intro hS m out h g r0 c0 hE
    obtain ⟨a1, a2⟩ := lay_e t0
    obtain ⟨b1, b2⟩ := lay_e t1
    generalize ha : lay t0 = a at *
    generalize hb : lay t1 = b at *
    have hE : ∀ r c, r < a.h + b.h + 1 → c < a.w + 1 + b.w → cellAt g (r0 + r) (c0 + c)
        = some ((lay (.br t1 t0)).f r c) := by
      intro r c h1 h2; exact hE r c (by simp only [lay, ha, hb]; exact h1) (by simp only [lay, ha, hb]; exact h2)
    have hcha : cellAt g r0 (c0 + a.w) = some '차' := by
      have := hE 0 a.w (by omega) (by omega); simpa [lay, ha] using this
    have hrow : ∀ c, c < a.w + 1 + b.w → c ≠ a.w → cellAt g r0 (c0 + c)
        = some (if c = a.e ∨ c = a.w + 1 + b.e then '우' else ' ') := by
      intro c h1 h2; have := hE 0 c (by omega) h1; simpa [lay, ha, hb, h2] using this
    have hE0 : Emb g (r0+1) c0 a := by
      intro r c h1 h2
      have := hE (r+1) c (by omega) (by omega)
      rw [show r0 + (r+1) = r0 + 1 + r from by omega] at this
      rw [this]; simp only [lay, ha, hb, if_pos h2, if_pos h1]
    have hE1 : Emb g (r0+1) (c0 + (a.w + 1)) b := by
      intro r c h1 h2
      have := hE (r+1) (a.w + 1 + c) (by omega) (by omega)
      rw [show r0 + (r+1) = r0 + 1 + r from by omega, show c0 + (a.w + 1 + c) = c0 + (a.w + 1) + c from by omega] at this
      rw [this]
      simp only [lay, ha, hb]
      rw [if_neg (by omega), if_neg (by omega), if_pos h1, show a.w + 1 + c - (a.w + 1) = c from by omega]
    have tcha : turn '차' .down 1 = (.right, 1) := by decide +kernel
    have ocha : opOf '차' = .br := by decide +kernel
    simp only [Tree.run] at h
    split at h
    · -- 0 이 아니면 오른쪽
      rename_i out1 m1 he
      cases hr : t1.run w m1 with
      | none => rw [hr] at h; cases h
      | some out2 =>
        rw [hr] at h
        obtain ⟨n, hn⟩ := ih1 hS.1 m1 out2 hr g (r0+1) (c0 + (a.w+1)) hE1
        have hU : cellAt g r0 (c0 + (a.w + 1) + b.e) = some '우' := by
          have := hrow (a.w + 1 + b.e) (by omega) (by omega)
          rw [show c0 + (a.w + 1) + b.e = c0 + (a.w + 1 + b.e) from by omega, this]; simp
        have hB : ∀ i, i < b.e → ∃ x, cellAt g r0 (c0 + (a.w + 1) + i) = some x ∧ x = ' ' := by
          intro i hi
          have := hrow (a.w + 1 + i) (by omega) (by omega)
          rw [show c0 + (a.w + 1) + i = c0 + (a.w + 1 + i) from by omega, this]
          exact ⟨_, rfl, by rw [if_neg (by omega)]⟩
        obtain ⟨k, hk⟩ := walk_right (w := w) (m := m1) b.e (c0 + (a.w+1)) '우'
          (fun i hi => by obtain ⟨x, h1, h2⟩ := hB i hi; rw [h1, h2]) hU
        have hfirst : ∃ x, cellAt g r0 (c0 + a.w + 1) = some x := by
          rw [show c0 + a.w + 1 = c0 + (a.w + 1) from by omega]
          exact ⟨_, hrow (a.w + 1) (by omega) (by omega)⟩
        obtain ⟨x, hx⟩ := hfirst
        have hdn := hE1 0 b.e b2 b1
        refine ⟨(k + (n+1)) + 1, ?_⟩
        show eval w g _ ⟨r0, c0 + (lay (.br t1 t0)).e, .down, 1⟩ m = _
        have ee : (lay (.br t1 t0)).e = a.w := by simp only [lay, ha]
        rw [ee, eval_step (f := true) (k + (n+1)) hcha (by rw [ocha]; exact he) tcha (r' := r0) (c' := c0 + a.w + 1) (adv_right hx)]
        show Option.map _ (eval w g (k + (n+1)) ⟨r0, c0 + a.w + 1, .right, 1⟩ m1) = _
        rw [show c0 + a.w + 1 = c0 + (a.w + 1) from by omega, hk (n+1),
            eval_nop n m1 hU u_op (u_turn _ _) (r' := r0+1) (c' := c0 + (a.w+1) + b.e) (adv_down hdn), hn]
        exact h
    · rename_i out1 m1 he
      cases hr : t0.run w m1 with
      | none => rw [hr] at h; cases h
      | some out2 =>
        rw [hr] at h
        obtain ⟨n, hn⟩ := ih0 hS.2 m1 out2 hr g (r0+1) c0 hE0
        have hU : cellAt g r0 (c0 + a.e) = some '우' := by
          have := hrow a.e (by omega) (by omega); rw [this]; simp
        obtain ⟨k, hk⟩ := walk_left (w := w) (g := g) (r := r0) (m := m1) (a.w - 1 - a.e) (c0 + a.e) (by
          intro i hi
          have := hrow (a.e + 1 + i) (by omega) (by omega)
          rw [show c0 + a.e + 1 + i = c0 + (a.e + 1 + i) from by omega, this, if_neg (by omega)])
        have hdn := hE0 0 a.e a2 a1
        refine ⟨(k + (n+1)) + 1, ?_⟩
        show eval w g _ ⟨r0, c0 + (lay (.br t1 t0)).e, .down, 1⟩ m = _
        have ee : (lay (.br t1 t0)).e = a.w := by simp only [lay, ha]
        rw [ee, eval_step (f := false) (k + (n+1)) hcha (by rw [ocha]; exact he) tcha (r' := r0) (c' := c0 + (a.w - 1))
          (by rw [show c0 + a.w = c0 + (a.w - 1) + 1 from by omega]; exact adv_left)]
        show Option.map _ (eval w g (k + (n+1)) ⟨r0, c0 + (a.w - 1), .left, 1⟩ m1) = _
        rw [show c0 + (a.w - 1) = c0 + a.e + (a.w - 1 - a.e) from by omega, hk (n+1),
            eval_nop n m1 hU u_op (u_turn _ _) (r' := r0+1) (c' := c0 + a.e) (adv_down hdn), hn]
        exact h
    · cases h

end Aheui
