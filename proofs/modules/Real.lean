import Grid
import View
/-! # 실제 실행은 `World` 를 따라 움직인다
  `상` 을 지난 뒤에는 큐 하나만 쓴다(`veval … 21`). 칸 위에서 명령을 마치고 떠나면, 다음 칸은 `World.mv` 가 말하는 칸이거나 ㅎ·맣 이다. -/
namespace Aheui
variable {g : List (List Char)} {m : Nat} {w : Int → Int}


/-- 큐와 입력이 무엇이든, k 에서 끝까지 가는 실행은 그대로 k' 를 지난다 -/
def To (w : Int → Int) (g : List (List Char)) (k k' : Ctl) : Prop :=
  ∀ n l i T, veval w g n k 21 l i = some T → ∃ n', n' ≤ n ∧ veval w g n' k' 21 l i = some T

theorem To.rfl' {k} : To w g k k := fun n _ _ _ h => ⟨n, Nat.le_refl _, h⟩
theorem To.trans {k k' k''} (h : To w g k k') (h' : To w g k' k'') : To w g k k'' := fun n l i T e => by
  obtain ⟨a, a1, a2⟩ := h n l i T e
  obtain ⟨b, b1, b2⟩ := h' a l i T a2
  exact ⟨b, Nat.le_trans b1 a1, b2⟩
theorem to_step {k} (h : ∀ l i, vexec w (fetch g k) 21 l i = .ok true [] 21 l i) : To w g k (next g k true) := fun n l i T e => by
  cases n with
  | zero => cases e
  | succ n =>
    simp only [veval, h] at e
    cases e2 : veval w g n (next g k true) 21 l i with
    | none => rw [e2] at e; cases e
    | some T' => rw [e2] at e; exact ⟨n, Nat.le_succ n, by rw [e2]; exact e⟩
theorem land_to {k k'} (h : Land g k k') : To w g k k' := by
  induction h with
  | here _ => exact .rfl'
  | more hb _ ih => exact (to_step fun l i => by rw [blank_fetch hb]; rfl).trans ih

/-- 끝까지 가는 실행은 빈칸을 지나 글자에 닿는다 -/
theorem veval_land {s l i} : ∀ {n k T}, veval w g n k s l i = some T → ∃ k', Land g k k' := by
  intro n; induction n with
  | zero => intro k T h; cases h
  | succ n ih =>
    intro k T h
    by_cases hb : Blank g k
    · have h2 := h
      simp only [veval, blank_fetch hb, vexec] at h2
      cases e : veval w g n (next g k true) s l i with
      | none => rw [e] at h2; cases h2
      | some T' => obtain ⟨k', h⟩ := ih e; exact ⟨k', .more hb h⟩
    · exact ⟨k, .here hb⟩

theorem land_hg {k k'} (h : Land g k k') : Hg g k'.r k'.c := by
  induction h with
  | here h => exact Classical.not_not.1 h
  | more _ _ ih => exact ih

theorem hop_mono {S : Shape} {con b : Bool} {r} : ∀ {n d x}, S.hop con b n d x = some r → S.hop con b (n+1) d x = some r := by
  intro n; induction n with
  | zero => intro d x h; cases h
  | succ n ih =>
    intro d x h
    unfold Shape.hop at h ⊢
    cases e : S.nxt d x with
    | none => rw [e] at h; cases h
    | some t =>
      rw [e] at h
      simp only at h ⊢
      cases c : con && Nat.beq t 4 with
      | true => rw [c, cond_true] at h; rw [cond_true]; exact ih h
      | false => rw [c, cond_false] at h; rw [cond_false]; exact h
theorem hop_le {S : Shape} {con b : Bool} {r n d x} (k) (h : S.hop con b n d x = some r) : S.hop con b (n+k) d x = some r := by
  induction k with
  | zero => exact h
  | succ k ih => exact hop_mono ih

/-- 멈추거나, 큐의 맨 앞을 찍는다 -/
def Ev (l : List Int) (T : List Char) : Prop := T = [] ∨ ∃ a t T', l = a :: t ∧ T = chr a :: T'

theorem name_op {ch r c x} (h : cellAt g r c = some ch) (hn : nameAt g r c = some x) : nameOf (opOf ch) = some x := by
  unfold nameAt at hn; rw [h] at hn; exact hn

theorem nameOf_op {o x} (h : nameOf o = some x) : (x = 0 ∧ o = .br) ∨ (x = 1 ∧ o = .readChr) ∨ (x = 2 ∧ o = .sub) ∨ (x = 3 ∧ o = .dup) ∨ (x = 4 ∧ o = .sel 21) := by
  unfold nameOf at h
  split at h <;> cases h <;> simp

/-- 실제 자리 k 가 배치 위의 자리 p 이다 -/
def Grid.At (G : Grid g m) : Pos → Ctl → Prop
  | .firm c, k => c < 5 ∧ m.testBit c = true ∧ k.r = G.r c ∧ k.c = G.c c
  | .on e x δ, k => Used m e ∧ x < 5 ∧ m.testBit x = false ∧ k.r = G.r x ∧ k.c = G.c x ∧ (G.trip e).On δ k

theorem Grid.named (G : Grid g m) {k : Ctl} {x} (h : nameAt g k.r k.c = some x) : x < 5 ∧ k.r = G.r x ∧ k.c = G.c x :=
  ⟨name_lt h, G.lone _ _ _ _ x h (G.name x (name_lt h))⟩

/-- k 에서 빈 큐가 아닌 채로 끝까지 가는 실행은 모두 멈추거나 큐의 맨 앞을 찍는다 -/
def Stops (w : Int → Int) (g : List (List Char)) (k : Ctl) : Prop := ∀ n l i T, l ≠ [] → veval w g n k 21 l i = some T → Ev l T
theorem Stops.back {k k'} (h : To w g k k') (hs : Stops w g k') : Stops w g k := fun n l i T hl e => by
  obtain ⟨n', _, e'⟩ := h n l i T e
  exact hs n' l i T hl e'

theorem halt_stops {k} (h : fetch g k = .halt) : Stops w g k := fun n l i T _ e => by
  cases n with
  | zero => cases e
  | succ n => unfold veval at e; rw [h] at e; exact .inl (Option.some.inj e).symm
theorem print_stops {k} (h : fetch g k = .printChr) : Stops w g k := fun n l i T hl e => by
  cases n with
  | zero => cases e
  | succ n =>
    unfold veval at e; rw [h] at e
    cases l with
    | nil => exact absurd rfl hl
    | cons a t =>
      right
      have e : (veval w g n (next g k true) 21 t i).map ([chr a] ++ ·) = some T := e
      cases e2 : veval w g n (next g k true) 21 t i with
      | none => rw [e2] at e; cases e
      | some T' => rw [e2] at e; exact ⟨a, t, T', rfl, (Option.some.inj e).symm⟩

/-- 글자 x 를 d 쪽으로 떠나 k' 에 닿은 뒤: 지나가는 상 을 건너뛰고 다음 칸에 닿거나 끝난다 -/
theorem Grid.chase (G : Grid g m) {e} (he : Used m e) {l : List Int} {i} : ∀ N n k' x d T, n ≤ N → Hg g k'.r k'.c →
    (∀ y, nameAt g k'.r k'.c = some y → ((G.trip e).shape g).nxt d x = some y ∧ (G.trip e).On d k') → veval w g n k' 21 l i = some T →
    Stops w g k' ∨ ∃ y δ k2, ((G.trip e).shape g).hop (!m.testBit 4) (G.world.b e 4) (N+1) d x = some (y, δ) ∧ nameAt g k2.r k2.c = some y ∧
      (G.trip e).On δ k2 ∧ To w g k' k2 := by
  intro N; induction N with
  | zero =>
    intro n k' x d T hn _ _ h
    rw [Nat.le_zero.1 hn] at h; cases h
  | succ N ih =>
    intro n k' x d T hn hh hr h
    obtain ⟨ch, hch, hhan⟩ := hh
    cases hnm : nameAt g k'.r k'.c with
    | none =>
      left
      have hf : fetch g k' = opOf ch := by unfold fetch; rw [hch]
      rcases G.rest _ _ _ hch hhan hnm with e | e
      · exact halt_stops (hf.trans e)
      · exact print_stops (hf.trans e)
    | some y =>
      obtain ⟨h1, h2⟩ := hr y hnm
      cases hc : (!m.testBit 4) && Nat.beq y 4 with
      | false =>
        right
        refine ⟨y, d, k', ?_, hnm, h2, .rfl'⟩
        unfold Shape.hop; rw [h1]; simp only; rw [hc, cond_false]
      | true =>
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hy : y = 4 := Nat.eq_of_beq_eq_true hc.2
        subst hy
        have hf : fetch g k' = .sel 21 := by
          unfold fetch; rw [hch]
          have := nameOf_op (name_op hch hnm); simpa using this
        have ht : To w g k' (next g k' true) := to_step fun l i => by rw [hf]; rfl
        cases n with
        | zero => cases h
        | succ n =>
          have h' : ∃ T, veval w g n (next g k' true) 21 l i = some T := by
            unfold veval at h
            rw [hf] at h
            have h : (veval w g n (next g k' true) 21 l i).map ([] ++ ·) = some T := h
            cases e2 : veval w g n (next g k' true) 21 l i with
            | none => rw [e2] at h; cases h
            | some T' => exact ⟨T', rfl⟩
          obtain ⟨T', h'⟩ := h'
          obtain ⟨k1, a2⟩ := veval_land h'
          obtain ⟨n1, a1, a3⟩ := land_to (w := w) a2 _ _ _ _ h'
          have hcell := G.cell 4 (by decide)
          obtain ⟨_, r1, r2⟩ := G.named hnm
          have hch' : cellAt g k'.r k'.c = some (G.ch 4) := by rw [r1, r2]; exact hcell
          have L := ih n1 k1 4 (d ^^ G.world.b e 4) T' (by omega) (land_hg a2) (fun y hy => by
              have := trip_step G.lone (G.step he) h2 hch' (G.slide 4 (by decide) hc.1) a2 hnm hy
              rw [Bool.not_true, Bool.xor_false] at this; exact this) a3
          rcases L with h4 | ⟨y, δ, k2, b2, b3, b4, b5⟩
          · exact .inl (h4.back (ht.trans (land_to a2)))
          · right
            refine ⟨y, δ, k2, ?_, b3, b4, (ht.trans (land_to a2)).trans b5⟩
            unfold Shape.hop; rw [h1]; simp only
            rw [hc.1] at b2 ⊢; exact b2

/-- **실제 실행은 `World.mv` 를 따라간다.** 명령을 마치고 f 쪽으로 떠난 실행이 끝까지 간다면, 다음 칸으로 가거나 그 전에 멈추거나 큐의 맨 앞을 찍는다.
어느 쪽인지, 어느 자리로 가는지는 큐와 입력에 상관없다. -/
theorem Grid.follow (G : Grid g m) {p k f l i n T} (hp : G.At p k) (h : veval w g n (next g k f) 21 l i = some T) :
    Stops w g (next g k f) ∨ ∃ p' k', G.world.mv m f p = some p' ∧ G.At p' k' ∧ To w g (next g k f) k' := by
  obtain ⟨k1, a2⟩ := veval_land h
  obtain ⟨n1, a1, a3⟩ := land_to (w := w) a2 _ _ _ _ h
  have fin : ∀ {e x d}, Used m e → (∀ y, nameAt g k1.r k1.c = some y → ((G.trip e).shape g).nxt d x = some y ∧ (G.trip e).On d k1) →
      arr m e (((G.trip e).shape g).mv (!m.testBit 4) (G.world.b e 4) d x) = G.world.mv m f p →
      Stops w g (next g k f) ∨ ∃ p' k', G.world.mv m f p = some p' ∧ G.At p' k' ∧ To w g (next g k f) k' := by
    intro e x d he hr hmv
    rcases G.chase he n1 n1 k1 x d T (Nat.le_refl _) (land_hg a2) hr a3 with h4 | ⟨y, δ, k2, b2, b3, b4, b5⟩
    · exact .inl (h4.back (land_to a2))
    · right
      rw [hop_mv b2] at hmv
      obtain ⟨c1, c2, c3⟩ := G.named b3
      refine ⟨_, k2, hmv.symm, ?_, (land_to a2).trans b5⟩
      cases hy : m.testBit y with
      | true => exact ⟨c1, hy, c2, c3⟩
      | false => exact ⟨he, c1, hy, c2, c3, b4⟩
  cases p with
  | firm c =>
    obtain ⟨hc, hm, r1, r2⟩ := hp
    have hU := used_firm hc hm
    refine fin (e := c) (x := c) (d := f) hU (fun y hy => ?_) rfl
    have := trip_start G.lone (k := k) (by rw [r1, r2]; exact G.cell c hc) (G.firm c hc hm) a2 (by rw [r1, r2]; exact G.name c hc) hy
    have et : G.trip c = tripOf k (G.d c) (G.s c) := by
      rw [G.trip_lt hc]; unfold tripOf; simp only [r1, r2]
    rw [et]; exact this
  | on e x δ =>
    obtain ⟨hU, hx, hm, r1, r2, hO⟩ := hp
    refine fin (e := e) (x := x) (d := δ ^^ (G.world.b e x ^^ !f)) hU (fun y hy => ?_) rfl
    exact trip_step G.lone (G.step hU) hO (by rw [r1, r2]; exact G.cell x hx) (G.slide x hx hm) a2 (by rw [r1, r2]; exact G.name x hx) hy

end Aheui
#print axioms Aheui.Grid.follow
