import Value
import Blocked
/-! # 여러 입력을 나란히 돌리기
  자유 숫자마다 값이 둘(`lo i` 와 `lo i + 2`)인 입력을 모두 모은 것이 `Fam` 이다. 어느 입력이든 실행은 같은 자리를 지나고, 큐의 값만 다르다.
  그러므로 숫자를 하나 잃으면 두 입력이 같은 상태가 되어 같은 것을 출력한다. -/
namespace Aheui

/-- 자유 숫자의 값: 저마다 둘 가운데 하나 -/
def On (lo x : Nat → Int) : Prop := ∀ i, x i = lo i ∨ x i = lo i + 2

/-- r0 번째 글자부터 남은 입력들. `I x i` 는 i 번째부터의 입력이고 `Good x T` 는 T 가 그 입력의 옳은 출력이라는 뜻이다. e 는 첫 출력의 문자 코드이다. -/
structure Fam (r0 : Nat) where
  small : r0 ≤ 4
  lo : Nat → Int
  hlo : ∀ i, lo i = 49 ∨ lo i = 53
  e : Int
  odd : e % 2 = 1
  I : (Nat → Int) → Nat → List Char
  Good : (Nat → Int) → List Char → Prop
  read : ∀ x, On lo x → ∀ i, r0 ≤ i → i ≤ 20 → ∃ c, I x i = c :: I x (i+1) ∧ (c.toNat : Int) = (rdD i).val x
  tail : ∀ x x', On lo x → On lo x' → ∀ i, r0 ≤ i → i ≤ 21 → (∀ j, i ≤ j → x j = x' j) → I x i = I x' i
  first : ∀ x T, On lo x → Good x T → ∃ c r, T = c :: r ∧ ∀ v, chr v = c → v = e
  det : ∀ x x' T, On lo x → On lo x' → Good x T → Good x' T → ∀ i, Free i → r0 ≤ i → i ≤ 20 → x i = x' i

variable {g : List (List Char)} {m r0 : Nat} {F : Fam r0} {N : (Nat → Int) → Nat}

theorem On.odd (hx : On F.lo x) (i) : x i % 2 = 1 := by have := F.hlo i; have := hx i; omega
theorem on_lo : On F.lo F.lo := fun _ => .inl rfl
theorem ne_of {i j : Nat} {L : List Nat} (hi : i ∉ L) (hj : j ∈ L) : j ≠ i := fun e => hi (e ▸ hj)
/-- i 번째만 v 로 -/
def upd (x : Nat → Int) (i : Nat) (v : Int) : Nat → Int := fun j => if j = i then v else x j
theorem upd_at (x i v) : upd x i v i = v := if_pos rfl
theorem upd_ne {x i v j} (h : j ≠ i) : upd x i v j = x j := if_neg h
theorem On.upd {lo x} (hx : On lo x) {i v} (hv : v = lo i ∨ v = lo i + 2) : On lo (upd x i v) := fun j => by
  by_cases h : j = i
  · subst h; rw [upd_at]; exact hv
  · rw [upd_ne h]; exact hx j

/-- 모든 입력에서, k 에서 큐 D 로 남은 입력을 받아 끝까지 가고 옳은 것을 출력한다 -/
def Run (g : List (List Char)) (F : Fam r0) (N : (Nat → Int) → Nat) (k : Ctl) (D : List Dat) (rd : Nat) : Prop :=
  ∀ x, On F.lo x → ∃ n T, n ≤ N x ∧ veval wrap64 g n k 21 (D.map (Dat.val x)) (F.I x rd) = some T ∧ F.Good x T

theorem Run.to {k k' D rd} (h : Run g F N k D rd) (ht : To wrap64 g k k') : Run g F N k' D rd := fun x hx => by
  obtain ⟨n, T, h1, h2, h3⟩ := h x hx
  obtain ⟨n', h4, h5⟩ := ht _ _ _ _ h2
  exact ⟨n', T, Nat.le_trans h4 h1, h5, h3⟩

theorem vstep' {n k s l i T f s' l' i'} (h : veval wrap64 g n k s l i = some T) (e : vexec wrap64 (fetch g k) s l i = .ok f [] s' l' i') :
    ∃ m, m + 1 ≤ n ∧ veval wrap64 g m (next g k f) s' l' i' = some T := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [veval, e] at h
    cases e1 : veval wrap64 g n (next g k f) s' l' i' with
    | none => rw [e1] at h; cases h
    | some T' => rw [e1] at h; exact ⟨n, Nat.le_refl _, by rw [e1]; exact h⟩

/-- 두 입력이 같은 상태가 되면 틀린다 -/
theorem clash_out {k L J n n' x x' T T' i} (hx : On F.lo x) (hx' : On F.lo x') (h : veval wrap64 g n k 21 L J = some T) (h' : veval wrap64 g n' k 21 L J = some T')
    (hg : F.Good x T) (hg' : F.Good x' T') (hi : Free i) (h1 : r0 ≤ i) (h2 : i ≤ 20) (hne : x i ≠ x' i) : False := by
  have := veval_det _ _ _ _ _ _ _ _ h h'
  subst this
  exact hne (F.det x x' T hx hx' hg hg' i hi h1 h2)

/-- **잃으면 틀린다.** 다음 큐에 i 번째 숫자가 남지 않는 명령을 하면 모순이다. -/
theorem lost {k D rd f L i} (h : Run g F N k D rd) (x x' : Nat → Int) (hx : On F.lo x) (hx' : On F.lo x') (hi : Free i) (h1 : r0 ≤ i) (h2 : i < rd) (hr : rd ≤ 20)
    (hne : x i ≠ x' i) (same : ∀ j, rd ≤ j → x j = x' j)
    (e : ∀ J, vexec wrap64 (fetch g k) 21 (D.map (Dat.val x)) J = .ok f [] 21 L J) (e' : ∀ J, vexec wrap64 (fetch g k) 21 (D.map (Dat.val x')) J = .ok f [] 21 L J) : False := by
  obtain ⟨n, T, _, a2, a3⟩ := h x hx
  obtain ⟨n', T', _, b2, b3⟩ := h x' hx'
  obtain ⟨_, _, a4⟩ := vstep' a2 (e _)
  obtain ⟨_, _, b4⟩ := vstep' b2 (e' _)
  rw [← F.tail x x' hx hx' rd (by omega) (by omega) same] at b4
  exact clash_out hx hx' a4 b4 a3 b3 hi h1 (by omega) hne

theorem val_con_ne {c : Int} (h : (Dat.con c).Fine) : c ≠ F.e := by have := F.odd; have h : c % 2 = 0 := h; omega
/-- 숫자가 다르면 실제 값도 다르다 -/
theorem val_inj {p c a b : Int} (hp : p = 1 ∨ p = -1) (h : a - b = 2 ∨ a - b = -2) : wrap64 (p * a + c) ≠ wrap64 (p * b + c) := by
  unfold wrap64; rcases hp with rfl | rfl <;> omega
theorem val_not_id {d : Dat} {x x'} (h : ∀ i, d.id = some i → x i = x' i) : d.val x = d.val x' := by
  cases d with | con c => rfl | fr i p c => show wrap64 _ = wrap64 _; rw [h i rfl]
theorem map_same {D : List Dat} {x x'} (h : ∀ i ∈ ids D, x i = x' i) : D.map (Dat.val x) = D.map (Dat.val x') :=
  List.map_congr_left fun d hd => val_not_id fun i hi => h i (mem_ids.2 ⟨d, hd, hi⟩)

/-- 큐의 맨 앞을 첫 글자로 찍거나 아무것도 찍지 않고 끝나면 틀린다 -/
theorem front_false {d : Dat} (hd : d.Fine) (h : ∀ x, On F.lo x → ∃ T, F.Good x T ∧ (T = [] ∨ ∃ T', T = chr (d.val x) :: T')) : False := by
  have key : ∀ x, On F.lo x → d.val x = F.e := fun x hx => by
    obtain ⟨T, h1, h2⟩ := h x hx
    obtain ⟨c, r, h3, h4⟩ := F.first x T hx h1
    rcases h2 with h2 | ⟨T', h2⟩
    · rw [h2] at h3; cases h3
    · rw [h2] at h3; cases h3; exact h4 _ rfl
  cases d with
  | con c => exact val_con_ne hd (key _ on_lo)
  | fr i p c =>
    have a1 := key _ on_lo
    have a2 := key _ (on_lo.upd (i := i) (.inr rfl))
    have a2 : wrap64 (p * upd F.lo i (F.lo i + 2) i + c) = F.e := a2
    rw [upd_at] at a2
    exact val_inj (a := F.lo i + 2) (b := F.lo i) hd.1 (.inl (by omega)) (a2.trans a1.symm)

theorem stops_false {k D rd} (h0 : D ≠ []) (hF : ∀ d ∈ D, d.Fine) (hs : Stops wrap64 g k) (h : Run g F N k D rd) : False := by
  cases D with
  | nil => exact h0 rfl
  | cons d t =>
    refine front_false (F := F) (hF d (by simp)) fun x hx => ?_
    obtain ⟨n, T, _, h1, h2⟩ := h x hx
    refine ⟨T, h2, ?_⟩
    rcases hs n _ _ T (by simp) h1 with h | ⟨a, t', T', e1, e2⟩
    · exact .inl h
    · cases e1; exact .inr ⟨T', e2⟩

/-! ### 한 걸음 -/

/-- `World` 의 상태 s 와 실제 큐 D 가 맞는다. 읽은 자유 숫자는 모두 큐에 있다. -/
structure Tally (r0 : Nat) (s : St) (D : List Dat) : Prop where
  elt : D.map Dat.elt = s.q
  fine : ∀ d ∈ D, d.Fine
  dis : D ≠ [] → Dis D
  ids : ∀ i, i ∈ Aheui.ids D ↔ Free i ∧ r0 ≤ i ∧ i < s.rd
  ne : D = [] → s.pos.cell = 1
  lt : D ≠ [] → r0 < s.rd
  le : r0 ≤ s.rd

theorem Grid.cell_lt (G : Grid g m) {p k} (h : G.At p k) : p.cell < 5 ∧ fetch g k = opc p.cell := by
  have key : ∀ {c}, c < 5 → k.r = G.r c → k.c = G.c c → fetch g k = opc c := fun {c} hc h1 h2 => by
    have h3 := G.cell c hc
    have h4 := G.name c hc
    unfold fetch; rw [h1, h2, h3]
    have := nameOf_op (name_op h3 h4)
    show opOf _ = _
    rcases this with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> exact e
  cases p with
  | firm c => obtain ⟨h1, _, h2, h3⟩ := h; exact ⟨h1, key h1 h2 h3⟩
  | on e x δ => obtain ⟨_, h1, _, h2, h3, _⟩ := h; exact ⟨h1, key h1 h2 h3⟩

theorem Grid.next_s (G : Grid g m) {p k f} (h : G.At p k) : (next g k f).s = 1 ∨ (next g k f).s = 2 := by
  have key : ∀ {c}, c < 5 → k.r = G.r c → k.c = G.c c → (next g k f).s = (turn (G.ch c) k.d k.s).2 := fun {c} hc h1 h2 => by
    unfold next; rw [h1, h2, G.cell c hc]
  cases p with
  | firm c => obtain ⟨h1, h0, h2, h3⟩ := h; rw [key h1 h2 h3, (G.firm c h1 h0).2]; exact (G.firm c h1 h0).1
  | on e x δ => obtain ⟨hU, h1, h0, h2, h3, hO⟩ := h; rw [key h1 h2 h3, G.slide x h1 h0]; show k.s = 1 ∨ k.s = 2; rw [hO.s]; exact G.step hU

/-- 큐가 비는 순간: 상수 하나만 있었고, 자유 숫자는 아직 읽지 않았다 -/
def Emptied (g : List (List Char)) (F : Fam r0) (N : (Nat → Int) → Nat) : Prop := ∃ k rd, (k.s = 1 ∨ k.s = 2) ∧ r0 < rd ∧ rd ≤ 2 ∧ Run g F N k [] rd

theorem sim_step (G : Grid g m) {s D k} (S : Tally r0 s D) (hA : G.At s.pos k) (hr : s.rd ≤ 20) (h : Run g F N k D s.rd) :
    (∃ s' D' k', G.world.step m inp0 s = some s' ∧ Tally r0 s' D' ∧ G.At s'.pos k' ∧ Run g F (fun x => N x - 1) k' D' s'.rd) ∨ Emptied g F N := by
  obtain ⟨hc, hf⟩ := G.cell_lt hA
  have hlt : ∀ i ∈ ids D, i < s.rd := fun i hi => ((S.ids i).1 hi).2.2
  cases ha : aop inp0 s.pos.cell s.q s.rd with
  | some r =>
    left
    obtain ⟨q', rd', f⟩ := r
    have ha' := ha
    rw [← S.elt] at ha'
    obtain ⟨h1, D', hD⟩ := dstep hc S.fine S.dis S.ne hlt ha'
    have hrd : s.rd ≤ rd' := by rw [h1]; split <;> omega
    have hle := S.le
    have R : Run g F (fun x => N x - 1) (next g k f) D' rd' := fun x hx => by
      obtain ⟨n, T, a1, a2, a3⟩ := h x hx
      have : vexec wrap64 (fetch g k) 21 (D.map (Dat.val x)) (F.I x s.rd) = .ok f [] 21 (D'.map (Dat.val x)) (F.I x rd') := by
        rw [hf]
        refine hD.run x hx.odd _ _ ?_
        rw [h1]
        by_cases c1 : s.pos.cell = 1
        · rw [if_pos c1, if_pos c1]; exact F.read x hx _ hle hr
        · rw [if_neg c1, if_neg c1]
      obtain ⟨n', b1, b2⟩ := vstep' a2 this
      exact ⟨n', T, by show n' ≤ N x - 1; omega, b2, a3⟩
    obtain ⟨n, T, _, a2, _⟩ := R F.lo on_lo
    rcases G.follow hA a2 with hs | ⟨p', k', b1, b2, b3⟩
    · exact (stops_false hD.ne hD.fine hs R).elim
    · refine ⟨⟨p', q', rd'⟩, D', k', step_eq.2 ⟨f, ha, b1⟩, ⟨hD.elt, hD.fine, fun _ => hD.dis, fun i => ?_, fun e => absurd e hD.ne, fun _ => ?_, by show r0 ≤ rd'; omega⟩, b2, R.to b3⟩
      · show _ ↔ Free i ∧ r0 ≤ i ∧ i < rd'
        rw [hD.ids, S.ids, h1]
        constructor
        · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
          · exact ⟨a, b, by split <;> omega⟩
          · subst c; rw [if_pos a]; exact ⟨b, hle, by omega⟩
        · rintro ⟨a, b, c⟩
          by_cases hi : i < s.rd
          · exact .inl ⟨a, b, hi⟩
          · split at c
            · rename_i c1
              have : i = s.rd := by omega
              exact .inr ⟨c1, this ▸ a, this⟩
            · exact absurd c hi
      · show r0 < rd'
        by_cases e : D = []
        · rw [h1, if_pos (S.ne e)]; omega
        · have := S.lt e; omega
  | none =>
    -- 글자를 잃었거나 큐가 비었다
    rw [← S.elt] at ha
    have lt0 : ∀ i, i ∈ ids D → Free i ∧ r0 ≤ i ∧ i < s.rd := fun _ hi => (S.ids _).1 hi
    generalize hcc : s.pos.cell = c at *
    match c, hc, D, S, h, hf, ha, lt0 with
    | 0, _, [], S, _, _, _, _ => have := S.ne rfl; omega
    | 0, _, [.con c], S, h, hf, _, _ =>
      right
      have hrd : s.rd ≤ 2 := by
        refine Classical.byContradiction fun hn => ?_
        have h1 := S.lt (by simp)
        have h2 := F.small
        by_cases h3 : r0 ≤ 2
        · exact List.not_mem_nil ((S.ids 2).2 ⟨by unfold Free; omega, h3, by omega⟩)
        · exact List.not_mem_nil ((S.ids r0).2 ⟨by unfold Free; omega, by omega, h1⟩)
      refine ⟨next g k (decide (c ≠ 0)), s.rd, G.next_s hA, S.lt (by simp), hrd, fun x hx => ?_⟩
      obtain ⟨n, T, a1, a2, a3⟩ := h x hx
      obtain ⟨n', b1, b2⟩ := vstep' a2 (show vexec wrap64 (fetch g k) 21 _ _ = .ok (decide (c ≠ 0)) [] 21 [] _ by rw [hf]; rfl)
      exact ⟨n', T, by omega, b2, a3⟩
    | 0, _, .con c :: b :: t, _, _, _, ha, _ => simp [aop, Dat.elt] at ha
    | 0, _, .fr i p c :: t, S, h, hf, ha, lt0 =>
      exfalso
      have nd : (ids (.fr i p c :: t)).Nodup := by
        rcases dis_front (S.dis (by simp)) with ⟨t', e⟩ | h
        · subst e; simp [aop, Dat.elt] at ha
        · exact h
      have hi := (List.nodup_cons.1 nd).1
      obtain ⟨f1, f2, f3⟩ := lt0 _ (List.mem_cons_self .. : i ∈ ids (.fr i p c :: t))
      have hFi := S.fine (.fr i p c) (by simp)
      have hx' : On F.lo (upd F.lo i (F.lo i + 2)) := on_lo.upd (.inr rfl)
      have ex : ∀ x, On F.lo x → ∀ J, vexec wrap64 (fetch g k) 21 ((Dat.fr i p c :: t).map (Dat.val x)) J = .ok true [] 21 (t.map (Dat.val x)) J := fun x hx J => by
        have : wrap64 (p * x i + c) ≠ 0 := fr_ne (hx.odd i) hFi
        rw [hf]
        show VEff.ok (decide (wrap64 (p * x i + c) ≠ 0)) [] 21 _ _ = _
        rw [decide_eq_true this]
      refine lost h F.lo (upd F.lo i (F.lo i + 2)) on_lo hx' f1 f2 f3 hr (by rw [upd_at]; omega) (fun j hj => (upd_ne (by omega)).symm) (ex _ on_lo) fun J => ?_
      rw [ex _ hx' J, map_same (x := F.lo) (x' := upd F.lo i (F.lo i + 2)) fun j hj => (upd_ne (ne_of hi hj)).symm]
    | 1, _, _, _, _, _, ha, _ => cases ha
    | 2, _, [], S, _, _, _, _ => have := S.ne rfl; omega
    | 2, _, [a], _, _, _, ha, _ => cases a <;> cases ha
    | 2, _, .con c :: .con d :: r, _, _, _, ha, _ => cases ha
    | 2, _, .con c :: .fr j q d :: r, _, _, _, ha, _ => cases ha
    | 2, _, .fr i p c :: .con d :: r, _, _, _, ha, _ => cases ha
    | 2, _, .fr i p c :: .fr j q d :: r, S, h, hf, ha, lt0 =>
      exfalso
      have fi := S.fine (.fr i p c) (by simp)
      have fj := S.fine (.fr j q d) (by simp)
      have ex : ∀ x, ∀ J, vexec wrap64 (fetch g k) 21 ((Dat.fr i p c :: .fr j q d :: r).map (Dat.val x)) J =
          .ok true [] 21 (r.map (Dat.val x) ++ [wrap64 (wrap64 (q * x j + d) - wrap64 (p * x i + c))]) J := fun x J => by rw [hf]; rfl
      obtain ⟨f1, f2, f3⟩ := lt0 _ (List.mem_cons_self .. : i ∈ ids (.fr i p c :: .fr j q d :: r))
      rcases dis_front (S.dis (by simp)) with ⟨t', e⟩ | nd
      · -- 사본 둘뿐이다
        cases e
        have hi : i ∉ ids r := by
          rcases dis_front (dis_tail (S.dis (by simp)) (by simp)) with ⟨t', e⟩ | nd
          · subst e; simp [aop, Dat.elt] at ha
          · exact (List.nodup_cons.1 nd).1
        refine lost h F.lo (upd F.lo i (F.lo i + 2)) on_lo (on_lo.upd (.inr rfl)) f1 f2 f3 hr (by rw [upd_at]; omega) (fun j hj => (upd_ne (by omega)).symm) (ex _) fun J => ?_
        rw [ex, map_same (x := F.lo) (x' := upd F.lo i (F.lo i + 2)) fun j hj => (upd_ne (ne_of hi hj)).symm, Int.sub_self, Int.sub_self]
      · have n1 := List.nodup_cons.1 nd
        have n2 := List.nodup_cons.1 n1.2
        have hij : i ≠ j := fun e => n1.1 (e ▸ List.mem_cons_self ..)
        have hi : i ∉ ids r := fun h => n1.1 (List.mem_cons_of_mem _ h)
        obtain ⟨g1, g2, g3⟩ := lt0 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..) : j ∈ ids (.fr i p c :: .fr j q d :: r))
        -- 두 값이 함께 바뀌면 차가 그대로인 두 입력
        let x := upd F.lo j (if p = q then F.lo j else F.lo j + 2)
        let x' := upd (upd F.lo j (if p = q then F.lo j + 2 else F.lo j)) i (F.lo i + 2)
        have hx : On F.lo x := on_lo.upd (by split <;> simp)
        have hx' : On F.lo x' := (on_lo.upd (by split <;> simp)).upd (.inr rfl)
        have x1 : x i = F.lo i := upd_ne hij
        have x2 : x j = if p = q then F.lo j else F.lo j + 2 := upd_at ..
        have x3 : x' i = F.lo i + 2 := upd_at ..
        have x4 : x' j = if p = q then F.lo j + 2 else F.lo j := (upd_ne (Ne.symm hij)).trans (upd_at ..)
        have x5 : ∀ l, l ≠ i → l ≠ j → x l = x' l := fun l h1 h2 => ((upd_ne h2 : x l = _).trans (upd_ne h2).symm).trans (upd_ne h1).symm
        refine lost h x x' hx hx' f1 f2 f3 hr (by rw [x1, x3]; omega) (fun l hl => x5 l (by omega) (by omega)) (ex x) fun J => ?_
        rw [ex x', map_same (x := x') (x' := x) fun l hl => (x5 l (fun e => hi (e ▸ hl)) (fun e => n2.1 (e ▸ hl))).symm]
        have : wrap64 (wrap64 (q * x' j + d) - wrap64 (p * x' i + c)) = wrap64 (wrap64 (q * x j + d) - wrap64 (p * x i + c)) := by
          rw [x1, x2, x3, x4]
          have fi := fi.1; have fj := fj.1
          unfold wrap64
          rcases fi with e1 | e1 <;> rcases fj with e2 | e2 <;> subst e1 <;> subst e2 <;> simp <;> omega
        rw [this]
    | 3, _, [], S, _, _, _, _ => have := S.ne rfl; omega
    | 3, _, a :: t, _, _, _, ha, _ => cases ha
    | 4, _, [], S, _, _, _, _ => have := S.ne rfl; omega
    | 4, _, a :: t, _, _, _, ha, _ => cases a <;> cases ha
    | n+5, hc, _, _, _, _, _, _ => omega

end Aheui
#print axioms Aheui.sim_step
