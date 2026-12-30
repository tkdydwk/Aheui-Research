import Close
import Feed
import AddE
/-! # 실제 `다` 7자 코드
  7자 풀이에는 다섯 칸이 하나씩 있고 나머지는 ㅎ 과 맣 이다. 거기서 배치(`Tile`)를 만들고, 빈 큐로 `밯` 에 온 자리를 탐색의 시작에 맞춘다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

def plusL : List Op := [.halt, .printChr, .readChr, .br, .dup, .sel 21, .add]

/-- `다` 를 쓰는 7자 코드의 꼴 -/
structure Plus (src : List Char) : Prop where
  use : ∀ x ∈ plusL, Uses src x
  only : ∀ x, Uses src x → x = .nop ∨ x ∈ plusL
  len : hangulCount src ≤ 7

theorem Plus.ne {x : Op} (h : x ∈ plusL) : x ≠ .nop := by intro e; subst e; simp [plusL] at h
theorem Plus.okay (B : Plus src) (k) : Okay [.add] (fetch (rows src) k) := by
  unfold Okay
  rcases fetch_uses src k with e | e
  · exact .inl e
  · rcases B.only _ e with e | e
    · exact .inl e
    · simp only [plusL, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e | e | e | e <;> rw [e] <;> simp [arith]

theorem plus_of (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) (hs : Uses src .add) : Plus src := by
  obtain ⟨o, ho, h1, h2⟩ := seven_only h h7
  have ho : o = .add := by
    rcases ho with e | e
    · exact e
    · subst e; have := h2 _ hs; simp at this
  subst ho
  exact ⟨h1, h2, h7⟩

theorem Plus.no_nop (B : Plus src) {r c ch} (h : cellAt (rows src) r c = some ch) (hh : isHangul ch = true) : opOf ch ≠ .nop := by
  classical
  intro e
  obtain ⟨P, hP, hin⟩ := positions src
  let f : Op → Nat × Nat := fun x => if h : ∃ p, HasOp (rows src) x p then h.choose else (0, 0)
  have hf : ∀ x ∈ plusL, HasOp (rows src) x (f x) := by
    intro x hx
    have h := hasop_of_uses (Plus.ne hx) (B.use x hx)
    simp only [f, dif_pos h]; exact h.choose_spec
  have un : ∀ {x y q}, HasOp (rows src) x q → HasOp (rows src) y q → x = y := by
    rintro x y q ⟨c, a, b⟩ ⟨c', a', b'⟩; rw [a] at a'; cases a'; rw [← b, ← b']
  have nd : ((r, c) :: plusL.map f).Nodup := by
    refine List.nodup_cons.2 ⟨fun hm => ?_, ?_⟩
    · obtain ⟨x, hx, e2⟩ := List.mem_map.1 hm
      exact Plus.ne hx (un (hf x hx) (e2 ▸ ⟨ch, h, e⟩))
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.1 (by decide : plusL.Nodup)).imp_of_mem ?_
      intro a b ha hb hab e
      exact hab (un (hf a ha) (e ▸ hf b hb))
  have := (Card.list P).len _ nd (by
    intro x hx
    rcases List.mem_cons.1 hx with e | e
    · subst e; exact hin r c ch h hh
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 e
      subst e
      obtain ⟨ch', a, b⟩ := hf y hy
      refine hin _ _ ch' a (isHangul_of_op ?_)
      rw [b]; exact Plus.ne hy)
  have := B.len
  simp at this
  have h8 : ((r, c) :: plusL.map f).length = 8 := rfl
  omega

theorem nm_cell {r c x} (h : nmAt g r c = some x) : ∃ ch, cellAt g r c = some ch ∧ opOf ch = opA x := by
  unfold nmAt at h
  cases e : cellAt g r c with
  | none => rw [e] at h; cases h
  | some ch => rw [e] at h; exact ⟨ch, rfl, nmA_op h⟩
theorem opA_mem (x) (_h : x < 5) : opA x ∈ plusL := by
  match x with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | n+4 => show Op.sel 21 ∈ plusL; decide
theorem opA_nm (x) (h : x < 5) : nmA (opA x) = some x := by
  match x, h with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl

/-- **7자 코드에서 온 배치** -/
theorem Plus.tile (B : Plus src) : Nonempty (Tile (rows src)) := by
  classical
  have h1 : ∀ x, ∃ p : Nat × Nat × Char, x < 5 → nmAt (rows src) p.1 p.2.1 = some x ∧ cellAt (rows src) p.1 p.2.1 = some p.2.2 := fun x => by
    by_cases hx : x < 5
    · have hm := opA_mem x hx
      obtain ⟨p, ch, h1, h2⟩ := hasop_of_uses (Plus.ne hm) (B.use _ hm)
      exact ⟨(p.1, p.2, ch), fun _ => ⟨by unfold nmAt; simp only; rw [h1]; simp only; rw [h2]; exact opA_nm x hx, h1⟩⟩
    · exact ⟨(0, 0, 'a'), fun h => absurd h hx⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice h1
  have h2 : ∀ x, ∃ v : Bool × Dir × Nat × (Bool → Bool), (v.1 = true → Firm (p x).2.2 v.2.1 v.2.2.1) ∧ (v.1 = false → Slide (p x).2.2 v.2.2.2) := fun x => by
    rcases vowel (p x).2.2 with ⟨d, s, h⟩ | ⟨b, h⟩
    · exact ⟨(true, d, s, fun _ => false), fun _ => h, (fun h => by cases h)⟩
    · exact ⟨(false, .up, 0, b), (fun h => by cases h), fun _ => h⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice h2
  refine ⟨⟨fun x => (p x).1, fun x => (p x).2.1, fun x => (p x).2.2, fun x => (v x).2.1, fun x => (v x).2.2.1, fun x => (v x).2.2.2, fun x => (v x).1,
    fun r c r' c' x h h' => ?_, fun x hx => (hp x hx).2, fun x hx => (hp x hx).1, fun x _ h => (hv x).1 h, fun x _ h => (hv x).2 h, fun r c ch h hh hn => ?_⟩⟩
  · obtain ⟨ch, a1, a2⟩ := nm_cell h
    obtain ⟨ch', b1, b2⟩ := nm_cell h'
    have := cell_uniq (src := src) (L := plusL) (by decide) (fun x hx => ⟨Plus.ne hx, B.use x hx⟩) B.len (o := opA x) (p := (r, c)) (p' := (r', c')) (opA_mem x (nm_lt h)) ⟨ch, a1, a2⟩ ⟨ch', b1, b2⟩
    simpa using this
  · obtain ⟨l, h5, h6⟩ : ∃ l ∈ rows src, ch ∈ l := by
      unfold cellAt at h
      split at h
      · cases h
      · rename_i l e; exact ⟨l, List.mem_of_getElem? e, List.mem_of_getElem? h⟩
    rcases B.only (opOf ch) ⟨ch, mem_rows h5 h6, rfl⟩ with e | e
    · exact absurd e (B.no_nop h hh)
    · have hn : nmA (opOf ch) = none := by unfold nmAt at hn; rw [h] at hn; exact hn
      simp only [plusL, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e | e | e | e | e
      · exact .inl e
      · exact .inr e
      all_goals (rw [e] at hn; cases hn)

/-- 빈 큐로는 아무것도 찍지 않고 끝나거나 `밯` 에 이른다 -/
theorem empty_runA (hok : ∀ k, Okay [.add] (fetch g k)) : ∀ n k i T, (k.s = 1 ∨ k.s = 2) → veval wrap64 g n k 21 [] i = some T →
    T = [] ∨ ∃ k', nmAt g k'.r k'.c = some 1 ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := by
  intro n; induction n with
  | zero => intro k i T _ h; cases h
  | succ n ih =>
    intro k i T hs h
    have go : ∀ f, (∀ i, vexec wrap64 (fetch g k) 21 [] i = .ok f [] 21 [] i) → T = [] ∨ ∃ k', nmAt g k'.r k'.c = some 1 ∧ (k'.s = 1 ∨ k'.s = 2) ∧ ToE g k k' := fun f e => by
      have st : ToE g k (next g k f) := fun n i T h => by
        obtain ⟨m, h1, h2⟩ := vstep' h (e i); exact ⟨m, by omega, h2⟩
      have hs' : (next g k f).s = 1 ∨ (next g k f).s = 2 := by have := next_s12 (g := g) (k := k) (f := f) (by omega) (by omega); omega
      have h' : veval wrap64 g n (next g k f) 21 [] i = some T := by
        simp only [veval, e] at h
        cases e1 : veval wrap64 g n (next g k f) 21 [] i with
        | none => rw [e1] at h; cases h
        | some T' => rw [e1] at h; exact h
      rcases ih _ _ _ hs' h' with h | ⟨k', a, b, c⟩
      · exact .inl h
      · refine .inr ⟨k', a, b, fun n i T h => ?_⟩
        obtain ⟨n1, l1, h1⟩ := st n i T h
        obtain ⟨n2, l2, h2⟩ := c n1 i T h1
        exact ⟨n2, by omega, h2⟩
    rcases hok k with e | e | e | e | e | e | e | e | ⟨eA, _⟩
    · exact go true fun i => by rw [e]; rfl
    · left; simp only [veval, e, vexec] at h; cases h; rfl
    · exact go false fun i => by rw [e]; rfl
    · exact go false fun i => by rw [e]; rfl
    · exact go false fun i => by rw [e]; rfl
    · right
      refine ⟨k, ?_, hs, fun n i T h => ⟨n, Nat.le_refl _, h⟩⟩
      obtain ⟨ch, h1, h2⟩ := hasop_fetch (by decide) e
      have h1 : cellAt g k.r k.c = some ch := h1
      unfold nmAt; rw [h1]; simp only; rw [h2]; rfl
    · exact go false fun i => by rw [e]; rfl
    · exact go true fun i => by rw [e]; rfl
    · simp at eA; exact go false fun i => by rw [eA]; rfl

/-- **`밯` 에 온 자리를 탐색의 시작에 맞춘다.** 축과 방향의 이름을 알맞게 고르면 여섯 시작 가운데 하나이다. -/
theorem Tile.start (G : Tile g) {k : Ctl} (h : nmAt g k.r k.c = some 1) (hs : k.s = 1 ∨ k.s = 2) :
    ∃ V p0 s a, a < 3 ∧ Stt (G.wd V) p0 s a ∧ ∀ n s l i, veval wrap64 g n k s l i = veval wrap64 g n (G.k V p0) s l i := by
  obtain ⟨hr, hc⟩ := G.lone _ _ _ _ 1 h (G.name 1 (by decide))
  cases hf : G.fm 1 with
  | true =>
    have hF := G.firm 1 (by decide) hf
    refine ⟨⟨(G.d 1).vert, !(G.d 1).fw⟩, ⟨1, false, false, false⟩, G.s 1 == 2, 0, by decide, ⟨?_, rfl⟩, ?_⟩
    · unfold Tile.wd; simp only [hf, if_true]
      cases (G.d 1).vert <;> cases (G.d 1).fw <;> rfl
    · refine veval_same (fun f => G.next_firm (x := 1) (by decide) hf hr hc rfl rfl f) ?_
      unfold fetch Tile.k; rw [hr, hc]
  | false =>
    refine ⟨⟨k.d.vert, !k.d.fw⟩, ⟨1, false, k.s == 2, true⟩, k.s == 2, if G.b 1 k.d.vert then 2 else 1, by split <;> decide, ?_, ?_⟩
    · have ht : (G.wd ⟨k.d.vert, !k.d.fw⟩).ty 1 = .slide (G.b 1 k.d.vert) (G.b 1 (!k.d.vert)) := by unfold Tile.wd; simp [hf]
      cases hb : G.b 1 k.d.vert with
      | true => rw [hb] at ht; exact ⟨⟨_, ht⟩, rfl⟩
      | false => rw [hb] at ht; exact ⟨⟨_, ht⟩, rfl⟩
    · intro n s l i
      have : k = G.k ⟨k.d.vert, !k.d.fw⟩ ⟨1, false, k.s == 2, true⟩ := by
        obtain ⟨r, c, d, s⟩ := k
        simp only at hr hc hs; subst hr; subst hc
        unfold Tile.k View2.x; simp only
        rcases hs with e | e <;> subst e <;> cases d <;> rfl
      rw [← this]

end Aheui
#print axioms Aheui.Plus.tile
#print axioms Aheui.Tile.start
