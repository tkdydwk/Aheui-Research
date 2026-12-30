import Cert
/-! # 따라간 결과마다의 모순
  `Round` 의 탐색이 말하는 네 결과(`Out`) 가운데 표에서 다루는 되풀이 말고는 모두 여기서 끝난다.
  - 갈 칸이 없으면 ㅎ 이나 맣 을 만나는 것이다. 맨 앞 값은 10의 배수이거나 51 이상이라 옳은 첫 글자 `-`(45), `1`(49) 가 아니다.
  - 큐가 비면, 숫자를 하나라도 읽었으면 그 숫자만 다른 두 입력이 같은 상태가 된 것이고, 아니면 앞에 정해진 글자가 줄어든 새 시작이다.
  - `ㅊ` 이나 `다` 가 없는 되풀이는 끝나지 않는다. -/
namespace Aheui
variable {g : List (List Char)}

/-- 값의 범위. w 이면 맨 앞에 와도 `-` 나 `1` 이 아니다. -/
def Vk (w : Bool) (k a : Nat) : Prop := 1 ≤ a ∧ a ≤ 57 * 2^k ∧ (w = true → a % 10 = 0 ∨ 51 ≤ a)
theorem Vk.up {w k k' a} (h : Vk w k a) (hk : k ≤ k') : Vk w k' a :=
  ⟨h.1, Nat.le_trans h.2.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)), h.2.2⟩
theorem Vk.bd {w a} {k : Nat} (h : Vk w k a) (hk : k ≤ 30) : a < 2^63 := by
  have h1 := h.2.1
  have : 2^k ≤ 2^30 := Nat.pow_le_pow_right (by decide) hk
  omega
theorem Vk.ch {w a} (h : Vk w 0 a) : a < 1000 := by have := h.2.1; simp at this; omega

theorem oneN_vk {w : Bool} {c : Nat} {q z : List Nat} {k t : Nat} (hq : ∀ a ∈ q, Vk w k a) (hz : ∀ a ∈ z, Vk w 0 a) (hk : 2 * k + q.length ≤ t) (ht : t + 1 ≤ 60)
    (hr : c = 1 → z ≠ []) (hf : 1 ≤ lnC c q.length) :
    ∃ q' z1 z2 k', z = z1 ++ z2 ∧ z1.length = (if c = 1 then 1 else 0) ∧ oneN c q z = some (q', z2, decide (nC c ≤ q.length)) ∧ q'.length = lnC c q.length ∧
      (∀ a ∈ q', Vk w k' a) ∧ 2 * k' + q'.length ≤ t + 1 ∧ (∀ a ∈ z2, Vk w 0 a) := by
  match c with
  | 0 =>
    cases q with
    | nil => simp [lnC, nC] at hf
    | cons a l =>
      have ha := (hq a (List.mem_cons_self ..)).1
      have e : Nat.beq a 0 = false := by cases e : Nat.beq a 0 with | false => rfl | true => have := Nat.eq_of_beq_eq_true e; omega
      exact ⟨l, [], z, k, rfl, rfl, by simp [oneN, nC, e], by simp [lnC, nC], fun x hx => hq x (List.mem_cons_of_mem _ hx), by simp at hk; omega, hz⟩
  | 1 =>
    cases z with
    | nil => exact absurd rfl (hr rfl)
    | cons a z =>
      refine ⟨q ++ [a], [a], z, k, rfl, rfl, by simp [oneN, nC], by simp [lnC, nC], fun x hx => ?_, by simp; omega, fun x hx => hz x (List.mem_cons_of_mem _ hx)⟩
      rcases List.mem_append.1 hx with h | h
      · exact hq x h
      · rw [List.mem_singleton.1 h]; exact (hz a (List.mem_cons_self ..)).up (Nat.zero_le _)
  | 2 =>
    rcases q with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact ⟨[], [], z, k, rfl, rfl, rfl, rfl, hq, by simp at hk ⊢; omega, hz⟩
    · exact ⟨[a], [], z, k, rfl, rfl, rfl, rfl, hq, by simp at hk ⊢; omega, hz⟩
    · have ha := hq a (by simp); have hb := hq b (by simp)
      simp at hk
      have hk30 : k ≤ 30 := by omega
      have h1 := ha.bd hk30; have h2 := hb.bd hk30
      refine ⟨l ++ [(a + b) % 18446744073709551616], [], z, k + 1, rfl, rfl, by simp [oneN, nC], by simp [lnC, nC], fun x hx => ?_, by simp; omega, hz⟩
      rcases List.mem_append.1 hx with h | h
      · exact (hq x (by simp [h])).up (by omega)
      · rw [List.mem_singleton.1 h, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by have := ha.1; omega, by have := ha.2.1; have := hb.2.1; rw [Nat.pow_succ]; omega, fun hw => ?_⟩
        rcases ha.2.2 hw with x1 | x1 <;> rcases hb.2.2 hw with x2 | x2
        · left; omega
        · right; omega
        · right; omega
        · right; omega
  | 3 =>
    cases q with
    | nil => simp [lnC, nC] at hf
    | cons a l => exact ⟨a :: a :: l, [], z, k, rfl, rfl, by simp [oneN, nC], by simp [lnC, nC], fun x hx => hq x (by simpa using hx), by simp at hk ⊢; omega, hz⟩
  | n+4 => exact ⟨q, [], z, k, rfl, rfl, by simp [oneN, nC], by simp [lnC, nC], hq, by omega, hz⟩

theorem vk_hd {q : List Nat} {k} (h : ∀ a ∈ q, Vk true k a) (hk : k ≤ 30) (h0 : 1 ≤ q.length) : Hd (q.map val) := by
  cases q with
  | nil => simp at h0
  | cons a t =>
    have ha := h a (List.mem_cons_self ..)
    have hb := ha.bd hk
    refine ⟨val a, _, rfl, ?_, ?_⟩ <;> rw [val_small hb] <;> have := ha.2.2 rfl <;> omega

/-- **`ㅊ` 이 0 을 보지 않는 동안의 길은 값과 상관없다.** 읽을 글자가 넉넉하면 끝까지 갈 수 있다. -/
theorem nzr (w : Bool) (R : List Char) : ∀ {cs : List Nat} {q z : List Nat} {k t : Nat}, (∀ a ∈ q, Vk w k a) → (∀ a ∈ z, Vk w 0 a) → 2 * k + q.length ≤ t → t + cs.length ≤ 60 →
    cs.count 1 ≤ z.length → Ful cs q.length → ∃ q' z1 z2 k', z = z1 ++ z2 ∧ z1.length = cs.count 1 ∧ runN (fl cs q.length) q z = some (q', z2) ∧ q'.length = lnL cs q.length ∧
      (∀ a ∈ q', Vk w k' a) ∧ 2 * k' + q'.length ≤ t + cs.length ∧ (∀ a ∈ z2, Vk w 0 a) ∧ (w = true → Fine2 (fl cs q.length) (q.map val) (txt z ++ R)) := by
  intro cs; induction cs with
  | nil => intro q z k t hq hz hk _ _ _; exact ⟨q, [], z, k, rfl, rfl, rfl, rfl, hq, hk, hz, fun _ => trivial⟩
  | cons c cs ih =>
    intro q z k t hq hz hk ht hc hf
    simp only [List.length_cons] at ht
    obtain ⟨hf1, hf2⟩ := hf
    have hcc : (c :: cs).count 1 = cs.count 1 + (if c = 1 then 1 else 0) := by rw [List.count_cons]; by_cases h : c = 1 <;> simp [h]
    obtain ⟨q1, z1, z2, k1, e1, e2, e3, e4, e5, e6, e7⟩ := oneN_vk (c := c) hq hz hk (by omega) (fun h => by rintro rfl; rw [hcc, if_pos h] at hc; simp at hc) hf1
    have hl2 : cs.count 1 ≤ z2.length := by have := congrArg List.length e1; rw [List.length_append, e2] at this; omega
    obtain ⟨q', z3, z4, k', f1, f2, f3, f4, f5, f6, f7, f8⟩ := ih e5 e7 e6 (by omega) hl2 (by rw [e4]; exact hf2)
    refine ⟨q', z1 ++ z3, z4, k', by rw [e1, f1, List.append_assoc], by rw [List.length_append, e2, f2, hcc]; omega, ?_, by rw [f4, e4]; rfl, f5, by simp only [List.length_cons]; omega, f7, fun hw => ?_⟩
    · simp only [fl, runN, e3, if_true]; rw [← e4]; exact f3
    · have hbd : Bd q := fun a ha => by have := (hq a ha).bd (by omega); omega
      have hch : Ch z := fun a ha => (hz a ha).ch
      obtain ⟨g1, _, _⟩ := oneN_ok e3 hbd hch R
      simp only [fl, Fine2, g1]
      subst hw
      refine ⟨trivial, vk_hd e5 (by omega) (by rw [e4]; exact hf1), ?_⟩
      rw [← e4]; exact f8 rfl

/-- 입력들이 갖추어야 할 것: 바탕이 되는 입력 b 와, 첫 숫자만 다른 두 입력 x, y -/
structure Src (F : Fz) (c b : List Nat) : Prop where
  hb : F.Z b
  vb : ∀ a ∈ c ++ b, Vk true 0 a
  all : ∀ z, F.Z z → (∀ a ∈ c ++ z, Vk false 0 a) ∧ 17 ≤ z.length
  xy : ∃ d d' r, d ≠ d' ∧ F.Z (d :: r) ∧ F.Z (d' :: r)
  nz : NzC F.R

theorem Wd.Path.head {W : Wd} {p q c f l} (h : W.Path p ((c, f) :: l) q) : p.c = c := by cases h; rfl
theorem CT_snoc {G : Tile g} {V p l q f p'} (h : G.CT V p l q) (h' : G.Clr V q f p') : G.CT V p (l ++ [(q.c, f)]) p' := h.app (.cons h' .nil)

theorem Fine2.app {l l' : List (Nat × Bool)} : ∀ {Q I s}, Fine2 (l ++ l') Q I → runL l Q I = some s → Fine2 l Q I ∧ Fine2 l' s.1 s.2 := by
  induction l with
  | nil => intro Q I s h h'; cases h'; exact ⟨trivial, h⟩
  | cons a l ih =>
    intro Q I s h h'; obtain ⟨c, f⟩ := a
    obtain ⟨h1, h2, h3⟩ := h
    unfold runL at h'; rw [if_pos h1] at h'
    obtain ⟨a, b⟩ := ih h3 h'
    exact ⟨⟨h1, h2, a⟩, b⟩

/-- **표에서 다루는 되풀이 말고는 모두 모순이거나, 앞에 정해진 글자를 몇 개 읽고 빈 큐로 새로 시작한다.** -/
theorem out_false (G : Tile g) (V) {F : Fz} {c b : List Nat} (hS : Src F c b) {p0 : Ps} (h1 : p0.c = 1) (hlive : G.Live V F p0 c) {Q} (hO : Out (G.wd V) Q p0)
    (htab : ∀ u v p, Lp G V p0 p u v → (u ++ v).length ≤ 60 → Q u v p → False) (hemp : ∀ j k, 1 ≤ j → j ≤ c.length → (k.s = 1 ∨ k.s = 2) → (∀ n Y T, G.Run V n p0 [] (txt (c.take j) ++ Y) T → ∃ n', veval wrap64 g n' k 21 [] Y = some T) → False) : False := by
  have hp0 : p0.c < 5 := by rw [h1]; decide
  have len17 : ∀ z, F.Z z → 17 ≤ (c ++ z).length := fun z hz => by rw [List.length_append]; have := (hS.all z hz).2; omega
  have nil0 : ∀ w k, ∀ a ∈ ([] : List Nat), Vk w k a := fun _ _ a h => by cases h
  obtain ⟨n0, T0, r0, a0⟩ := hlive b hS.hb
  have sg0 := F.sg b T0 hS.hb a0
  -- 바탕 입력으로 길에 ㅎ 과 맣 이 없음을 안다
  have ct : ∀ {cs p}, (G.wd V).Path p0 (fl cs 0) p → Ful cs 0 → cs.length ≤ 60 → cs.count 1 ≤ 17 → G.CT V p0 (fl cs 0) p := fun {cs p} hp hf hl hc => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfine⟩ := nzr true F.R (q := []) (k := 0) (t := 0) (nil0 _ _) hS.vb (Nat.le_refl _) (by omega) (Nat.le_trans hc (len17 b hS.hb)) hf
    exact G.ct_of V hp hp0 (hfine rfl) r0 sg0
  cases hO with
  | @dead cs p hp hf hl hc hm =>
    have hf' := (Ful_app.1 hf).1
    have hl' : cs.length ≤ 60 := by simp at hl; omega
    have hc' : cs.count 1 ≤ 17 := by rw [List.count_append] at hc; omega
    have hct := ct hp hf' hl' hc'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hfine⟩ := nzr true F.R (q := []) (k := 0) (t := 0) (nil0 _ _) hS.vb (Nat.le_refl _) (by omega) (Nat.le_trans hc (len17 b hS.hb)) hf
    have hfine := hfine rfl
    obtain ⟨q', _, z2, _, _, _, e3, _⟩ := nzr true F.R (q := []) (k := 0) (t := 0) (nil0 _ _) hS.vb (Nat.le_refl _) (by omega) (Nat.le_trans hc' (len17 b hS.hb)) hf'
    have e4 := (runN_ok e3 nil_sm (fun a ha => (hS.vb a ha).ch) F.R).1
    show False
    rw [show ([] : List Nat).length = 0 from rfl] at hfine e4
    rw [fl_app] at hfine
    obtain ⟨_, g2⟩ := hfine.app e4
    obtain ⟨n', _, g3⟩ := hct.run hp0 e4 r0
    exact G.dead V (hct.lt hp0) hm g2.1 g2.2.1 g3 sg0
  | @empty cs p hp hf hl hc hm =>
    have hl' : cs.length ≤ 60 := by simp at hl; omega
    have hc' : cs.count 1 ≤ 17 := by rw [List.count_append] at hc; omega
    have hct := ct hp hf hl' hc'
    -- 글자를 넉넉히 주면 언제나 같은 자리에서 큐가 빈다
    have step : ∀ (z : List Nat) (Y : List Char) n T, (∀ a ∈ z, Vk false 0 a) → (cs ++ [p.c]).count 1 ≤ z.length → G.Run V n p0 [] (txt z ++ Y) T →
        ∃ n, veval wrap64 g n (next g (G.k V p) (decide (nC p.c ≤ lnL cs 0))) 21 [] (txt (z.drop ((cs ++ [p.c]).count 1)) ++ Y) = some T := fun z Y n T hz hcz b1 => by
      have hcc : cs.count 1 ≤ z.length := by rw [List.count_append] at hcz; omega
      obtain ⟨q', z1, z2, k', e1, e2, e3, e4, e5, e6, e7, _⟩ := nzr false Y (q := []) (k := 0) (t := 0) (nil0 _ _) hz (Nat.le_refl _) (by omega) hcc hf
      have e8 := runN_ok e3 nil_sm (fun a ha => (hz a ha).ch) Y
      obtain ⟨n1, _, g1⟩ := hct.run hp0 e8.1 b1
      obtain ⟨n2, _, g2⟩ := G.run_one V (hct.lt hp0) g1
      have hlen : (q'.map val).length = lnL cs 0 := by rw [List.length_map]; exact e4
      obtain ⟨o1, o2⟩ := one_nz (c := p.c) (Q := q'.map val) (I := txt z2 ++ Y) (fun _ a t h => by
        have : a ∈ q'.map val := by rw [h]; exact List.mem_cons_self ..
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
        have h5 := e5 x hx
        rw [val_small (h5.bd (by simp at e6; omega))]; have := h5.1; omega)
      rw [hlen] at o1 o2; rw [hm] at o2
      rw [o1, List.length_eq_zero_iff.1 o2] at g2
      refine ⟨n2, ?_⟩
      have : (one p.c (q'.map val) (txt z2 ++ Y)).2.1 = txt (z.drop ((cs ++ [p.c]).count 1)) ++ Y := by
        rw [List.count_append, ← e2, e1]
        by_cases h : p.c = 1
        · rw [h] at hm; simp [lnC, nC] at hm
        · have : [p.c].count 1 = 0 := by simp [h]
          rw [this, Nat.add_zero, List.drop_left' rfl]
          match hh : p.c, h with
          | 0, _ => cases q' <;> rfl
          | 2, _ => rcases q' with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
          | 3, _ => cases q' <;> rfl
          | m+4, _ => rfl
      rw [this] at g2; exact g2
    have r1 : 1 ≤ (cs ++ [p.c]).count 1 := by
      cases cs with
      | nil => cases hp; rw [h1]; decide
      | cons c0 cs => have := hp.head; rw [h1] at this; subst this; simp
    by_cases hr : (cs ++ [p.c]).count 1 ≤ c.length
    · refine hemp _ (next g (G.k V p) (decide (nC p.c ≤ lnL cs 0))) r1 hr ?_ (fun n Y T h => ?_)
      · have : (G.k V p).s = 1 ∨ (G.k V p).s = 2 := by unfold Tile.k; simp only; split <;> simp
        have := next_s12 (g := g) (k := G.k V p) (f := decide (nC p.c ≤ lnL cs 0)) (by omega) (by omega); omega
      · obtain ⟨n', h'⟩ := step (c.take ((cs ++ [p.c]).count 1)) Y n T (fun a ha => (hS.all b hS.hb).1 a (List.mem_append_left _ (List.mem_of_mem_take ha))) (by rw [List.length_take]; omega) h
        rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)] at h'
        exact ⟨n', h'⟩
    · obtain ⟨d, d', r, hd, hx, hy⟩ := hS.xy
      obtain ⟨n0, T, g0, g2⟩ := hlive _ hx
      obtain ⟨n0', T', g0', g2'⟩ := hlive _ hy
      obtain ⟨n, g1⟩ := step _ _ _ _ (hS.all _ hx).1 (Nat.le_trans hc (len17 _ hx)) g0
      obtain ⟨n', g1'⟩ := step _ _ _ _ (hS.all _ hy).1 (Nat.le_trans hc (len17 _ hy)) g0'
      have same : (c ++ d :: r).drop ((cs ++ [p.c]).count 1) = (c ++ d' :: r).drop ((cs ++ [p.c]).count 1) := by
        obtain ⟨m, hm⟩ : ∃ m, (cs ++ [p.c]).count 1 = c.length + (m + 1) := ⟨(cs ++ [p.c]).count 1 - c.length - 1, by omega⟩
        rw [hm, ← List.drop_drop (l := c ++ d :: r), ← List.drop_drop (l := c ++ d' :: r), List.drop_left' rfl, List.drop_left' rfl]; rfl
      rw [same] at g1
      have := veval_det _ _ _ _ _ _ _ _ g1 g1'
      subst this
      exact F.dif _ _ T hx hy (fun e => hd (List.cons.inj e).1) g2 g2'
  | @lasso u v p hp1 hp2 hne hf hl hc hst hw =>
    have hfu := (Ful_app.1 hf).1
    have hh : ∀ c t, u ++ v = c :: t → c < 4 := fun c0 t e => by
      have hp := hp1.app hp2
      rw [← fl_app, e] at hp
      have := hp.head; rw [h1] at this; omega
    have hLp : Lp G V p0 p u v := ⟨hp0, hh, hp1, hp2, hne, hst⟩
    rcases hw with hi | ht
    · have hall := ct (cs := u ++ v) (p := p) (by rw [fl_app]; exact hp1.app hp2) hf hl hc
      rw [fl_app] at hall
      obtain ⟨p', c1, c2⟩ := hall.split
      have hpp : p = p' := by
        have ue : ∀ {l p q q'}, (G.wd V).Path p l q → G.CT V p l q' → q = q' := by
          intro l p q q' a; induction a with
          | nil => intro b; cases b; rfl
          | cons hm _ ih => intro b; cases b with | cons c d => have := c.1; rw [hm] at this; cases this; exact ih d
        exact ue hp1 c1
      subst hpp
      have hl' : u.length ≤ 60 := by simp at hl; omega
      have hc' : u.count 1 ≤ 17 := by rw [List.count_append] at hc; omega
      obtain ⟨q', _, z2, k', _, _, e3, e4, e5, e6, e7, _⟩ := nzr true F.R (q := []) (k := 0) (t := 0) (nil0 _ _) hS.vb (Nat.le_refl _) (by omega) (Nat.le_trans hc' (len17 b hS.hb)) hfu
      have e8 := (runN_ok e3 nil_sm (fun a ha => (hS.vb a ha).ch) F.R).1
      obtain ⟨n', _, g3⟩ := c1.run hp0 e8 r0
      have hlen : (q'.map val).length = lnL u 0 := by rw [List.length_map]; exact e4
      refine G.idle_false V (Q := q'.map val) (c1.lt hp0) hne (by rw [hlen]; exact c2) (by rw [hlen]; exact hst) (fun a ha => ?_) (fun a ha => ?_) (by rw [hlen]; exact hi) g3
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        have h5 := e5 x hx
        rw [val_small (h5.bd (by simp at e6; omega))]; have := h5.1; omega
      · rcases List.mem_append.1 ha with h | h
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          rw [ofNat_toNat (e7 x hx).ch]; have := (e7 x hx).1; omega
        · exact hS.nz a h
    · exact htab u v p hLp hl ht

end Aheui
#print axioms Aheui.out_false
