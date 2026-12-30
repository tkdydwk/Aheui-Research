import PairW
import Feed
/-! # 입력이 상태보다 많다
  수 스물여덟 개를 저마다 여덟 가지로 고르면 입력이 2⁸⁴ 개이다. 읽으면서 자라는 되풀이는 이 글자들을 다 읽을 때까지 0 을 보지 않고(값의 위쪽 한계를 계산해 둔다),
  그 뒤에는 큐가 값 하나 이하로 줄어야 끝날 수 있다. 그때의 상태는 자리 40가지, 값 2⁶⁴+1 가지, 남은 글자의 수뿐이므로 두 입력이 같은 상태가 되고 출력도 같다. -/
namespace Aheui

/-! ### 위쪽 한계 -/

/-- 읽는 글자가 모두 57 일 때의 큐. 넘치면 `none`. -/
def dmr : List Nat → List Nat → Option (List Nat)
  | [], Q => some Q
  | c :: l, Q => match c with
    | 0 => (match Q with | [] => dmr l [] | _ :: t => dmr l t)
    | 1 => dmr l (Q ++ [57])
    | 2 => (match Q with | a :: b :: t => bif Nat.blt (a + b) 18446744073709551616 then dmr l (t ++ [a + b]) else none | _ => dmr l Q)
    | 3 => (match Q with | [] => dmr l [] | a :: t => dmr l (a :: a :: t))
    | _ => dmr l Q

inductive Le1 : List Nat → List Nat → Prop
  | nil : Le1 [] []
  | cons {a b q Q} : 1 ≤ a → a ≤ b → Le1 q Q → Le1 (a :: q) (b :: Q)
theorem Le1.snoc {a b} (h1 : 1 ≤ a) (h2 : a ≤ b) : ∀ {q Q}, Le1 q Q → Le1 (q ++ [a]) (Q ++ [b]) := by
  intro q Q h; induction h with
  | nil => exact .cons h1 h2 .nil
  | cons a b _ ih => exact .cons a b ih

theorem dmr_ok : ∀ {l q Q Q' z}, dmr l Q = some Q' → Le1 q Q → (∀ a ∈ z, 1 ≤ a ∧ a ≤ 57) → l.count 1 ≤ z.length → ∃ q', rn l q z = some (q', z.drop (l.count 1)) ∧ Le1 q' Q' := by
  intro l; induction l with
  | nil => intro q Q Q' z h hq _ _; cases h; exact ⟨q, rfl, hq⟩
  | cons c l ih =>
    intro q Q Q' z h hq hz hc
    have stay : ∀ {q1 Q1}, c ≠ 1 → stp c q z = some (q1, z) → dmr l Q1 = some Q' → Le1 q1 Q1 → ∃ q', rn (c :: l) q z = some (q', z.drop ((c :: l).count 1)) ∧ Le1 q' Q' := fun {q1 Q1} h1 h2 h3 h4 => by
      have e : (c :: l).count 1 = l.count 1 := by rw [List.count_cons]; simp [h1]
      rw [e] at hc ⊢
      obtain ⟨q', a, b⟩ := ih h3 h4 hz hc
      exact ⟨q', by unfold rn; rw [h2]; exact a, b⟩
    match c with
    | 0 => cases hq with
      | nil => exact stay (by decide) rfl h .nil
      | @cons a b t T h1 h2 h3 =>
        refine stay (by decide) ?_ h h3
        have : Nat.beq a 0 = false := by cases e : Nat.beq a 0 with | false => rfl | true => have := Nat.eq_of_beq_eq_true e; omega
        show (bif Nat.beq a 0 then none else some (t, z)) = _; rw [this]; rfl
    | 1 => cases z with
      | nil => rw [List.count_cons] at hc; simp at hc
      | cons a z =>
        have e : (1 :: l).count 1 = l.count 1 + 1 := by rw [List.count_cons]; simp
        rw [e] at hc ⊢
        have ha := hz a (List.mem_cons_self ..)
        obtain ⟨q', h1, h2⟩ := ih (z := z) (show dmr l (Q ++ [57]) = some Q' from h) (hq.snoc ha.1 ha.2) (fun x hx => hz x (List.mem_cons_of_mem _ hx)) (by simpa using hc)
        exact ⟨q', h1, h2⟩
    | 2 => cases hq with
      | nil => exact stay (by decide) rfl h .nil
      | cons h1 h2 h3 => cases h3 with
        | nil => exact stay (by decide) rfl h (.cons h1 h2 .nil)
        | @cons a b t T h4 h5 h6 =>
          rename_i x y
          have h : (bif Nat.blt (y + b) 18446744073709551616 then dmr l (T ++ [y + b]) else none) = some Q' := h
          cases e : Nat.blt (y + b) 18446744073709551616 with
          | false => rw [e] at h; cases h
          | true =>
            rw [e] at h
            have e1 : y + b < 18446744073709551616 := Nat.le_of_ble_eq_true e
            refine stay (by decide) (q1 := t ++ [(x + a) % 18446744073709551616]) rfl h (h6.snoc ?_ ?_) <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    | 3 => cases hq with
      | nil => exact stay (by decide) rfl h .nil
      | cons h1 h2 h3 => exact stay (by decide) rfl h (.cons h1 h2 (.cons h1 h2 h3))
    | n+4 => exact stay (by omega) rfl h hq

/-- 되풀이 (u, w) 가 글자 n 개를 읽는 동안 0 을 보지 않고, 그때 큐가 비지 않았다 -/
def pok (n : Nat) (r : Nat × Nat) : Bool :=
  let u := dcd r.1; let v := (dcd r.2).drop u.length; let l := u ++ Rp (n - u.count 1) v
  Nat.beq (l.count 1) n && (match dmr l [] with | some (_ :: _) => true | _ => false)

/-! ### 입력의 모임 -/

/-- i 번째 수를 여덟 가지 가운데에서 고른다 -/
def chs : Nat → Nat → Nat → List Int
  | 0, _, _ => []
  | n+1, i, b => (200 + 8 * (i : Int) + ((b % 8 : Nat) : Int)) :: chs n (i+1) (b / 8)
theorem chs_len : ∀ n i b, (chs n i b).length = n := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih => intro i b; simp [chs, ih]
theorem chs_mem : ∀ n i b, ∀ v ∈ chs n i b, 200 + 8 * (i : Int) ≤ v ∧ v < 200 + 8 * ((i + n : Nat) : Int) := by
  intro n; induction n with
  | zero => intro i b v h; cases h
  | succ n ih =>
    intro i b v h
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih _ _ v h; omega
theorem chs_nd : ∀ n i b, (chs n i b).Nodup := by
  intro n; induction n with
  | zero => intros; exact List.nodup_nil
  | succ n ih =>
    intro i b
    refine List.nodup_cons.2 ⟨fun h => ?_, ih _ _⟩
    have := chs_mem _ _ _ _ h; omega
theorem chs_inj : ∀ n i b b', b < 8^n → b' < 8^n → (∀ v ∈ chs n i b, v ∈ chs n i b') → b = b' := by
  intro n; induction n with
  | zero => intro i b b' h h' _; simp at h h'; omega
  | succ n ih =>
    intro i b b' h h' hs
    have h1 : b % 8 = b' % 8 := by
      have := hs _ (List.mem_cons_self ..)
      rcases List.mem_cons.1 this with e | e
      · omega
      · have := chs_mem _ _ _ _ e; omega
    have h2 : b / 8 = b' / 8 := by
      refine ih (i+1) _ _ (by rw [Nat.pow_succ] at h; omega) (by rw [Nat.pow_succ] at h'; omega) fun v hv => ?_
      rcases List.mem_cons.1 (hs v (List.mem_cons_of_mem _ hv)) with e | e
      · have := chs_mem _ _ _ _ hv; omega
      · exact e
    omega

/-- 남은 글자의 수 -/
theorem rst_txt : (text rst).length = 5309 := by decide +kernel
theorem text_take (n) : (text (rst.take n)).length ≤ 5309 := by
  have : text rst = text (rst.take n) ++ text (rst.drop n) := by rw [← text_app, List.take_append_drop]
  have h := congrArg List.length this
  rw [rst_txt, List.length_append] at h; omega

theorem Card.inl {α : Type} {P : α → Prop} {N : Nat} (f : α → Nat) (h1 : ∀ a, P a → f a < N) (h2 : ∀ a b, P a → P b → f a = f b → a = b) : Card P N :=
  (Card.nat N).comap f h1 h2

/-! ### 모순 -/

theorem digits3 : ∀ i : Nat, i < 224 → (showInt (200 + (i : Int))).length = 3 ∧ ∀ c ∈ showInt (200 + (i : Int)), 1 ≤ c.toNat ∧ c.toNat ≤ 57 := by decide +kernel
theorem cod_nums : ∀ l : List Int, (∀ v ∈ l, 200 ≤ v ∧ v < 424) → (cod l).length = 4 * l.length ∧ ∀ a ∈ cod l, 1 ≤ a ∧ a ≤ 57 := by
  intro l; induction l with
  | nil => intro _; exact ⟨rfl, fun _ h => nomatch h⟩
  | cons v l ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨i, rfl⟩ : ∃ i : Nat, v = 200 + (i : Int) := ⟨(v - 200).toNat, by have := h v (List.mem_cons_self ..); omega⟩
    have hi := h _ (List.mem_cons_self ..)
    obtain ⟨h3, h4⟩ := digits3 i (by omega)
    have e : cod ((200 + (i : Int)) :: l) = (showInt (200 + (i : Int))).map Char.toNat ++ 10 :: cod l := by
      unfold cod; rw [text_cons', List.map_append]; rfl
    rw [e]
    refine ⟨by simp [h3, h1]; omega, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact h4 c hc
    · rcases List.mem_cons.1 ha with rfl | ha
      · decide
      · exact h2 a ha

/-- 맨 끝의 수가 −1000 이면 정답은 `-1` 로 시작한다 -/
theorem sg_acc {xs : List Int} {o T : List Char} (hv : Valid xs) (hm : (-1000 : Int) ∈ xs) (ho : o.length ≤ 1) (ha : Accept xs (o ++ T)) : Sg T := by
  obtain ⟨v, hv'⟩ := acc ha
  obtain ⟨r, e⟩ := srt_head (l := xs) (m := -1000) hm (fun v h' => (hv.2.2.1 v h').1)
  rw [e, text_cons', show showInt (-1000) = ['-', '1', '0', '0', '0'] by decide] at hv'
  rcases o with _ | ⟨c, _ | ⟨c', o⟩⟩
  · rcases T with _ | ⟨a, T⟩
    · unfold nlv at hv'; split at hv' <;> simp at hv'
    · simp at hv'; exact ⟨a, T, rfl, .inl hv'.1⟩
  · rcases T with _ | ⟨a, T⟩
    · unfold nlv at hv'; split at hv' <;> simp at hv'
    · simp at hv'; exact ⟨a, T, rfl, .inr hv'.2.1⟩
  · simp at ho

variable {g : List (List Char)}

theorem card_st (Rest : List Char) (hR : Rest.length ≤ 5315) : Card (fun c : Ps × List Int × List Char => c.1.c < 5 ∧ (c.2.1.length ≤ 1 ∧ Wok c.2.1) ∧ c.2.2 <:+ Rest) (40 * ((2^64 + 1) * 5316)) := by
  have c1 : Card (fun p : Ps => p.c < 5) 40 := Card.inl ky (fun p h => by
    obtain ⟨c, v, s, d⟩ := p; have h : c < 5 := h
    cases v <;> cases s <;> cases d <;> show 8 * c + _ < 40 <;> simp <;> omega) (fun a b _ _ e => ky_inj e)
  have c2 : Card (fun Q : List Int => Q.length ≤ 1 ∧ Wok Q) (2^64 + 1) := Card.inl (fun Q => match Q with | [] => 0 | a :: _ => (a + 9223372036854775808).toNat + 1) (fun Q h => by
      cases Q with
      | nil => simp
      | cons a t => have := h.2 a (List.mem_cons_self ..); unfold wrap64 at this; simp only; omega) (fun Q Q' h h' e => by
      rcases Q with _ | ⟨a, _ | ⟨b, t⟩⟩
      · cases Q' with | nil => rfl | cons _ _ => simp at e
      · rcases Q' with _ | ⟨a', _ | ⟨b', t'⟩⟩
        · simp at e
        · have h1 := h.2 a (List.mem_cons_self ..); have h2 := h'.2 a' (List.mem_cons_self ..)
          unfold wrap64 at h1 h2; simp only [Nat.add_right_cancel_iff] at e
          have : a = a' := by omega
          rw [this]
        · have := h'.1; simp at this
      · have := h.1; simp at this)
  have c3 : Card (fun I : List Char => I <:+ Rest) 5316 := Card.inl List.length (fun I h => by have := h.length_le; omega) (fun I I' h h' e => by
    rw [List.suffix_iff_eq_drop.1 h, List.suffix_iff_eq_drop.1 h', e])
  exact c1.prod (c2.prod c3)

theorem rn_last {l z q z'} (h : rn (l ++ [3]) [] z = some (q, z')) (h0 : q ≠ []) : ∃ a t, q = a :: a :: t := by
  have key : ∀ {l q0 z}, rn (l ++ [3]) q0 z = some (q, z') → ∃ a t, q = a :: a :: t := by
    intro l; induction l with
    | nil =>
      intro q0 z h
      cases q0 with
      | nil => cases h; exact absurd rfl h0
      | cons a t => cases h; exact ⟨a, t, rfl⟩
    | cons c l ih =>
      intro q0 z h
      rw [List.cons_append] at h; unfold rn at h
      cases e : stp c q0 z with
      | none => rw [e] at h; cases h
      | some s => rw [e] at h; exact ih h
  exact key h

/-- **읽으면서 자라는 되풀이를 도는 풀이는 없다.** pfx 는 거기까지 읽은 앞부분, o 는 그때까지의 출력이다. -/
theorem crowd_false {G : Tile .add g} {V p0 p u v} {pfx o : List Char} (hL : Lp G V p0 p u v) (h60 : (u ++ v).length ≤ 60) (hct : G.CT V p0 (fl u 0) p ∧ G.CT V p (fl v (lnL u 0)) p) {S : Z3 → Prop} (hS : Cl3 G V S) (hs : S (ky p, hd0 (cde (u ++ v)), false))
    (hF : Fm9 pfx) (hpok : ∀ n, 113 ≤ n → n ≤ 116 → pok n (cde u, cde (u ++ v)) = true) (ho : o.length ≤ 1)
    (hrun : ∀ xs, Valid xs → ∀ y, pfx ++ y = inputText xs → ∃ n T, G.Run V n p0 [] y T ∧ Accept xs (o ++ T)) : False := by
  classical
  obtain ⟨c2, A2, hc2, nd2, v2, l2, eq2⟩ := hF
  let n := 872 - A2.length
  let R0 : List Int := rst.take n ++ [-1000]
  let xs : Nat → List Int := fun b => A2 ++ (chs 28 0 b ++ R0)
  have hn : (rst.take n).length = n := by rw [List.length_take, rst_len]; omega
  have hR0 : ∀ v ∈ R0, (-700 ≤ v ∧ v ≤ -100) ∨ (424 ≤ v ∧ v < 1000) ∨ v = -1000 := fun v hv => by
    rcases List.mem_append.1 hv with h | h
    · rcases rst_mem (List.mem_of_mem_take h) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (List.mem_singleton.1 h))
  have hlen : ∀ b, A2.length + (chs 28 0 b ++ R0).length = 901 := fun b => by
    simp only [List.length_append, chs_len, R0, hn, List.length_singleton]; omega
  have hch : ∀ b, ∀ v ∈ chs 28 0 b, 200 ≤ v ∧ v < 424 := fun b v hv => by have := chs_mem _ _ _ _ hv; omega
  have hV : ∀ b, Valid (xs b) := fun b => by
    refine ⟨by simp only [xs, List.length_append] at hlen ⊢; have := hlen b; omega, by simp only [xs, List.length_append] at hlen ⊢; have := hlen b; omega, fun v hv => ?_, ?_⟩
    · rcases List.mem_append.1 hv with h | h
      · have := v2 v h; omega
      · rcases List.mem_append.1 h with h | h
        · have := hch b v h; omega
        · have := hR0 v h; omega
    · refine List.nodup_append.2 ⟨nd2, List.nodup_append.2 ⟨chs_nd _ _ _, List.nodup_append.2 ⟨rst_nd.sublist (List.take_sublist _ _), by simp, fun a ha b hb e => ?_⟩, fun a ha b' hb e => ?_⟩, fun a ha b' hb e => ?_⟩
      · rw [List.mem_singleton.1 hb] at e; have := rst_mem (List.mem_of_mem_take ha); omega
      · have := hch b a ha; have := hR0 b' hb; omega
      · have h1 := v2 a ha
        rcases List.mem_append.1 hb with h | h
        · have := hch b b' h; omega
        · have := hR0 b' h; omega
  have hm : ∀ b, (-1000 : Int) ∈ xs b := fun b => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
  -- 글자를 다 읽을 때까지
  have hu : u.length ≤ 60 := by rw [List.length_append] at h60; omega
  have hc2l : c2.length ≤ 4 ∧ 1 ≤ c2.length ∧ ∀ a ∈ c2, 1 ≤ a ∧ a ≤ 57 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with rfl | rfl | rfl | rfl <;> decide
  let Lc := c2.length + 112
  have hpk := hpok Lc (by show 113 ≤ c2.length + 112; omega) (by show c2.length + 112 ≤ 116; omega)
  unfold pok at hpk
  rw [dcd_cde hu, dcd_cde h60, str_app] at hpk
  simp only [List.drop_left, Bool.and_eq_true] at hpk
  obtain ⟨p1, p2⟩ := hpk
  generalize hmm : Lc - (str u).count 1 = m at p1 p2
  rw [← str_Rp, ← str_app] at p1 p2
  have p1 := Nat.eq_of_beq_eq_true p1
  cases hd : dmr (str (u ++ Rp m v)) [] with
  | none => rw [hd] at p2; cases p2
  | some Q' =>
    rw [hd] at p2
    have mid : ∀ b, ∃ q', Fr (q'.map val) (hd0 (cde (u ++ v))) false ∧ Bd q' ∧ ∀ T n, G.Run V n p0 [] (txt c2 ++ text (chs 28 0 b ++ R0)) T → ∃ n', G.Run V n' p (q'.map val) (text R0) T := fun b => by
      obtain ⟨k1, k2⟩ := cod_nums _ (hch b)
      rw [chs_len] at k1
      have hz : ∀ a ∈ c2 ++ cod (chs 28 0 b), 1 ≤ a ∧ a ≤ 57 := fun a ha => by
        rcases List.mem_append.1 ha with h | h
        · exact hc2l.2.2 a h
        · exact k2 a h
      obtain ⟨q', h1, h2⟩ := dmr_ok (z := c2 ++ cod (chs 28 0 b)) hd .nil hz (by rw [p1, List.length_append, k1]; show c2.length + 112 ≤ _; omega)
      rw [p1, List.drop_eq_nil_of_le (by rw [List.length_append, k1]; show _ ≤ c2.length + 112; omega), rn_str] at h1
      have hch' : Ch (c2 ++ cod (chs 28 0 b)) := fun a ha => by have := hz a ha; omega
      have h3 := runN_ok (rn_run h1).1 nil_sm hch' (text R0)
      have hq0 : q' ≠ [] := fun e => by subst e; cases h2; cases p2
      refine ⟨q', ?_, h3.2.1, fun T n hr => ?_⟩
      · unfold hd0; rw [dcd_cde h60]; split
        · rename_i hl3
          -- 순환이 ㅃ 으로 끝난다
          have hv0 : str v ≠ [] := fun e => by
            have e1 : (str (u ++ Rp m v)).count 1 ≤ 60 := by
              have : str (Rp m v) = [] := by rw [str_Rp, e]; exact List.flatten_eq_nil_iff.2 (fun l hl => (List.mem_replicate.1 hl).2)
              rw [str_app, this, List.append_nil]
              exact Nat.le_trans List.count_le_length (Nat.le_trans (List.length_filter_le _ _) hu)
            have : Lc = c2.length + 112 := rfl
            omega
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
            cases m with
            | zero =>
              have e1 : (str (u ++ Rp 0 v)).count 1 ≤ 60 := by
                have : u ++ Rp 0 v = u := by simp [Rp]
                rw [this]; exact Nat.le_trans List.count_le_length (Nat.le_trans (List.length_filter_le _ _) hu)
              have : Lc = c2.length + 112 := rfl
              omega
            | succ m => rfl⟩
          obtain ⟨l1, hl1⟩ : ∃ l1, str v = l1 ++ [3] := by
            rw [str_app, List.getLast?_append, List.getLast?_eq_some_getLast hv0] at hl3
            have hl3 : (str v).getLast hv0 = 3 := by simpa using hl3
            exact ⟨(str v).dropLast, by rw [← hl3]; exact (List.dropLast_concat_getLast hv0).symm⟩
          have snoc : ∀ (t : Nat) (l : List Nat), Rp (t+1) l = Rp t l ++ l := fun t l => by
            induction t with
            | zero => simp [Rp]
            | succ t ih => rw [Rp_succ, ih, ← List.append_assoc, ← Rp_succ, ih]
          rw [← rn_str, str_app, str_Rp, snoc, hl1, ← List.append_assoc, ← List.append_assoc] at h1
          obtain ⟨a, t, rfl⟩ := rn_last h1 hq0
          exact ⟨val a, t.map val, rfl, by decide, by decide, fun h => nomatch h⟩
        · exact Fr.one (by simpa using hq0)
      · have ctm := hL.many hct.1 hct.2 m
        have e : txt c2 ++ text (chs 28 0 b ++ R0) = txt (c2 ++ cod (chs 28 0 b)) ++ text R0 := by rw [text_app, txt_app, txt_cod, List.append_assoc]
        rw [e] at hr
        obtain ⟨n', _, h4⟩ := ctm.run hL.h0 h3.1 hr
        exact ⟨n', h4⟩
    have hpc := hct.1.lt hL.h0
    -- 상태로 보내기
    have hc : Card (fun b : Nat => b < 8^28) (40 * ((2^64 + 1) * 5316)) := by
      refine Card.rel (card_st (text R0) ?_) (R := fun b c => ∃ n T, G.Run V n c.1 c.2.1 c.2.2 T ∧ Accept (xs b) (o ++ T)) (fun b _ => ?_) (fun b b' c hb hb' h h' => ?_)
      · rw [text_app, List.length_append]; have := text_take n; have : (text [-1000]).length = 6 := by decide
        omega
      · obtain ⟨n1, T, r1, r2⟩ := hrun (xs b) (hV b) _ (eq2 _ (hlen b))
        obtain ⟨q', q1, q2, q3⟩ := mid b
        obtain ⟨n2, r3⟩ := q3 T n1 r1
        have hsg := sg_acc (hV b) (hm b) ho r2
        obtain ⟨n3, p', Q1, I1, d1, d2, d3, d4, d5⟩ := cl3_run hS n2 hpc hs q1 (fun x hx => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx; exact wrap_wrap _) (fun x _ => by
          have := x.valid; have : x.toNat < 1114112 := by
            show x.val.toNat < 1114112
            rcases x.valid with h | h
            · exact Nat.lt_trans h (by decide)
            · exact h.2
          omega) hsg r3
        exact ⟨(p', Q1, I1), ⟨d1, ⟨d2, d3⟩, d4⟩, n3, T, d5, r2⟩
      · obtain ⟨n1, T, r1, r2⟩ := h
        obtain ⟨n2, T', r1', r2'⟩ := h'
        have := veval_det _ _ _ _ _ _ _ _ r1 r1'
        subst this
        have hsub := accept_mem r2 r2' (hV b).2.2.1 (hV b').2.2.1 (by have := hlen b; have := hlen b'; simp only [xs, List.length_append] at *; omega)
        refine chs_inj 28 0 b b' hb hb' fun v hv => ?_
        have h1 := hch b v hv
        rcases List.mem_append.1 (hsub v (List.mem_append_right _ (List.mem_append_left _ hv))) with h | h
        · have := v2 v h; omega
        · rcases List.mem_append.1 h with h | h
          · exact h
          · have := hR0 v h; omega
    have := hc.len (List.range (8^28)) List.nodup_range (fun a ha => List.mem_range.1 ha)
    rw [List.length_range] at this
    exact absurd this (by decide)

end Aheui
#print axioms Aheui.dmr_ok
#print axioms Aheui.crowd_false
