import Close
import Feed
import Plus
import Crowd
import Rest
/-! # 7자 풀이에서 모순까지 (다)
  표와 계산의 결론(`Tabs`)을 가정으로 두고 모순을 끌어낸다. `상` 을 처음 만난 뒤 빈 큐로 `밯` 에 온 자리에서 배치를 하나 잡으면, 탐색에 따라 표에 있는 되풀이를 돈다.
  되풀이는 앞에 정해진 글자 c(없거나 `⏎` 이거나 `9⏎`)에 따라 증명서로 없애거나, 0 이 나온 뒤까지 살피거나, 입력의 수를 센다.
  도중에 큐가 비면 읽은 글자를 앞부분에 넣고 다시 시작한다. -/
namespace Aheui
variable {src : List Char} {g : List (List Char)}

/-- 앞부분 pfx 를 읽고 o 를 찍은 뒤 빈 큐로 k 에 있다: 뒤에 무엇이 오든 옳은 실행이 여기서 이어진다 -/
structure Rea (g : List (List Char)) (k : Ctl) (pfx o : List Char) : Prop where
  s : k.s = 1 ∨ k.s = 2
  o1 : o.length ≤ 1
  run : ∀ xs, Valid xs → ∀ y, pfx ++ y = inputText xs → ∃ n T, veval wrap64 g n k 21 [] y = some T ∧ Accept xs (o ++ T)

/-- 되풀이 (u, w) 를 없앨 까닭 -/
def Why (L : List (List Nat)) (ps : List (Nat × Nat)) (c : List Nat) (tz : Tz) (u w : Nat) : Prop :=
  let u' := dcd u; let v' := (dcd w).drop u'.length
  (∃ cr : Crt, cr.chk L c u' v' = true) ∨ (∃ cr : Crx, cr.chk L c u' v' = true) ∨
  (c ≠ [] ∧ (u, w) ∈ ps ∧ rnH (u' ++ v') [] (c ++ L.getD 0 []) = true ∧ ∀ n, 113 ≤ n → n ≤ 116 → pok n (u, w) = true) ∨ (c ≠ [] ∧ tz.look u w (fun _ _ => false) = false)

/-- 표와 계산의 결론 -/
structure Tabs (T : List (List Nat)) (N H : List Nat) (L : List (List Int)) (X : List (List Nat)) (t : Tr) (ps : List (Nat × Nat)) (t1 t0 : Tz) : Prop where
  hT : TabOk T N H
  hl : ∀ r, r < 20 → (nth [] T r).length = 5
  hN : N.length = 5
  hS : SideOk T
  out : ∀ W p0 s a, W.Ok → a < 3 → Stt W p0 s a → Out W (fun u v p => QP T N H (X.map fun x => x ++ cod [200, 202, 204]) t [t1, t0] W p0 u v p ∧ QR T N H ps W p0 u v p) p0
  lib : libOk L = true
  xL : ∀ x ∈ X, x ∈ L.map cod
  xnd : X.Nodup
  xne : X ≠ []
  w2 : ∀ u w, (u, w) ∈ t.list → Why (L.map cod) ps [] .n u w
  w1 : ∀ u w, (u, w) ∈ t.list → Why (L.map cod) ps [10] t1 u w
  w0 : ∀ u w, (u, w) ∈ t.list → Why (L.map cod) ps [57, 10] t0 u w
  z1 : ∀ r ∈ t1.list, zok [10] ((L.map cod).getD 0 []) r = true
  z0 : ∀ r ∈ t0.list, zok [57, 10] ((L.map cod).getD 0 []) r = true
  l0 : L.getD 0 [] ∈ L ∧ (L.map cod).getD 0 [] = cod (L.getD 0 [])

/-- 목록 L 이 갖추어야 할 것: 첫 둘은 첫 숫자만 다르고 1 이 없는 것이 하나 있다 -/
def srcOk (L : List (List Int)) : Bool :=
  L.contains [955, 553, 377, 737, 797] && L.contains [155, 553, 377, 737, 797] && L.all fun ns => (cod ns).all (fun a => decide (1 ≤ a ∧ a ≤ 57)) && decide (17 ≤ (cod ns).length)

theorem Jt.srcs {p c0 neg A C} (J : Jt p c0 neg A C) {L} (hL : libOk L = true) (h2 : srcOk L = true) (o ho) {c} (hc : c = [] ∨ c = [10] ∨ c = [57, 10]) : ∃ b, Src (J.fz hL o ho) c b := by
  unfold srcOk at h2
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨hx, hy⟩, hall⟩ := h2
  have vc : ∀ a ∈ c, Vk true 0 a := by
    have : ∀ c ∈ ([[], [10], [57, 10]] : List (List Nat)), ∀ a ∈ c, 1 ≤ a ∧ a ≤ 57 * 2^0 ∧ (true = true → a % 10 = 0 ∨ 51 ≤ a) := by decide
    exact fun a ha => this c (by simpa using hc) a ha
  have vb : ∀ a ∈ cod [955, 553, 377, 737, 797], Vk true 0 a := by
    have : ∀ a ∈ cod [955, 553, 377, 737, 797], 1 ≤ a ∧ a ≤ 57 * 2^0 ∧ (true = true → a % 10 = 0 ∨ 51 ≤ a) := by decide +kernel
    exact this
  refine ⟨cod [955, 553, 377, 737, 797], ⟨⟨_, hx, rfl⟩, fun a ha => ?_, ?_, ⟨57, 49, (cod [955, 553, 377, 737, 797]).tail, by decide, ⟨_, hx, by decide +kernel⟩, ⟨_, hy, by decide +kernel⟩⟩, fun a ha => ?_⟩⟩
  · rcases List.mem_append.1 ha with h | h
    · exact vc a h
    · exact vb a h
  · rintro _ ⟨ns, hn, rfl⟩
    refine ⟨fun a ha => ?_, (hall ns hn).2⟩
    rcases List.mem_append.1 ha with h | h
    · exact ⟨(vc a h).1, (vc a h).2.1, fun e => by cases e⟩
    · have := (hall ns hn).1 a h
      exact ⟨this.1, by simpa using this.2, fun e => by cases e⟩
  · have := (okc_text (C ++ [-1000]) a ha).1
    intro e; rw [e] at this; exact this rfl

/-- **앞에 정해진 글자가 c 인 자리에서는 옳은 풀이가 이어질 수 없다.** 도중에 큐가 비는 경우는 가정 `hrec` 가 맡는다. -/
theorem core {T N H L X t ps t1 t0} (B : Tabs T N H L X t ps t1 t0) (hs2 : srcOk L = true) (G : Tile g) (hok : ∀ k, Okay [.add] (fetch g k)) {k pfx o c neg A C} (J : Jt pfx c neg A C)
    (hF : c = [] ∨ (Fm9 pfx ∧ ∃ C', C = [200, 202, 204] ++ C')) (hr : Rea g k pfx o) (hrec : ∀ j k', 1 ≤ j → j ≤ c.length → Rea g k' (pfx ++ txt (c.take j)) o → False) : False := by
  have hL := B.lib
  let F := J.fz hL o hr.o1
  have hc3 : c = [] ∨ c = [10] ∨ c = [57, 10] := J.c3.imp id fun h => h.imp id And.left
  obtain ⟨b, hS⟩ := J.srcs hL hs2 o hr.o1 hc3
  -- 모든 입력에서 k 부터의 실행
  have live0 : ∀ z, F.Z z → ∃ n T, veval wrap64 g n k 21 [] (txt (c ++ z) ++ F.R) = some T ∧ F.Ans z T := by
    rintro _ ⟨ns, hn, rfl⟩
    obtain ⟨q1, q2, _, _⟩ := libOk_1 hL hn
    obtain ⟨v, t, rfl⟩ : ∃ v t, ns = v :: t := by cases ns with | nil => cases q1 | cons v t => exact ⟨v, t, rfl⟩
    have e3 := J.eq v t (q2 v (List.mem_cons_self ..)).1 (by simpa using q1)
    obtain ⟨n, T, e, hacc⟩ := hr.run _ (J.valid hL hn) _ e3
    exact ⟨n, T, e, _, hn, rfl, hacc⟩
  obtain ⟨n, T0, h1, h2⟩ := live0 b hS.hb
  rcases empty_runA hok _ _ _ _ hr.s h1 with e | ⟨k', a1, a2, a3⟩
  · subst e
    obtain ⟨_, _, e, _⟩ := F.sg _ _ hS.hb h2
    cases e
  obtain ⟨V, p0, s, a, ha, hst, he⟩ := G.start a1 a2
  have hc1 : p0.c = 1 := by match a, ha, hst with | 0, _, h => rw [h.2] | 1, _, h => rw [h.2] | 2, _, h => rw [h.2]
  have conv : ∀ n i T, veval wrap64 g n k 21 [] i = some T → ∃ n', G.Run V n' p0 [] i T := fun n i T h => by
    obtain ⟨n', _, h3⟩ := a3 _ _ _ h; exact ⟨n', (he ..).symm.trans h3⟩
  have live : G.Live V F p0 c := fun z hz => by
    obtain ⟨n, T, h1, h2⟩ := live0 z hz
    obtain ⟨n', h3⟩ := conv _ _ _ h1
    exact ⟨n', T, h3, h2⟩
  have hch : Ch c := fun a ha => by
    have : ∀ c ∈ ([[], [10], [57, 10]] : List (List Nat)), ∀ a ∈ c, a < 1000 := by decide
    exact this c (by simpa using hc3) a ha
  have rec' : ∀ j k', 1 ≤ j → j ≤ c.length → (k'.s = 1 ∨ k'.s = 2) → (∀ n Y T, G.Run V n p0 [] (txt (c.take j) ++ Y) T → ∃ n', veval wrap64 g n' k' 21 [] Y = some T) → False := fun j k' h1 h2 h3 h4 =>
    hrec j k' h1 h2 ⟨h3, hr.o1, fun xs hv y hy => by
      rw [List.append_assoc] at hy
      obtain ⟨n, T, e, hacc⟩ := hr.run xs hv _ hy
      obtain ⟨n1, e1⟩ := conv _ _ _ e
      obtain ⟨n2, e2⟩ := h4 _ _ _ e1
      exact ⟨n2, T, e2, hacc⟩⟩
  refine out_false G V hS hc1 live (B.out _ _ _ _ (G.wd_ok V) ha hst) (fun u v p hp h60 hQ => ?_) rec'
  obtain ⟨hQP, hQR⟩ := hQ
  have hu : u.length ≤ 60 := by rw [List.length_append] at h60; omega
  have hLib : Lib F (L.map cod) := ⟨fun x hx => by obtain ⟨ns, h, rfl⟩ := List.mem_map.1 hx; exact ⟨ns, h, rfl⟩, okc_text _⟩
  have hx0 : F.Z ((L.map cod).getD 0 []) := ⟨_, B.l0.1, B.l0.2⟩
  -- 0 이 나오는 되풀이
  have zero : ∀ {tz : Tz}, c ≠ [] → tz ∈ [t1, t0] → (∀ r ∈ tz.list, zok c ((L.map cod).getD 0 []) r = true) → tz.look (cde u) (cde (u ++ v)) (fun _ _ => false) = false → False := fun {tz} hne hm hz hlk => by
    rcases hQP.2 tz hm with ⟨k1, q, z, h1, past, XA, XB, Fm, h2, h3, h4⟩ | h
    · obtain ⟨_, C', hC'⟩ := hF.resolve_left hne
      have hzc : z <:+ c := by
        have := hz _ h1
        unfold zok at this; simp only [Bool.and_eq_true] at this
        have := beq_list this.2; rw [← this]; exact List.drop_suffix _ _
      have hB : Lb F (Frm G V p0 c) z X (cod [200, 202, 204]) (text (C' ++ [-1000])) := by
        refine ⟨fun x hx => ?_, fun a z1 Y T h5 h6 => Frm.mv (h5.trans hzc) h6, fun x hx => ?_, B.xnd, B.xne, ?_, by unfold Ch; decide +kernel, okc_text _⟩
        · obtain ⟨n, T, e1, e2⟩ := live x (hLib.z x (B.xL x hx))
          exact ⟨T, ⟨c, by simp, n, by rw [← List.append_assoc, ← txt_app]; exact e1⟩, e2⟩
        · exact hLib.z x (B.xL x hx)
        · show text (C ++ [-1000]) = _
          rw [hC', List.append_assoc, text_app, txt_cod]
      refine qp_false B.hT B.hl B.hN hB hch hx0 hp h60 live (fun k2 z' h5 h6 h7 h8 => ?_) (hz _ h1) h2 h3 h4
      obtain ⟨w, hw⟩ := h6
      have ew : c.take (c.length - z'.length) = w := by rw [← hw]; simp
      exact rec' (c.length - z'.length) k2 (by omega) (by omega) h7 (fun n Y T h => h8 Y T ⟨w, hw.symm, n, by rw [← ew]; exact h⟩)
    · rw [h] at hlk; cases hlk
  have why : Why (L.map cod) ps c (if c = [10] then t1 else t0) (cde u) (cde (u ++ v)) := by
    rcases hc3 with e | e | e
    · subst e
      rcases B.w2 _ _ hQP.1 with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd rfl h.1
      · exact absurd rfl h.1
    · subst e; exact B.w1 _ _ hQP.1
    · subst e; exact B.w0 _ _ hQP.1
  unfold Why at why
  rw [dcd_cde hu, dcd_cde h60, str_app] at why
  simp only [List.drop_left] at why
  rcases why with ⟨cr, h⟩ | ⟨cr, h⟩ | ⟨hne, h1, h2, h3⟩ | ⟨hne, h⟩
  · exact chk_false hp hLib hch live h
  · exact crx_false hp hLib hch live h
  · -- 입력의 수를 센다
    obtain ⟨past, XA, XB, Fm, g1, g2, g3⟩ := hQR h1
    obtain ⟨n1, T1, r1, r2⟩ := live _ hx0
    have hfine := rnH_fine F.R (l := u ++ v) (by rw [str_app]; exact h2) nil_sm (hch.app (F.ch _ hx0)) (.inr hp.hd)
    have hlt : LT G V p0 (fl (u ++ v) 0) p := lt_of G V (by rw [fl_app]; exact hp.p1.app hp.p2) hp.h0 hfine r1 (F.sg _ _ hx0 r2)
    have hct := hp.ct hch live hx0 (by rw [str_app]; exact h2)
    obtain ⟨S, s1, s2, _⟩ := clz_ok B.hT B.hl B.hN B.hS 200 g2 (etab_ln hp.h0 g1 hlt) (D := []) (seen := []) (fun _ h => by cases h) (fun s hs => by
      rw [List.mem_singleton.1 hs]; exact ⟨p, hct.1.lt hp.h0, rfl⟩) (fun _ h => by cases h) g3
    refine crowd_false hp h60 hct s1 (s2 _ (List.mem_singleton.2 rfl)) (hF.resolve_left hne).1 h3 hr.o1 fun xs hv y hy => ?_
    obtain ⟨n, T, e, hacc⟩ := hr.run xs hv y hy
    obtain ⟨n', e'⟩ := conv _ _ _ e
    exact ⟨n', T, e', hacc⟩
  · by_cases hc10 : c = [10]
    · rw [if_pos hc10] at h
      exact zero hne (List.mem_cons_self ..) (by rw [hc10]; exact B.z1) h
    · rw [if_neg hc10] at h
      have : c = [57, 10] := by rcases hc3 with e | e | e; exact absurd e hne; exact absurd e hc10; exact e
      exact zero hne (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by rw [this]; exact B.z0) h

/-- **`다` 를 쓰는 7자 풀이는 없다.** 표와 계산의 결론 `Tabs` 를 가정한다. 걸음 제한은 없다. -/
theorem no_add_of {T N H L X t ps t1 t0} (B : Tabs T N H L X t ps t1 t0) (hs2 : srcOk L = true) (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : ¬ Uses src .add := by
  intro hs
  have P := plus_of h h7 hs
  obtain ⟨G⟩ := P.tile
  obtain ⟨a, ha, ⟨o0, k, w, ho, h5, h6, _, hR, hz⟩, hres⟩ := soon_pick h h7 (fun r c ch h h' => P.no_nop h h') P.okay
  obtain ⟨p, o, e1, hp⟩ := rch_prefix P.okay hR
  have e2 : p ++ (w ++ text (bl 378 66 (a / 6^66))) = hd9 ++ text (bl 444 0 a) := by
    have e3 : (p ++ (w ++ text (bl 378 66 (a / 6^66)))) ++ (yy ++ fin1) = (hd9 ++ text (bl 444 0 a)) ++ (yy ++ fin1) := by
      rw [← inp_split ha, ← inp1, e1]; simp
    exact List.append_cancel_right e3
  -- 앞부분의 출력은 한 글자 이하이다
  have ho2 : o.length ≤ 1 := by
    obtain ⟨n, T, e, _⟩ := solve_veval h P.okay _ (valid_ba a 1000 (.inl rfl))
    rw [inp1, inp_split ha] at e
    obtain ⟨m, T', f1, f2⟩ := hz _ _ _ e
    rw [← e2, List.append_assoc] at e
    obtain ⟨m', T2, f3, f4⟩ := hp _ _ _ e
    have := veval_det _ _ _ _ _ _ _ _ f1 f3
    subst this
    rw [← List.append_cancel_right (f2.symm.trans f4)]; exact ho
  have hr : Rea (rows src) k p o := ⟨by omega, ho2, fun xs hv y hy => by
    obtain ⟨n, T, e, hacc⟩ := solve_veval h P.okay _ hv
    rw [← hy] at e
    obtain ⟨m, T', f1, f2⟩ := hp _ _ _ e
    exact ⟨m, T', f1, by rw [← f2]; exact hacc⟩⟩
  -- 앞에 정해진 글자가 없으면 끝난다
  have c0 : ∀ {k p neg A C}, Jt p [] neg A C → Rea (rows src) k p o → False := fun J hr => core B hs2 G P.okay J (.inl rfl) hr fun j _ h1 h2 => by simp at h2; omega
  -- 줄바꿈만 정해져 있으면, 큐가 비었을 때는 줄바꿈까지 읽은 것이다
  have c1 : ∀ {k p neg A C}, Jt p [10] neg A C → Fm9 p ∧ (∃ C', C = [200, 202, 204] ++ C') → Rea (rows src) k p o → False := fun {k p neg A C} J hF hr => core B hs2 G P.okay J (.inr hF) hr fun j k' h1 h2 hr' => by
    have hj : j = 1 := by simp at h2; omega
    subst hj
    refine c0 (p := p ++ txt [10]) (neg := neg) (A := A) (C := C) ⟨.inl rfl, J.nd, J.vals, J.len, fun n t h1 h2 => ?_⟩ hr'
    rw [← J.eq n t h1 h2, List.append_assoc, ← List.append_assoc (txt [10]), ← txt_app]; rfl
  obtain ⟨c, neg, A, C, J, hF⟩ := feed_of ha hres e2
  rcases J.c3 with rfl | rfl | ⟨rfl, rfl⟩
  · exact c0 J hr
  · exact c1 J (hF.resolve_left (by simp)) hr
  · -- 아무것도 읽지 않았다
    refine core B hs2 G P.okay J (.inr (hF.resolve_left (by simp))) hr fun j k' h1 h2 hr' => ?_
    have hj : j = 1 ∨ j = 2 := by simp at h2; omega
    rcases hj with rfl | rfl
    · exact c1 feed_9.1 feed_9.2 hr'
    · refine c0 (p := [] ++ txt [57, 10]) (neg := neg) (A := A) (C := C) ⟨.inl rfl, J.nd, J.vals, J.len, fun n t h1 h2 => ?_⟩ hr'
      rw [← J.eq n t h1 h2, List.append_assoc, ← List.append_assoc (txt [57, 10]), ← txt_app]; rfl

end Aheui
#print axioms Aheui.no_add_of
