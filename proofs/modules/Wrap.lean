import Post
import Words
/-! # 되풀이에서 0 이 나온 뒤의 탐색으로
  증명서가 없는 되풀이(앞부분 u, 순환 v)는 상수만 두 배 하는 것들이다. 되풀이마다 몇 바퀴 뒤에 0 이 나오는지는 미리 계산해 표 `Tz` 에 적어 두고(k 바퀴 돈 뒤의 큐 q 와 남은 글자 z),
  거기서부터 `srch` 로 배치를 살핀다. 배치를 훑는 `Round` 의 탐색이 되풀이를 찾을 때마다 `tbP` 가 이 일을 한다. -/
namespace Aheui
noncomputable section

inductive Tz where
  | n
  | c (u w k : Nat) (q z : List Nat) (a b : Tz)
def Tz.look (t : Tz) (u w : Nat) (f : List Nat → List Nat → Bool) : Bool :=
  Tz.rec (motive := fun _ => Bool) true (fun u' w' _ q z _ _ a b => bif' (Nat.beq w w') (bif' (Nat.beq u u') (f q z) (bif' (Nat.ble u u') a b)) (bif' (Nat.ble w w') a b)) t
def Tz.list : Tz → List (Nat × Nat × Nat × List Nat × List Nat)
  | .n => []
  | .c u w k q z a b => a.list ++ (u, w, k, q, z) :: b.list

/-- 지나온 자리들의 길: 떠난 자리와 방향에서 다음 자리로 -/
def etab (past : List Ent) (nxt : Nat) : List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun _ => []) (fun e _ ih nxt => Ent.rec (fun key _ uf _ _ _ => (ekey key (Bool.rec true false uf), nxt) :: ih key) e) past nxt
def pst (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (past : List Ent) (key : Nat) (XA XB : List Nat) (Z m F : Nat) (a : Bool) (q z : List Nat) : Bool :=
  svK N XA XB Z m a fun XA XB => srch T N XT 13 XA XB F (etab past key) key false [(q, z)]
def tbP (T : List (List Nat)) (N : List Nat) (XT : List (List Nat)) (t : Tr) (t1 t0 : Tz) : TB := fun past key XA XB Z m F a h' h =>
  bif' (t.has h' h) (bif' (t1.look h' h (pst T N XT past key XA XB Z m F a)) (t0.look h' h (pst T N XT past key XA XB Z m F a)) false) false

/-- 되풀이가 표에 있고, 0 이 나오는 되풀이이면 그 뒤의 탐색이 참이다 -/
def QP (T : List (List Nat)) (N H : List Nat) (XT : List (List Nat)) (t : Tr) (ts : List Tz) (W : Wd) (p0 : Ps) (u v : List Nat) (p : Ps) : Prop :=
  (cde u, cde (u ++ v)) ∈ t.list ∧ ∀ t1 ∈ ts, (∃ k q z, (cde u, cde (u ++ v), k, q, z) ∈ t1.list ∧ ∃ past XA XB F, Bk W p0 past (u ++ v) p ∧ Sv T N H W XA XB F ∧ srch T N XT 13 XA XB F (etab past (ky p)) (ky p) false [(q, z)] = true) ∨
    t1.look (cde u) (cde (u ++ v)) (fun _ _ => false) = true

theorem Tz.look_ok {u w f} : ∀ {t : Tz}, t.look u w f = true → (∃ k q z, (u, w, k, q, z) ∈ t.list ∧ f q z = true) ∨ t.look u w (fun _ _ => false) = true := by
  intro t; induction t with
  | n => intro _; exact .inr rfl
  | c u' w' k q z a b iha ihb =>
    intro h
    have h : (bif' (Nat.beq w w') (bif' (Nat.beq u u') (f q z) (bif' (Nat.ble u u') (a.look u w f) (b.look u w f))) (bif' (Nat.ble w w') (a.look u w f) (b.look u w f))) = true := h
    show _ ∨ (bif' (Nat.beq w w') (bif' (Nat.beq u u') false (bif' (Nat.ble u u') (a.look u w _) (b.look u w _))) (bif' (Nat.ble w w') (a.look u w _) (b.look u w _))) = true
    have go : ∀ x : Bool, (bif' x (a.look u w f) (b.look u w f)) = true → (∃ k' q' z', (u, w, k', q', z') ∈ (Tz.c u' w' k q z a b).list ∧ f q' z' = true) ∨ (bif' x (a.look u w fun _ _ => false) (b.look u w fun _ _ => false)) = true := fun x h => by
      cases x with
      | true => rcases iha h with ⟨k', q', z', h1, h2⟩ | h
                · exact .inl ⟨k', q', z', List.mem_append_left _ h1, h2⟩
                · exact .inr h
      | false => rcases ihb h with ⟨k', q', z', h1, h2⟩ | h
                 · exact .inl ⟨k', q', z', List.mem_append_right _ (List.mem_cons_of_mem _ h1), h2⟩
                 · exact .inr h
    cases e1 : Nat.beq w w' with
    | false => rw [e1] at h; exact go _ h
    | true =>
      rw [e1] at h
      cases e2 : Nat.beq u u' with
      | false => rw [e2] at h; exact go _ h
      | true => rw [e2] at h; rw [Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2]; exact .inl ⟨k, q, z, List.mem_append_right _ (List.mem_cons_self ..), h⟩

section
open Lean Elab Term Meta
/-- 정렬된 `u w k q z` 목록에서 나무를 만든다. q 와 z 는 쉼표로 잇는다(비었으면 `-`). -/
partial def mkTz (a : Array (Nat × Nat × Nat × List Nat × List Nat)) (i j : Nat) : Expr :=
  if i ≥ j then Lean.mkConst ``Tz.n else
    let m := (i + j) / 2
    let r := a[m]!
    let ls (l : List Nat) : Expr := l.foldr (fun x e => mkApp3 (Lean.mkConst ``List.cons [levelZero]) (Lean.mkConst ``Nat) (mkRawNatLit x) e) (mkApp (Lean.mkConst ``List.nil [levelZero]) (Lean.mkConst ``Nat))
    mkAppN (Lean.mkConst ``Tz.c) #[mkRawNatLit r.1, mkRawNatLit r.2.1, mkRawNatLit r.2.2.1, ls r.2.2.2.1, ls r.2.2.2.2, mkTz a i m, mkTz a (m+1) j]
elab "tz_tab% " s:str : term => do
  let ls (x : String) : List Nat := (x.splitOn ",").filterMap String.toNat?
  let rows := (s.getString.splitOn ";").filterMap fun ln => match ln.splitOn " " with
    | [u, w, k, q, z] => some (u.toNat!, w.toNat!, k.toNat!, ls q, ls z)
    | _ => none
  return mkTz rows.toArray 0 rows.length
end

theorem tbP_ok {T : List (List Nat)} {N H : List Nat} {XT t t1 t0 W p0} (hT : TabOk T N H) (hN : N.length = 5) : TbOk T N H W (tbP T N XT t t1 t0) (QP T N H XT t [t1, t0] W p0) p0 := by
  intro len rd h past XA XB Z m F a p o cs u v hn e h
  subst e
  have h := bif_and h
  have h2 := bif_and h.2
  have one : ∀ t1 : Tz, t1.look (cde u) (cde (u ++ v)) (pst T N XT past (ky p) XA XB Z m F a) = true → (∃ k q z, (cde u, cde (u ++ v), k, q, z) ∈ t1.list ∧ ∃ past XA XB F, Bk W p0 past (u ++ v) p ∧ Sv T N H W XA XB F ∧ srch T N XT 13 XA XB F (etab past (ky p)) (ky p) false [(q, z)] = true) ∨
      t1.look (cde u) (cde (u ++ v)) (fun _ _ => false) = true := fun t1 h => by
    rcases Tz.look_ok h with ⟨k, q, z, h1, h2⟩ | h
    · obtain ⟨XA', XB', h3, h4⟩ := sv_ok hT hN hn.st h2
      exact .inl ⟨k, q, z, h1, past, XA', XB', F, hn.bk, h3, h4⟩
    · exact .inr h
  refine ⟨Tr.has_mem h.1, fun t' ht => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact one _ h2.1
  · exact one _ h2.2

/-! ### 되풀이 하나에서의 모순 -/

variable {g : List (List Char)}
theorem path_ct {G : Tile .add g} {V p l q} (h : (G.wd V).Path p l q) : ∀ {q'}, G.CT V p l q' → q = q' := by
  induction h with
  | nil => intro q' h; cases h; rfl
  | cons h1 _ ih => intro q' h; cases h with | cons a b => have := a.1; rw [h1] at this; cases this; exact ih b
theorem etab_ok {G : Tile .add g} {V p0} (hp : p0.c < 5) {past cs p} (h : Bk (G.wd V) p0 past cs p) : G.CT V p0 (fl cs 0) p → EOk G V (etab past (ky p)) := by
  induction h with
  | nil => intro _ x hx; cases hx
  | @cons l cs p p' f hB hf hm ih =>
    intro hc
    rw [fl_app] at hc
    obtain ⟨r, h1, h2⟩ := hc.split
    have := path_ct hB.path h1
    subst this
    have hpc := h1.lt hp
    have h2 : G.CT V p [(p.c, f)] p' := by rw [hf]; exact h2
    intro x hx
    have hx : x ∈ (ekey (ky p) (Bool.rec true false (!f)), ky p') :: etab l (ky p) := hx
    rcases List.mem_cons.1 hx with rfl | hx
    · cases h2 with
      | cons a b => cases b; exact ⟨p, f, _, hpc, by cases f <;> rfl, a⟩
    · exact ih h1 x hx

/-- 표의 한 줄이 옳다: 앞부분 u 뒤에 순환을 k 번 돌면 큐가 q 이고 c 가운데 z 가 남는다. x 는 길에 ㅎ 과 맣 이 없음을 아는 데 쓰는 입력이다. -/
def zok (c x : List Nat) (r : Nat × Nat × Nat × List Nat × List Nat) : Bool :=
  let u := dcd r.1; let v := (dcd r.2.1).drop u.length
  rnH (u ++ v) [] (c ++ x) && (rn (u ++ Rp r.2.2.1 v) [] c == some (r.2.2.2.1, r.2.2.2.2)) && Nat.ble (r.2.2.2.2.length + 1) c.length && (c.drop (c.length - r.2.2.2.2.length) == r.2.2.2.2)

/-- 읽지 않은 글자는 상관없다 -/
theorem rn_cut : ∀ {l q z q' z'}, rn l q z = some (q', z') → ∃ w, z = w ++ z' ∧ rn l q w = some (q', []) := by
  intro l; induction l with
  | nil => intro q z q' z' h; cases h; exact ⟨[], rfl, rfl⟩
  | cons c l ih =>
    intro q z q' z' h
    unfold rn at h
    cases e : stp c q z with
    | none => rw [e] at h; cases h
    | some s =>
      obtain ⟨q1, z1⟩ := s
      rw [e] at h
      obtain ⟨w, hw, h1⟩ := ih h
      have key : ∃ w1, z = w1 ++ z1 ∧ ∀ y, stp c q (w1 ++ y) = some (q1, y) := by
        match c, e with
        | 0, e => cases q with
          | nil => cases e; exact ⟨[], rfl, fun _ => rfl⟩
          | cons a t =>
            have e : (bif Nat.beq a 0 then none else some (t, z)) = some (q1, z1) := e
            cases h0 : Nat.beq a 0 with
            | true => rw [h0] at e; cases e
            | false =>
              rw [h0] at e; cases e
              refine ⟨[], rfl, fun y => ?_⟩
              show (bif Nat.beq a 0 then none else some (_, y)) = _
              rw [h0]; rfl
        | 1, e => cases z with
          | nil => cases e
          | cons a z => cases e; exact ⟨[a], rfl, fun _ => rfl⟩
        | 2, e => rcases q with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> (cases e; exact ⟨[], rfl, fun _ => rfl⟩)
        | 3, e => cases q <;> (cases e; exact ⟨[], rfl, fun _ => rfl⟩)
        | n+4, e => cases e; exact ⟨[], rfl, fun _ => rfl⟩
      obtain ⟨w1, k1, k2⟩ := key
      refine ⟨w1 ++ w, by rw [k1, hw, List.append_assoc], ?_⟩
      unfold rn; rw [k2]; exact h1

variable {F : Fz} {X : List (List Nat)} {tl : List Nat} {R' : List Char}
/-- 앞에 정해진 글자 c 가운데 z 만 남기고 읽은 뒤 남은 글자가 Y 인 실행 -/
def Frm (G : Tile .add g) (V : View2) (p0 : Ps) (c : List Nat) : List Nat → List Char → List Char → Prop := fun z Y T => ∃ c1, c = c1 ++ z ∧ At G V p0 [] (txt c1 ++ Y) T
theorem Frm.mv {G : Tile .add g} {V p0 c a z Y T} (h : (a :: z) <:+ c) (h1 : Frm G V p0 c z Y T) : Frm G V p0 c (a :: z) (Char.ofNat a :: Y) T := by
  obtain ⟨c1, rfl, h1⟩ := h1
  obtain ⟨w, e⟩ := h
  have : c1 = w ++ [a] := by
    have : (w ++ [a]) ++ z = c1 ++ z := by simpa using e
    exact (List.append_cancel_right this).symm
  subst this
  exact ⟨w, by simp, by simpa [txt] using h1⟩
theorem qp_false {T : List (List Nat)} {N H : List Nat} {G : Tile .add g} {V p0 u v p c x k q z} (hT : TabOk T N H) (hl : ∀ r, r < 20 → (nth [] T r).length = 5) (hN : N.length = 5) (hB : Lb F (Frm G V p0 c) z X tl R') (hc : Ch c) (hx : F.Z x)
    (hL : Lp G V p0 p u v) (h60 : (u ++ v).length ≤ 60) (hlive : G.Live V F p0 c) (hemp : ∀ k z, z.length < c.length → z <:+ c → (k.s = 1 ∨ k.s = 2) → (∀ Y T, Frm G V p0 c z Y T → ∃ n, veval wrap64 g n k 21 [] Y = some T) → False)
    (hz : zok c x (cde u, cde (u ++ v), k, q, z) = true) {past XA XB Fm} (hb : Bk (G.wd V) p0 past (u ++ v) p) (hS : Sv T N H (G.wd V) XA XB Fm)
    (hs : srch T N (X.map fun x => x ++ tl) 13 XA XB Fm (etab past (ky p)) (ky p) false [(q, z)] = true) : False := by
  have hu : u.length ≤ 60 := by rw [List.length_append] at h60; omega
  unfold zok at hz
  rw [dcd_cde hu, dcd_cde h60, str_app] at hz
  simp only [List.drop_left, Bool.and_eq_true] at hz
  obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := hz
  have z2 : rn (str u ++ Rp k (str v)) [] c = some (q, z) := by simpa using z2
  have z3 := Nat.le_of_ble_eq_true z3
  have zs : z <:+ c := by have := beq_list z4; rw [← this]; exact List.drop_suffix _ _
  obtain ⟨ct1, ct2⟩ := hL.ct hc hlive hx (by rw [str_app]; exact z1)
  have ctk := hL.many ct1 ct2 k
  have hrun : rn (u ++ Rp k v) [] c = some (q, z) := by
    rw [← rn_str, str_app, str_Rp]; exact z2
  have hE : EOk G V (etab past (ky p)) := etab_ok hL.h0 hb (by rw [fl_app]; exact ct1.app ct2)
  have base := runN_ok (rn_run hrun).1 nil_sm hc []
  have ha : Alv F (Frm G V p0 c) X R' z (At G V p) false [(q, z)] := ⟨q, z, rfl, base.2.1, ⟨base.2.2, List.suffix_refl _⟩, fun Y T ⟨c1, e, n, t1⟩ => by
    obtain ⟨w, e2, h2⟩ := rn_cut hrun
    have : c1 = w := List.append_cancel_right (e.symm.trans e2)
    subst this
    obtain ⟨n', _, h3⟩ := ctk.run hL.h0 (runN_ok (rn_run h2).1 nil_sm (fun a ha => hc a (by rw [e]; exact List.mem_append_left _ ha)) Y).1 t1
    exact ⟨n', h3⟩⟩
  exact srch_ok (z0 := z) hT hl hN hB (fun k' z' h1 h2 h3 => hemp k' z' (by have := h1.length_le; omega) (h1.trans zs) h2 h3) 13 hS hE (ct1.lt hL.h0) ha hs

end
end Aheui
#print axioms Aheui.tbP_ok
#print axioms Aheui.qp_false
