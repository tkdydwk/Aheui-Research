import Loops
/-! # 0 이 섞인 두 배 되풀이
  맨 앞 값의 사본끼리만 더하는 길에서는 큐의 값이 저마다 두 배, 네 배, … 가 될 뿐이다. 숫자 하나만 다른 두 입력은 그동안 같은 길을 가고, 값이 넘쳐 0 이 되기 전에
  같아진다. 큐에 0 이 섞여 있으면 길이 갈라지지만, 갈라지는 곳이 두 입력에서 같다. 그래서 (자리, 맨 앞 사본의 수, 맨 앞이 0 인가, 나머지의 길이)
  만 적은 유한한 그림에서 아는 길 밖으로 나가지 않으면, 두 입력은 영원히 돌거나 같은 것을 출력한다. -/
namespace Aheui
noncomputable section

/-! ### 함수 -/

def fnd (e : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (a, b) :: E => if Nat.beq a e then some b else fnd e E
/-- 상태의 번호: 자리·256 + 사본의 수·16 + 0 인가·8 + 나머지의 길이 -/
def acd (key h : Nat) (z : Bool) (l : Nat) : Nat := 256 * key + (16 * h + (8 * z.toNat + l))
def suc (E : List (Nat × Nat)) (md hz : Bool) (s : Nat) : Option (List Nat) :=
  match ab1 md (s / 256 / 8) (s / 16 % 16) (Nat.beq (s / 8 % 2) 1) (s % 8) with
  | none => none
  | some (f, ng, h, l) =>
    let l := if md then 0 else l
    if !(Nat.ble h 15 && Nat.ble l 7) then none else
    match fnd (ekey (s / 256) f) E with
    | none => none
    | some k => some (if ng then (if !md && Nat.beq l 0 then [] else acd k 1 false (l - 1) :: (if hz then [acd k 1 true (l - 1)] else [])) else [acd k h (Nat.beq (s / 8 % 2) 1) l])
def dfs (E : List (Nat × Nat)) (md hz : Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | _+1, [], _ => true
  | n+1, s :: todo, seen => if seen.any (Nat.beq s) then dfs E md hz n todo seen else match suc E md hz s with | none => false | some ss => dfs E md hz n (ss ++ todo) (s :: seen)

def zp (M x y : Nat) : Bool := (Nat.beq x 0 && Nat.beq y 0) || mtN M x y
def zpL (M : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: t, y :: t' => zp M x y && zpL M t t'
  | _, _ => false
def mOf : Nat → List Nat → List Nat → Nat
  | g, x :: t, y :: t' => mOf (Nat.gcd g (x + 18446744073709551616 - y)) t t'
  | g, _, _ => 64 - Nat.log2 g
def cnt (a b : Nat) : Nat → List Nat → List Nat → Nat
  | n+1, x :: t, y :: t' => if Nat.beq x a && Nat.beq y b then cnt a b n t t' + 1 else 0
  | _, _, _ => 0
/-- 두 실행이 나란하고, 유한한 그림이 아는 길 안에서 닫힌다 -/
def abP (E : List (Nat × Nat)) (key : Nat) (r r' : Run1) : Bool :=
  match r.1, r'.1 with
  | a :: t, b :: t' =>
    let M := mOf 18446744073709551616 (a :: t) (b :: t')
    eqL r.2 r'.2 && Nat.ble M 60 && zp (M + 1) a b && zpL M t t' && (r.2.all fun c => !(Nat.beq (c % 32) 0)) &&
      (let k := cnt a b 2 t t'; let l := t.length - k; let hz := (a :: t).any (Nat.beq 0); let z := Nat.beq a 0
       (Nat.ble l 7 && dfs E false hz 60 [acd key (k + 1) z l] []) || dfs E true hz 60 [acd key (k + 1) z 0] [])
  | _, _ => false
def absc (E : List (Nat × Nat)) (key : Nat) : List Run1 → Bool
  | r :: r' :: rs => abP E key r r' || absc E key (r' :: rs)
  | _ => false

/-! ### 유한한 그림 -/

theorem fnd_mem {e} : ∀ {E b}, fnd e E = some b → (e, b) ∈ E := by
  intro E; induction E with
  | nil => intro b h; cases h
  | cons p E ih =>
    intro b h; obtain ⟨a, b'⟩ := p
    unfold fnd at h
    split at h
    · rename_i h1; cases h; rw [Nat.eq_of_beq_eq_true h1]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- 닫힌 그림 -/
def Clo (E : List (Nat × Nat)) (md hz : Bool) (S : Nat → Prop) : Prop := ∀ s, S s → ∃ ss, suc E md hz s = some ss ∧ ∀ s' ∈ ss, S s'
theorem dfs_ok {E md hz} : ∀ n todo seen, dfs E md hz n todo seen = true → (∀ s ∈ seen, ∃ ss, suc E md hz s = some ss ∧ ∀ s' ∈ ss, s' ∈ seen ∨ s' ∈ todo) →
    ∃ S, Clo E md hz S ∧ (∀ s ∈ todo, S s) ∧ ∀ s ∈ seen, S s := by
  intro n; induction n with
  | zero => intro todo seen h; cases h
  | succ n ih =>
    intro todo seen h hs
    cases todo with
    | nil =>
      refine ⟨fun s => s ∈ seen, fun s hm => ?_, fun _ h => (nomatch h), fun _ h => h⟩
      obtain ⟨ss, h1, h2⟩ := hs s hm
      exact ⟨ss, h1, fun s' h' => (h2 s' h').resolve_right (fun h => nomatch h)⟩
    | cons s todo =>
      unfold dfs at h
      split at h
      · rename_i hm
        have hm : s ∈ seen := by
          obtain ⟨x, h1, h2⟩ := List.any_eq_true.1 hm
          rw [Nat.eq_of_beq_eq_true h2]; exact h1
        obtain ⟨S, h1, h2, h3⟩ := ih todo seen h (fun s1 h1 => by
          obtain ⟨ss, a1, a2⟩ := hs s1 h1
          refine ⟨ss, a1, fun s' h' => ?_⟩
          rcases a2 s' h' with h | h
          · exact .inl h
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inl hm
            · exact .inr h)
        exact ⟨S, h1, fun s1 h' => by rcases List.mem_cons.1 h' with rfl | h'; exact h3 _ hm; exact h2 _ h', h3⟩
      · split at h
        · cases h
        · rename_i ss e
          obtain ⟨S, h1, h2, h3⟩ := ih (ss ++ todo) (s :: seen) h (fun s1 h1 => by
            rcases List.mem_cons.1 h1 with rfl | h1
            · exact ⟨ss, e, fun s' h' => .inr (List.mem_append_left _ h')⟩
            · obtain ⟨ss1, a1, a2⟩ := hs s1 h1
              refine ⟨ss1, a1, fun s' h' => ?_⟩
              rcases a2 s' h' with h | h
              · exact .inl (List.mem_cons_of_mem _ h)
              · rcases List.mem_cons.1 h with rfl | h
                · exact .inl (List.mem_cons_self ..)
                · exact .inr (List.mem_append_right _ h))
          exact ⟨S, h1, fun s1 h' => by
            rcases List.mem_cons.1 h' with rfl | h'
            · exact h3 _ (List.mem_cons_self ..)
            · exact h2 _ (List.mem_append_right _ h'), fun s1 h' => h3 _ (List.mem_cons_of_mem _ h')⟩

theorem acd_dec {k h : Nat} {z : Bool} {l : Nat} (h1 : h ≤ 15) (h2 : l ≤ 7) : acd k h z l / 256 = k ∧ acd k h z l / 16 % 16 = h ∧ Nat.beq (acd k h z l / 8 % 2) 1 = z ∧ acd k h z l % 8 = l := by
  unfold acd
  cases z
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · rw [show (256 * k + (16 * h + (8 * false.toNat + l))) / 8 % 2 = 0 by simp; omega]; rfl
    · simp; omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · rw [show (256 * k + (16 * h + (8 * true.toNat + l))) / 8 % 2 = 1 by simp; omega]; rfl
    · simp; omega

variable {g : List (List Char)}
/-- **닫힌 그림 안에서 나란히 가는 두 입력은 같은 것을 출력한다.** -/
theorem clo_same {G : Tile .add g} {V E md hz S} (hE : EOk G V E) (hc : Clo E md hz S) : ∀ n {n' p h z l M v L R I T T'}, p.c < 5 → S (acd (ky p) h z l) → 1 ≤ h → h ≤ 15 → l ≤ 7 → (md = false → l = L.length + R.length) →
    M ≤ 60 → Okc I → TwZ hz M z v L R → G.Run V n p ((twq h v L R).map Prod.fst) I T → G.Run V n' p ((twq h v L R).map Prod.snd) I T' → T = T' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro n' p h z l M v L R I T T' hp hs h1 h15 h7 hl hM hi hT e e'
    obtain ⟨ss, hs1, hs2⟩ := hc _ hs
    obtain ⟨d1, d2, d3, d4⟩ := acd_dec (k := ky p) (z := z) h15 h7
    unfold suc at hs1
    rw [d1, d2, d3, d4, show ky p / 8 = p.c from ky8 p] at hs1
    cases ha : ab1 md p.c h z l with
    | none => rw [ha] at hs1; cases hs1
    | some a =>
      obtain ⟨f, ng, h', l'⟩ := a
      rw [ha] at hs1; simp only at hs1
      generalize hL0 : (if md = true then 0 else l') = l0 at hs1
      split at hs1
      · cases hs1
      · rename_i hbd
        have hbd : h' ≤ 15 ∧ l0 ≤ 7 := by
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hbd
          exact ⟨Nat.le_of_ble_eq_true hbd.1, Nat.le_of_ble_eq_true hbd.2⟩
        cases hf : fnd (ekey (ky p) f) E with
        | none => rw [hf] at hs1; cases hs1
        | some k =>
          rw [hf] at hs1
          have hs1 := Option.some.inj hs1
          obtain ⟨p', rfl, hcl⟩ := hE.get (fnd_mem hf)
          obtain ⟨Q, I', x1, x2, hi', R1, r1, r2, r3⟩ := twz_op hM hi h1 hl hT ha
          obtain ⟨n1, a1, a2⟩ := G.run_one V hp e
          obtain ⟨n2, _, b2⟩ := G.run_one V hp e'
          rw [x1] at a2; rw [x2] at b2
          obtain ⟨n3, a3, a4⟩ := hcl.2.2.1 _ _ _ _ a2
          obtain ⟨n4, _, b4⟩ := hcl.2.2.1 _ _ _ _ b2
          have hlt : n3 < n := by omega
          rcases r3 with ⟨rfl, rfl⟩ | ⟨rfl, r4, rfl⟩
          · rcases twz_next hT.l r1 with hq | ⟨M', z', v', L', R', c1, c2, c3, c4, c5⟩
            · simp only at a4 b4; rw [hq] at a4; exact veval_det _ _ _ _ _ _ _ _ a4 b4
            · rw [c2] at a4 b4
              have hl2 : md = false → l' = L'.length + R'.length + 1 := fun e => by rw [r2 e, c5]
              have hl3 : md = false → l0 = L'.length + R'.length + 1 := fun e => by subst e; rw [← hL0]; exact hl2 rfl
              have hss : S (acd (ky p') 1 z' (l0 - 1)) := by
                refine hs2 _ ?_
                rw [← hs1]
                have : (!md && Nat.beq l0 0) = false := by
                  cases md with
                  | true => rfl
                  | false => rw [hl3 rfl]; rfl
                simp only [if_true, this, Bool.false_eq_true, if_false]
                cases z' with
                | false => exact List.mem_cons_self ..
                | true => rw [c4 rfl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              exact ih n3 hlt hcl.2.1 hss (Nat.le_refl _) (by decide) (by omega) (fun e => by have := hl3 e; omega) (by omega) hi' c3 a4 b4
          · have hss : S (acd (ky p') h' z l0) := by
              refine hs2 _ ?_
              rw [← hs1]; exact List.mem_cons_self ..
            exact ih n3 hlt hcl.2.1 hss r4 hbd.1 hbd.2 (fun e => by subst e; rw [← hL0]; exact r2 rfl) hM hi' ⟨hT.hd, hT.l, r1⟩ a4 b4

/-! ### 시작 -/

theorem zp_ok {hz M x y} (h : zp M x y = true) (h0 : x = 0 → hz = true) : Mz hz M (val x, val y) := by
  unfold zp at h; rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]; exact .inl ⟨h0 (Nat.eq_of_beq_eq_true h.1), rfl⟩
  · exact .inr (mtN_ok h)
theorem zpL_ok {hz M} : ∀ {t t'}, zpL M t t' = true → (0 ∈ t → hz = true) → ∃ P : List (Nat × Nat), P.map Prod.fst = t ∧ P.map Prod.snd = t' ∧ ∀ p ∈ P, Mz hz M (val p.1, val p.2) := by
  intro t; induction t with
  | nil => intro t' h _; cases t' with | nil => exact ⟨[], rfl, rfl, by simp⟩ | cons _ _ => cases h
  | cons x t ih =>
    intro t' h h0; cases t' with
    | nil => cases h
    | cons y t' =>
      unfold zpL at h; rw [Bool.and_eq_true] at h
      obtain ⟨P, h1, h2, h3⟩ := ih h.2 (fun h => h0 (List.mem_cons_of_mem _ h))
      refine ⟨(x, y) :: P, by simp [h1], by simp [h2], fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact zp_ok h.1 (fun e => h0 (by have e : x = 0 := e; rw [e]; exact List.mem_cons_self ..))
      · exact h3 p hp
theorem cnt_ok {a b} : ∀ n (P : List (Nat × Nat)), cnt a b n (P.map Prod.fst) (P.map Prod.snd) ≤ n ∧ ∃ P', P = List.replicate (cnt a b n (P.map Prod.fst) (P.map Prod.snd)) (a, b) ++ P' := by
  intro n; induction n with
  | zero => intro P; exact ⟨by simp [cnt], P, by simp [cnt]⟩
  | succ n ih =>
    intro P; cases P with
    | nil => exact ⟨by simp [cnt], [], by simp [cnt]⟩
    | cons p P =>
      obtain ⟨x, y⟩ := p
      simp only [List.map_cons, cnt]
      split
      · rename_i h; rw [Bool.and_eq_true] at h
        obtain ⟨h1, P', h2⟩ := ih P
        refine ⟨by omega, P', ?_⟩
        rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2, List.replicate_succ]
        simp only [List.cons_append]; rw [← h2]
      · exact ⟨by omega, (x, y) :: P, by simp⟩

/-- **나란한 두 실행이 닫힌 그림 안에 있으면 같은 것을 출력한다.** -/
theorem abP_ok {G : Tile .add g} {V E p r r' R' n n' T T'} (hE : EOk G V E) (hp : p.c < 5) (h : abP E (ky p) r r' = true) (hR : Okc R') (hz : Ch r.2)
    (e : G.Run V n p (r.1.map val) (txt r.2 ++ R') T) (e' : G.Run V n' p (r'.1.map val) (txt r'.2 ++ R') T') : T = T' := by
  obtain ⟨q, z⟩ := r; obtain ⟨q', z'⟩ := r'
  unfold abP at h
  cases q with
  | nil => cases h
  | cons a t =>
  cases q' with
  | nil => cases h
  | cons b t' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have hzz : z = z' := eqL_ok h1
    subst hzz
    have hM := Nat.le_of_ble_eq_true h2
    generalize mOf 18446744073709551616 (a :: t) (b :: t') = M at h3 h4 hM
    generalize hhz : (a :: t).any (Nat.beq 0) = hz' at h6
    have zm : ∀ x, x ∈ a :: t → x = 0 → hz' = true := fun x hx e => by rw [← hhz]; exact List.any_eq_true.2 ⟨x, hx, by rw [e]; rfl⟩
    obtain ⟨P, rfl, rfl, p3⟩ := zpL_ok (hz := hz') h4 (fun h => zm 0 (List.mem_cons_of_mem _ h) rfl)
    obtain ⟨c1, P', c2⟩ := cnt_ok (a := a) (b := b) 2 P
    generalize cnt a b 2 (P.map Prod.fst) (P.map Prod.snd) = k at c1 c2 h6
    subst c2
    let φ : Nat × Nat → Int × Int := fun p => (val p.1, val p.2)
    have q1 : (a :: (List.replicate k (a, b) ++ P').map Prod.fst).map val = (twq (k+1) (val a, val b) [] (P'.map φ)).map Prod.fst := by
      simp [twq, List.replicate_succ, φ, Function.comp_def]
    have q2 : (b :: (List.replicate k (a, b) ++ P').map Prod.snd).map val = (twq (k+1) (val a, val b) [] (P'.map φ)).map Prod.snd := by
      simp [twq, List.replicate_succ, φ, Function.comp_def]
    have hT : TwZ hz' M (Nat.beq a 0) (val a, val b) [] (P'.map φ) := by
      refine ⟨?_, by simp, fun p hp => ?_⟩
      · cases ea : Nat.beq a 0 with
        | true =>
          have ea := Nat.eq_of_beq_eq_true ea
          rcases zp_ok (hz := hz') h3 (fun e => zm a (List.mem_cons_self ..) e) with h | h
          · exact h
          · exact absurd (by rw [ea]; rfl) (Mt.ne h).1
        | false =>
          rcases zp_ok (hz := hz') h3 (fun e => zm a (List.mem_cons_self ..) e) with h | h
          · unfold zp at h3; rw [ea] at h3; simp only [Bool.false_and, Bool.false_or] at h3; exact mtN_ok h3
          · exact h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
        exact p3 x (List.mem_append_right _ hx)
    have hO : Okc (txt z ++ R') := okc_txt hz h5 hR
    unfold Tile.Run at e e'
    simp only at e e'
    rw [q1] at e; rw [q2] at e'
    rw [Bool.or_eq_true, Bool.and_eq_true] at h6
    have hlen : ((List.replicate k (a, b) ++ P').map Prod.fst).length - k = P'.length := by simp
    rw [hlen] at h6
    rcases h6 with ⟨h7, h8⟩ | h8
    · obtain ⟨S, s1, s2, _⟩ := dfs_ok _ _ _ h8 (fun _ h => nomatch h)
      exact clo_same hE s1 n hp (s2 _ (List.mem_cons_self ..)) (by omega) (by omega) (Nat.le_of_ble_eq_true h7) (fun _ => by simp) hM hO hT e e'
    · obtain ⟨S, s1, s2, _⟩ := dfs_ok _ _ _ h8 (fun _ h => nomatch h)
      exact clo_same hE s1 n hp (s2 _ (List.mem_cons_self ..)) (by omega) (by omega) (by omega) (fun h => nomatch h) hM hO hT e e'

variable {F : Fz} {Ok : List Nat → List Char → List Char → Prop} {X : List (List Nat)} {tl : List Nat} {R' : List Char} {z0 : List Nat}
theorem absc_ok {G : Tile .add g} {V E p rs} (hE : EOk G V E) (hp : p.c < 5) (hB : Lb F Ok z0 X tl R') (h : Alv F Ok X R' z0 (At G V p) true rs) (ha : absc E (ky p) rs = true) : False := by
  obtain ⟨φ, rfl, b⟩ := h
  have hR : Okc R' := fun c hc => hB.okc c (by rw [hB.r]; exact List.mem_append_right _ hc)
  have key : ∀ l : List (List Nat), (∀ x ∈ l, x ∈ X) → l.Nodup → absc E (ky p) (l.map φ) = true → False := by
    intro l; induction l with
    | nil => intro _ _ h; cases h
    | cons x l ih =>
      intro h1 h2 h
      cases l with
      | nil => cases h
      | cons y l =>
        have hn := List.nodup_cons.1 h2
        have h : (abP E (ky p) (φ x) (φ y) || absc E (ky p) ((y :: l).map φ)) = true := h
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · have hx := h1 x (List.mem_cons_self ..)
          have hy := h1 y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          obtain ⟨_, x2, T, ⟨n, x3⟩, x4⟩ := b x hx
          obtain ⟨_, _, T', ⟨n', y3⟩, y4⟩ := b y hy
          have := abP_ok hE hp h hR x2 x3 y3
          subst this
          exact F.dif x y T (hB.z x hx) (hB.z y hy) (fun e => hn.1 (e ▸ List.mem_cons_self ..)) x4 y4
        · exact ih (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) hn.2 h
  exact key X (fun _ h => h) hB.nd ha

end
end Aheui
#print axioms Aheui.absc_ok
