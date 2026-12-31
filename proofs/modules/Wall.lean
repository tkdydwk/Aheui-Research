import Near
/-! # 칸막이: 산술이 `타` 뿐일 때 자유로운 글자가 지나가는 법
  입력의 글자 몇 개를 두 값 가운데 아무것이나 되게 한다(`Fam`). 큐의 값은 늘 상수이거나 ±x + c (x 는 자유로운 글자 하나)이다.
  * 자유로운 글자를 잃거나, 둘을 합치거나, 찍으면 모순이다. 그래서 자유로운 글자는 맨 앞을 지날 때 상수 하나와 만나 그것을 없앤다.
  * `ㅊ` 이 자유로운 글자를 보면 0 아닌 쪽으로 간다고 해도 된다. 0 이 될 수 있는 것은 상수가 48 넘게 쌓였을 때뿐이고, 그때는 그 글자를 정해 버린다(`burn`).
  여기서는 명령 하나의 움직임(`step`)까지 한다. -/
namespace Aheui.Wall

/-! ### 자리만 보는 움직임 -/

/-- 찍은 글자 수 b, 자리 k, 맨 앞 값의 여벌 수 j, 맨 앞 값이 0 이 아닌가 c -/
structure Pt where
  b : Nat
  k : Ctl
  j : Nat
  c : Bool

/-- 값이 모자라지 않을 때의 명령 하나. 끝의 수는 (큐에 있는 서로 다른 값의 수) − (읽은 글자 수) 가 느는 양이다. 맨 앞의 값이 바뀌면 c 는 아무것이나 된다. -/
inductive Sl (g : List (List Char)) : Pt → Pt → Int → Prop where
  | st {b k j c} : fetch g k = .nop ∨ fetch g k = .readChr ∨ fetch g k = .sel 21 → Sl g ⟨b, k, j, c⟩ ⟨b, next g k true, j, c⟩ 0
  | du {b k j c} : fetch g k = .dup → Sl g ⟨b, k, j, c⟩ ⟨b, next g k true, j+1, c⟩ 0
  | po {b k j c} : fetch g k = .pop → Sl g ⟨b, k, j+1, c⟩ ⟨b, next g k true, j, c⟩ 0
  | p0 {b k c c'} : fetch g k = .pop → Sl g ⟨b, k, 0, c⟩ ⟨b, next g k true, 0, c'⟩ (-1)
  | br {b k j c} : fetch g k = .br → Sl g ⟨b, k, j+1, c⟩ ⟨b, next g k c, j, c⟩ 0
  | b0 {b k c c'} : fetch g k = .br → Sl g ⟨b, k, 0, c⟩ ⟨b, next g k c, 0, c'⟩ (-1)
  | pr {b k j c} : fetch g k = .printChr → Sl g ⟨b, k, j+1, c⟩ ⟨b+1, next g k true, j, c⟩ 0
  | r0 {b k c c'} : fetch g k = .printChr → Sl g ⟨b, k, 0, c⟩ ⟨b+1, next g k true, 0, c'⟩ (-1)
  | a2 {b k j c} : fetch g k = .sub → Sl g ⟨b, k, j+2, c⟩ ⟨b, next g k true, j, c⟩ 1
  | a1 {b k c c'} : fetch g k = .sub → Sl g ⟨b, k, 1, c⟩ ⟨b, next g k true, 0, c'⟩ 0
  | a0 {b k c c'} : fetch g k = .sub → Sl g ⟨b, k, 0, c⟩ ⟨b, next g k true, 0, c'⟩ (-1)

/-- 둘째 글자를 찍기 전에, 서로 다른 두 값이 `타` 에서 만날 수 있다. 자유로운 글자는 이렇게만 맨 앞을 지난다. -/
inductive Alive (g : List (List Char)) : Pt → Prop where
  | here {b k c} : fetch g k = .sub → b ≤ 1 → Alive g ⟨b, k, 0, c⟩
  | go {x y u} : Sl g x y u → Alive g y → Alive g x

/-- 나올 수 있는 상태. 값이 하나 이하이면 어느 자리에서나 새로 시작한다. -/
inductive Vis (g : List (List Char)) : Pt → Prop where
  | st {b k c} : Reach g k → Vis g ⟨b, k, 0, c⟩
  | go {x y u} : Vis g x → Sl g x y u → Vis g y

/-- **서로 다른 값의 수가 읽은 글자 수를 B 보다 많이 넘지 않는다.** Φ 는 거기서부터 더 늘 수 있는 양이다. 맨 앞의 값이 한 번뿐일 때만 B 이하이면 된다. -/
structure Room (g : List (List Char)) (B : Int) (Φ : Pt → Int) : Prop where
  rs : ∀ x, Vis g x → Alive g x → 0 ≤ Φ x ∧ (x.j = 0 → Φ x ≤ B)
  go : ∀ x y u, Vis g x → Sl g x y u → Alive g y → Φ y + u ≤ Φ x

/-! ### 입력 -/

/-- i 번째로 읽는 값. 다 읽었으면 -1 이다. -/
def rdc (l : List Char) (i : Nat) : Int := match l[i]? with | some c => (c.toNat : Int) | none => -1
def bit (b : Bool) : Int := if b then 1 else 0
theorem bit_rng (b) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> decide

/-- 자유로운 글자가 있는 입력. y 는 자유로운 글자의 값을, e 는 맨 뒤에 -1000 이 있는지를 고른다. -/
structure Fam where
  inp : (Nat → Bool) → Bool → List Char
  Ac : (Nat → Bool) → Bool → List Char → Prop
  Fr : Nat → Prop
  i1 : Nat
  v : Nat → Int
  kk : Nat → Int
  free : ∀ {i}, Fr i → i < i1 ∧ 48 ≤ v i ∧ v i ≤ 56 ∧ ∀ y e, rdc (inp y e) i = v i + bit (y i)
  con : ∀ {i}, i < i1 → ¬ Fr i → 0 ≤ kk i ∧ kk i ≤ 57 ∧ ∀ y e, rdc (inp y e) i = kk i
  late : ∀ {i}, i1 ≤ i → ∀ y y' e, rdc (inp y e) i = rdc (inp y' e) i
  apart : ∀ {y y' e T}, Ac y e T → Ac y' e T → ∀ i, Fr i → y i = y' i
  one : ∀ {y T}, Ac y true T → ∃ r, T = '-' :: '1' :: r
  two : ∀ {y T}, Ac y false T → ∃ d r, T = '-' :: d :: r ∧ d ≠ '1'

inductive Da where
  | con (c : Int)
  | fr (i : Nat) (p c : Int)
  | lt (i : Nat)

variable {W : Fam} {g : List (List Char)}

def Da.val (W : Fam) (y : Nat → Bool) (e : Bool) : Da → Int
  | .con c => c
  | .fr i p c => p * rdc (W.inp y e) i + c
  | .lt i => rdc (W.inp y e) i
def Da.mag : Da → Nat | .con c => c.natAbs | .fr _ _ c => c.natAbs | .lt _ => 0
def Da.id : Da → List Nat | .fr i _ _ => [i] | _ => []
/-- 이미 읽은 앞부분의 값이다. -/
def Da.old : Da → Prop | .lt _ => False | _ => True
/-- 0 이 아닌가. 자유로운 글자는 아니라고 친다. -/
def Da.cls : Da → Bool | .con c => decide (c ≠ 0) | .fr .. => true | .lt _ => false
def ids (L : List Da) : List Nat := L.flatMap Da.id
def nV (L : List Da) : Nat := (ids L).length
def Ps : List Da → Nat | [] => 0 | d :: L => d.mag + Ps L
def hc : List Da → Bool | [] => false | d :: _ => d.cls

theorem ids_app (a b) : ids (a ++ b) = ids a ++ ids b := by simp [ids]
theorem ids_cons (d L) : ids (d :: L) = d.id ++ ids L := by simp [ids]
theorem nV_app (a b) : nV (a ++ b) = nV a + nV b := by simp [nV, ids_app]
theorem nV_cons (d L) : nV (d :: L) = d.id.length + nV L := by simp [nV, ids_cons]
theorem nV_nil : nV [] = 0 := rfl
theorem Ps_app (a b) : Ps (a ++ b) = Ps a + Ps b := by
  induction a with
  | nil => simp [Ps]
  | cons d a ih => simp only [List.cons_append, Ps, ih]; omega
theorem id_le (d : Da) : d.id.length ≤ 1 := by cases d <;> simp [Da.id]
theorem nV_le (L) : nV L ≤ L.length := by
  induction L with
  | nil => simp [nV_nil]
  | cons d L ih => rw [nV_cons]; have := id_le d; simp; omega

/-- 실제 큐. 맨 앞의 값은 여벌이 j 개 있다. -/
def Qv (W : Fam) (y : Nat → Bool) (e : Bool) (j : Nat) : List Da → List Int
  | [] => []
  | a :: r => List.replicate j (a.val W y e) ++ (a :: r).map (Da.val W y e)
theorem Qv_zero {y e} (L) : Qv W y e 0 L = L.map (Da.val W y e) := by cases L <;> rfl
theorem Qv_succ {y e j a r} : Qv W y e (j+1) (a :: r) = a.val W y e :: Qv W y e j (a :: r) := rfl
theorem Qv_snoc {y e j L d} (h : L = [] → j = 0) : Qv W y e j L ++ [d.val W y e] = Qv W y e j (L ++ [d]) := by
  cases L with
  | nil => rw [h rfl]; rfl
  | cons a r => simp [Qv]

abbrev Fx := Nat → Option Bool
def U (F : Fx) (y : Nat → Bool) : Prop := ∀ i b, F i = some b → y i = b
def fl (y : Nat → Bool) (i : Nat) : Nat → Bool := fun j => if j = i then !y j else y j
theorem fl_at {y i} : fl y i i = !y i := if_pos rfl
theorem fl_ne {y : Nat → Bool} {i j : Nat} (h : j ≠ i) : fl y i j = y j := if_neg h
theorem U_ex (F : Fx) : ∃ y, U F y := ⟨fun i => (F i).getD false, fun i b h => by simp [h]⟩
theorem U_fl {F y i} (h : U F y) (hi : F i = none) : U F (fl y i) := fun j b hj => by
  rw [fl_ne (fun e => by rw [e, hi] at hj; cases hj)]; exact h j b hj

/-- 큐에 있는 값들의 꼴. i0 글자를 읽었고, 정하지 않은 자유로운 글자는 모두 큐에 하나씩 있다. -/
structure Inv (W : Fam) (F : Fx) (j : Nat) (L : List Da) (i0 : Nat) : Prop where
  h0 : L = [] → j = 0
  sg : ∀ i p c, Da.fr i p c ∈ L → p = 1 ∨ p = -1
  nd : (ids L).Nodup
  al : ∀ i, i ∈ ids L ↔ W.Fr i ∧ i < i0 ∧ F i = none
  fx : ∀ i, F i ≠ none → i < i0
  lt : ∀ i, Da.lt i ∈ L → W.i1 ≤ i

/-- 어느 입력이든 P 까지 찍은 지금 상태에서 끝까지 가서 옳은 답을 낸다. -/
def Runs (W : Fam) (g : List (List Char)) (F : Fx) (k : Ctl) (j : Nat) (L : List Da) (i0 : Nat) (P : List Char) : Prop :=
  ∀ y, U F y → ∀ e, ∃ n T, veval wrap64 g n k 21 (Qv W y e j L) ((W.inp y e).drop i0) = some T ∧ W.Ac y e (P ++ T)
/-- 명령이 어느 입력에서나 f 로 나가며 q 를 찍고 큐를 바꾼다. -/
def Eff (W : Fam) (F : Fx) (o : Op) (j : Nat) (L : List Da) (i0 : Nat) (f : Bool) (q : List Char) (j' : Nat) (L' : List Da) (i' : Nat) : Prop :=
  ∀ y, U F y → ∀ e, vexec wrap64 o 21 (Qv W y e j L) ((W.inp y e).drop i0) = .ok f q 21 (Qv W y e j' L') ((W.inp y e).drop i')

variable {F : Fx} {k : Ctl} {j i0 : Nat} {L : List Da} {P : List Char}

theorem Runs.next (R : Runs W g F k j L i0 P) {f q j' L' i'} (e : Eff W F (fetch g k) j L i0 f q j' L' i') : Runs W g F (next g k f) j' L' i' (P ++ q) := fun y hy b => by
  obtain ⟨n, T, a1, a2⟩ := R y hy b
  obtain ⟨m, T', b1, rfl⟩ := vstep a1 (e y hy b)
  exact ⟨m, T', b1, by rw [List.append_assoc]; exact a2⟩

theorem Inv.perm (I : Inv W F j L i0) {j' L'} (h0 : L' = [] → j' = 0) (sg : ∀ i p c, Da.fr i p c ∈ L' → p = 1 ∨ p = -1) (hp : ids L' = ids L ∨ (ids L').Perm (ids L)) (hl : ∀ i, Da.lt i ∈ L' → Da.lt i ∈ L) : Inv W F j' L' i0 := by
  have hp : (ids L').Perm (ids L) := by rcases hp with h | h; rw [h]; exact h
  exact ⟨h0, sg, hp.nodup_iff.2 I.nd, fun i => by rw [hp.mem_iff]; exact I.al i, I.fx, fun i h => I.lt i (hl i h)⟩

/-! ### 잃으면 모순 -/

theorem rdc_drop {a b : List Char} {n} (h : ∀ i, n ≤ i → rdc a i = rdc b i) : a.drop n = b.drop n := by
  apply List.ext_getElem?; intro m
  rw [List.getElem?_drop, List.getElem?_drop]
  have := h (n + m) (by omega); unfold rdc at this
  generalize a[n+m]? = x at this ⊢; generalize b[n+m]? = z at this ⊢
  cases x <;> cases z <;> simp only at this ⊢
  · omega
  · omega
  · congr 1; exact Char.ext (UInt32.toNat_inj.1 (Int.ofNat.inj this))
theorem rdc_same {y y' e i} (h : W.Fr i → y i = y' i) : rdc (W.inp y e) i = rdc (W.inp y' e) i := by
  by_cases hi : W.i1 ≤ i
  · exact W.late hi y y' e
  · by_cases hf : W.Fr i
    · rw [(W.free hf).2.2.2, (W.free hf).2.2.2, h hf]
    · rw [(W.con (by omega) hf).2.2, (W.con (by omega) hf).2.2]
theorem val_same {y y' e} {d : Da} (h : ∀ i ∈ d.id, y i = y' i) (hl : ∀ i, d = .lt i → W.i1 ≤ i) : d.val W y e = d.val W y' e := by
  cases d with
  | con c => rfl
  | fr i p c => simp only [Da.val]; rw [rdc_same fun _ => h i (by simp [Da.id])]
  | lt i => exact W.late (hl i rfl) y y' e
theorem map_same {y y' e L} (h : ∀ i ∈ ids L, y i = y' i) (hl : ∀ i, Da.lt i ∈ L → W.i1 ≤ i) : L.map (Da.val W y e) = L.map (Da.val W y' e) :=
  List.map_congr_left fun d hd => val_same (fun i hi => h i (List.mem_flatMap.2 ⟨d, hd, hi⟩)) fun i e => hl i (e ▸ hd)

/-- 답이 다른 두 입력이 같은 상태가 되면 모순이다. -/
theorem clash (R : Runs W g F k j L i0 P) {y y' e i} (hy : U F y) (hy' : U F y') (hi : W.Fr i) (hn : y i ≠ y' i) (hs : ∀ i, i0 ≤ i → W.Fr i → y i = y' i) {f q l i'}
    (a : vexec wrap64 (fetch g k) 21 (Qv W y e j L) ((W.inp y e).drop i0) = .ok f q 21 l ((W.inp y e).drop i'))
    (b : vexec wrap64 (fetch g k) 21 (Qv W y' e j L) ((W.inp y' e).drop i0) = .ok f q 21 l ((W.inp y' e).drop i')) (h' : i0 ≤ i') : False := by
  obtain ⟨n, T, a1, a2⟩ := R y hy e
  obtain ⟨n', T', b1, b2⟩ := R y' hy' e
  obtain ⟨m, T1, a3, rfl⟩ := vstep a1 a
  obtain ⟨m', T2, b3, rfl⟩ := vstep b1 b
  rw [rdc_drop fun x hx => rdc_same (hs x (by omega))] at a3
  have := veval_det _ _ _ _ _ _ _ _ a3 b3; subst this
  exact hn (W.apart a2 b2 i hi)

/-- 맨 앞의 자유로운 글자를 잃으면 모순이다. -/
theorem lose (I : Inv W F j L i0) (R : Runs W g F k j L i0 P) {i p c r} (hL : L = .fr i p c :: r) {G : List Int → List Int} {f q}
    (e : ∀ y, U F y → ∀ e, vexec wrap64 (fetch g k) 21 (Qv W y e j L) ((W.inp y e).drop i0) = .ok f q 21 (G (r.map (Da.val W y e))) ((W.inp y e).drop i0)) : False := by
  obtain ⟨y, hy⟩ := U_ex F
  obtain ⟨h1, h2, h3⟩ := (I.al i).1 (by rw [hL, ids_cons]; exact List.mem_append_left _ (by simp [Da.id]))
  have nd := I.nd; rw [hL, ids_cons] at nd
  have hr : i ∉ ids r := fun h => (List.nodup_append.1 nd).2.2 i (by simp [Da.id]) i h rfl
  have e1 := e y hy true
  rw [map_same (y' := fl y i) (fun x hx => (fl_ne (y := y) (fun h : x = i => hr (h ▸ hx))).symm) fun x hx => I.lt x (by rw [hL]; exact List.mem_cons_of_mem _ hx)] at e1
  exact clash R hy (U_fl hy h3) h1 (by rw [fl_at]; cases y i <;> decide) (fun x hx _ => (fl_ne (by omega)).symm) e1 (e _ (U_fl hy h3) true) (Nat.le_refl _)

theorem chr_code {v : Int} {c : Char} (hc : c.toNat ≠ 0xFFFD) (h : chr v = c) : v = c.toNat := by
  unfold chr at h; split at h
  · rename_i hv
    rw [← h, show (Char.ofNat v.toNat).toNat = v.toNat by unfold Char.ofNat; rw [dif_pos hv.2]; rfl]; omega
  · rw [← h] at hc; exact absurd (by decide) hc

theorem fr_val {y e i p c} (h : W.Fr i) : (Da.fr i p c).val W y e = p * (W.v i + bit (y i)) + c := by
  show p * _ + c = _; rw [(W.free h).2.2.2]

/-- 자유로운 글자를 찍으면 모순이다. -/
theorem noPrint (I : Inv W F j L i0) (R : Runs W g F k j L i0 P) (hP : P.length ≤ 1) (e : fetch g k = .printChr) {i p c r} (hL : L = .fr i p c :: r) : False := by
  obtain ⟨y, hy⟩ := U_ex F
  obtain ⟨h1, h2, h3⟩ := (I.al i).1 (by rw [hL, ids_cons]; exact List.mem_append_left _ (by simp [Da.id]))
  have hp := I.sg i p c (by rw [hL]; exact List.mem_cons_self ..)
  have key : ∀ y, U F y → (P = [] ∧ p * (W.v i + bit (y i)) + c = 45 ∨ P ≠ [] ∧ p * (W.v i + bit (y i)) + c = 49) := fun y hy => by
    obtain ⟨n, T, a1, a2⟩ := R y hy true
    have ev : ∃ l, vexec wrap64 (fetch g k) 21 (Qv W y true j L) ((W.inp y true).drop i0) = .ok true [chr ((Da.fr i p c).val W y true)] 21 l ((W.inp y true).drop i0) := by
      rw [e, hL]; cases j with
      | zero => exact ⟨_, rfl⟩
      | succ j => exact ⟨_, rfl⟩
    obtain ⟨l, ev⟩ := ev
    obtain ⟨_, T', _, rfl⟩ := vstep a1 ev
    rw [fr_val h1] at a2
    obtain ⟨q, hq⟩ := W.one a2
    rcases P with _ | ⟨x, _ | ⟨z, P⟩⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hq
      exact .inl ⟨rfl, chr_code (by decide) hq.1⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hq
      exact .inr ⟨by simp, chr_code (by decide) hq.2.1⟩
    · simp at hP
  have a := key y hy
  have b := key _ (U_fl hy h3)
  rw [fl_at] at b
  rcases hp with rfl | rfl <;> cases hh : y i <;> rw [hh] at a b <;> simp [bit] at a b <;> omega

/-! ### 명령 하나 -/

open Classical in
/-- i 번째로 읽는 값의 꼴 -/
noncomputable def Fam.dat (W : Fam) (i : Nat) : Da := if W.Fr i then .fr i 1 0 else if i < W.i1 then .con (W.kk i) else .lt i
theorem dat_val {y e i} : (W.dat i).val W y e = rdc (W.inp y e) i := by
  unfold Fam.dat
  split
  · show 1 * _ + 0 = _; omega
  · split
    · rename_i h h'; exact ((W.con h' h).2.2 y e).symm
    · rfl
theorem dat_id {i x} : x ∈ (W.dat i).id ↔ x = i ∧ W.Fr i := by
  unfold Fam.dat; split
  · rename_i h; simp [Da.id, h]
  · rename_i h; split <;> simp [Da.id, h]

/-- 명령 하나가 하는 일. `sh` 는 값이 모자라 아무 일도 하지 않은 것이다. -/
inductive Tr (W : Fam) (o : Op) : List Da → Nat → Nat → Bool → List Char → List Da → Nat → Nat → Prop where
  | st {L j i} : o = .nop ∨ o = .sel 21 → Tr W o L j i true [] L j i
  | rd {L j i} : o = .readChr → Tr W o L j i true [] (L ++ [W.dat i]) j (i+1)
  | du {a r j i} : o = .dup → Tr W o (a :: r) j i true [] (a :: r) (j+1) i
  | po {a r j i} : o = .pop → Tr W o (a :: r) (j+1) i true [] (a :: r) j i
  | p0 {c r i} : o = .pop → Tr W o (.con c :: r) 0 i true [] r 0 i
  | br {a r j i} : o = .br → Tr W o (a :: r) (j+1) i a.cls [] (a :: r) j i
  | b0 {c r i} : o = .br → Tr W o (.con c :: r) 0 i (Da.con c).cls [] r 0 i
  | pr {c r j i} : o = .printChr → Tr W o (.con c :: r) (j+1) i true [chr c] (.con c :: r) j i
  | r0 {c r i} : o = .printChr → Tr W o (.con c :: r) 0 i true [chr c] r 0 i
  | a2 {a r j i} : o = .sub → Tr W o (a :: r) (j+2) i true [] (a :: r ++ [.con 0]) j i
  | a1 {c r i} : o = .sub → Tr W o (.con c :: r) 1 i true [] (r ++ [.con 0]) 0 i
  | cc {c d r i} : o = .sub → Tr W o (.con c :: .con d :: r) 0 i true [] (r ++ [.con (d - c)]) 0 i
  | cf {c x p d r i} : o = .sub → Tr W o (.con c :: .fr x p d :: r) 0 i true [] (r ++ [.fr x p (d - c)]) 0 i
  | fc {c x p d r i} : o = .sub → Tr W o (.fr x p c :: .con d :: r) 0 i true [] (r ++ [.fr x (-p) (d - c)]) 0 i
  | sh {L i f} : o ≠ .nop → L.length ≤ 1 → Tr W o L 0 i f [] L 0 i

theorem wsm {v : Int} (h : v.natAbs ≤ 4000000) : wrap64 v = v := by unfold wrap64; omega
theorem val_sm {y e} {d : Da} (h : d.old) (hm : d.mag ≤ 1000000) (hs : ∀ i p c, d = .fr i p c → (p = 1 ∨ p = -1) ∧ W.Fr i) : (d.val W y e).natAbs ≤ 1000100 := by
  cases d with
  | con c => simp only [Da.mag, Da.val] at *; omega
  | lt i => exact h.elim
  | fr i p c =>
    obtain ⟨h1, h2⟩ := hs i p c rfl
    rw [fr_val h2]; have := W.free h2; have := bit_rng (y i)
    simp only [Da.mag] at hm
    rcases h1 with rfl | rfl <;> omega

/-- 모든 입력이 한 가지로 움직인다. -/
def Stp (W : Fam) (g : List (List Char)) (F : Fx) (k : Ctl) (j : Nat) (L : List Da) (i0 : Nat) (P : List Char) : Prop :=
  ∃ f q L' j' i', Tr W (fetch g k) L j i0 f q L' j' i' ∧ Eff W F (fetch g k) j L i0 f q j' L' i' ∧ Inv W F j' L' i' ∧ (P ++ q).length ≤ 1

/-- 수를 찍으면 첫 글자는 `-` 가 아니거나, `-` 뒤에 숫자가 또 있다. -/
theorem aux_dig : ∀ f n, ∃ c r, showNatAux f n = c :: r ∧ c ≠ '-'
  | 0, n => ⟨_, _, rfl, by unfold digit; split <;> decide⟩
  | f+1, n => by
    unfold showNatAux; split
    · exact ⟨_, _, rfl, by unfold digit; split <;> decide⟩
    · obtain ⟨c, r, e, h⟩ := aux_dig f (n / 10); rw [e]; exact ⟨c, _, rfl, h⟩
/-- **둘째 글자를 찍기 전에 수를 찍으면 모순이다.** `-` 와 그다음 숫자를 함께 찍게 되는데, 그 숫자는 맨 뒤의 수를 보아야 정해진다. -/
theorem noNum (R : Runs W g F k j L i0 P) (hP : P.length ≤ 1) (e : fetch g k = .printNum) {a r} (hL : L = a :: r) (ha : ∀ y, a.val W y true = a.val W y false) : False := by
  obtain ⟨y, hy⟩ := U_ex F
  have key : ∀ b, ∃ T, W.Ac y b (P ++ (showInt (a.val W y b) ++ T)) := fun b => by
    obtain ⟨n, T, a1, a2⟩ := R y hy b
    have ev : ∃ l, vexec wrap64 (fetch g k) 21 (Qv W y b j L) ((W.inp y b).drop i0) = .ok true (showInt (a.val W y b)) 21 l ((W.inp y b).drop i0) := by
      rw [e, hL]; cases j <;> exact ⟨_, rfl⟩
    obtain ⟨l, ev⟩ := ev
    obtain ⟨_, T', _, rfl⟩ := vstep a1 ev
    exact ⟨T', a2⟩
  obtain ⟨T, h1⟩ := key true; obtain ⟨T', h2⟩ := key false
  rw [ha] at h1
  obtain ⟨r1, h1⟩ := W.one h1; obtain ⟨d, r2, h2, h3⟩ := W.two h2
  cases hv : a.val W y false with
  | ofNat n =>
    obtain ⟨c, r, q, hc⟩ := aux_dig n n
    rw [hv, show showInt (.ofNat n) = c :: r from q] at h1 h2
    rcases P with _ | ⟨x, _ | ⟨z, P⟩⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1; exact hc h1.1
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1 h2; exact h3 (h2.2.1.symm.trans h1.2.1)
    · simp at hP
  | negSucc n =>
    obtain ⟨c, r, q, _⟩ := aux_dig (n+1) (n+1)
    rw [hv, show showInt (.negSucc n) = '-' :: c :: r from congrArg ('-' :: ·) q] at h1 h2
    rcases P with _ | ⟨x, _ | ⟨z, P⟩⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1 h2; exact h3 (h2.2.1.symm.trans h1.2.1)
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1 h2; exact h3 (h2.2.1.symm.trans h1.2.1)
    · simp at hP

/-- 명령 하나. 자유로운 글자를 잃거나 합치거나 찍는 것, 둘째 글자를 찍는 것은 모두 모순이다. -/
theorem step (hok : Okq [.sub] (fetch g k)) (I : Inv W F j L i0) (R : Runs W g F k j L i0 P) (hP : P.length ≤ 1)
    (hm : ∀ d ∈ L.take 2, d.old ∧ d.mag ≤ 1000000)
    (hz : fetch g k = .br → ∀ i p c r, L = .fr i p c :: r → ∀ y, U F y → ∀ e, (Da.fr i p c).val W y e ≠ 0) :
    Stp W g F k j L i0 P := by
  have nP : (P ++ []).length ≤ 1 := by simpa using hP
  have empty : fetch g k ≠ .nop → (∀ i, vexec wrap64 (fetch g k) 21 [] i = .ok false [] 21 [] i) → L = [] → Stp W g F k j L i0 P := fun hn h hL =>
    ⟨false, [], L, j, i0, by rw [I.h0 hL]; exact Tr.sh hn (by rw [hL]; simp), (fun y _ e => by rw [hL]; exact h _), I, nP⟩
  have front : ∀ {i p c r}, L = .fr i p c :: r → W.Fr i ∧ i < i0 ∧ F i = none ∧ (p = 1 ∨ p = -1) := fun {i p c r} hL => by
    have := (I.al i).1 (by rw [hL, ids_cons]; exact List.mem_append_left _ (by simp [Da.id]))
    exact ⟨this.1, this.2.1, this.2.2, I.sg i p c (by rw [hL]; exact List.mem_cons_self ..)⟩
  have sp : ∀ L : List Da, L = [] ∨ ∃ a r, L = a :: r := fun L => by
    cases L with
    | nil => exact .inl rfl
    | cons a r => exact .inr ⟨a, r, rfl⟩
  -- 맨 앞의 상수를 꺼낸다
  have drop : ∀ {c r}, L = .con c :: r → Inv W F 0 r i0 := fun {c r} hL =>
    I.perm (fun _ => rfl) (fun i p c h => I.sg i p c (by rw [hL]; exact List.mem_cons_of_mem _ h)) (.inl (by rw [hL, ids_cons]; rfl)) (fun i h => by rw [hL]; exact List.mem_cons_of_mem _ h)
  have less : ∀ {j'}, L ≠ [] → Inv W F j' L i0 := fun {j'} h => ⟨fun e => absurd e h, I.sg, I.nd, I.al, I.fx, I.lt⟩
  rcases hok with (e | e | e | e | e | e | e | e | ⟨e, _⟩) | e
  · exact ⟨true, [], L, j, i0, .st (.inl e), fun y _ b => by rw [e]; rfl, I, nP⟩
  · -- ㅎ
    obtain ⟨y, hy⟩ := U_ex F
    obtain ⟨n, T, a1, a2⟩ := R y hy true
    cases n with
    | zero => cases a1
    | succ n =>
      simp only [veval, e, vexec, Option.some.injEq] at a1; subst a1
      obtain ⟨r, hr⟩ := W.one a2
      rw [List.append_nil] at hr; rw [hr] at hP; simp at hP
  · -- 맣
    rcases sp L with hL | ⟨a, r, hL⟩
    · exact empty (by rw [e]; decide) (fun _ => by rw [e]; rfl) hL
    cases a with
    | lt i => exact (hm (.lt i) (by simp [hL])).1.elim
    | fr i p c => exact (noPrint I R hP e hL).elim
    | con c =>
      have ev : ∃ L' j', Tr W (fetch g k) L j i0 true [chr c] L' j' i0 ∧ Eff W F (fetch g k) j L i0 true [chr c] j' L' i0 ∧ Inv W F j' L' i0 := by
        cases j with
        | zero => exact ⟨r, 0, by rw [hL]; exact .r0 e, fun y _ b => by rw [e, hL, Qv_zero, Qv_zero]; rfl, drop hL⟩
        | succ j => exact ⟨L, j, by rw [hL]; exact .pr e, fun y _ b => by rw [e, hL]; rfl, less (by rw [hL]; simp)⟩
      obtain ⟨L', j', t1, t2, t3⟩ := ev
      refine ⟨true, [chr c], L', j', i0, t1, t2, t3, ?_⟩
      rcases P with _ | ⟨x, _ | ⟨z, P⟩⟩
      · simp
      · exfalso
        obtain ⟨y, hy⟩ := U_ex F
        obtain ⟨_, T, _, b1⟩ := R.next t2 y hy true
        obtain ⟨_, T', _, b2⟩ := R.next t2 y hy false
        obtain ⟨r1, h1⟩ := W.one b1; obtain ⟨d, r2, h2, h3⟩ := W.two b2
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1 h2
        exact h3 (h2.2.1.symm.trans h1.2.1)
      · simp at hP
  · -- 마
    rcases sp L with hL | ⟨a, r, hL⟩
    · exact empty (by rw [e]; decide) (fun _ => by rw [e]; rfl) hL
    · skip
      cases j with
      | succ j => exact ⟨true, [], L, j, i0, by rw [hL]; exact .po e, fun y _ b => by rw [e, hL]; rfl, less (by rw [hL]; simp), nP⟩
      | zero =>
        cases a with
        | lt i => exact (hm (.lt i) (by simp [hL])).1.elim
        | fr i p c => exact (lose (G := _root_.id) (f := true) (q := []) I R hL fun y _ b => by rw [e, hL, Qv_zero]; rfl).elim
        | con c => exact ⟨true, [], r, 0, i0, by rw [hL]; exact .p0 e, fun y _ b => by rw [e, hL, Qv_zero, Qv_zero]; rfl, drop hL, nP⟩
  · -- ㅊ
    rcases sp L with hL | ⟨a, r, hL⟩
    · exact empty (by rw [e]; decide) (fun _ => by rw [e]; rfl) hL
    · skip
      have ha : a.old := (hm a (by simp [hL])).1
      have cl : ∀ y, U F y → ∀ b, decide (a.val W y b ≠ 0) = a.cls := fun y hy b => by
        cases a with
        | lt i => exact ha.elim
        | con c => rfl
        | fr i p c => exact decide_eq_true (hz e i p c r hL y hy b)
      cases j with
      | succ j =>
        exact ⟨a.cls, [], L, j, i0, by rw [hL]; exact .br e, fun y hy b => by rw [e, hL, ← cl y hy b]; rfl, less (by rw [hL]; simp), nP⟩
      | zero =>
        cases a with
        | lt i => exact ha.elim
        | fr i p c =>
          exact (lose (G := _root_.id) (f := true) (q := []) I R hL fun y hy b => by
            have := cl y hy b
            rw [e, hL, Qv_zero]; show VEff.ok (decide _) _ _ _ _ = _; rw [this]; rfl).elim
        | con c => exact ⟨_, [], r, 0, i0, by rw [hL]; exact .b0 e, fun y _ b => by rw [e, hL, Qv_zero, Qv_zero]; rfl, drop hL, nP⟩
  · -- 밯
    refine ⟨true, [], L ++ [W.dat i0], j, i0+1, .rd e, fun y _ b => ?_, ⟨fun h => by simp at h, fun i p c h => ?_, ?_, fun i => ?_, fun i h => by have := I.fx i h; omega, fun i h => ?_⟩, nP⟩
    · rw [e, ← Qv_snoc I.h0, dat_val]
      unfold rdc
      by_cases h : i0 < (W.inp y b).length
      · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]; rfl
      · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]; rfl
    · rcases List.mem_append.1 h with h | h
      · exact I.sg i p c h
      · have h := List.mem_singleton.1 h
        unfold Fam.dat at h; split at h
        · cases h; exact .inl rfl
        · split at h <;> cases h
    · rw [ids_app, List.nodup_append]
      refine ⟨I.nd, ?_, fun a ha b hb e => ?_⟩
      · rw [ids_cons, show ids [] = [] from rfl, List.append_nil]; unfold Fam.dat; split
        · simp [Da.id]
        · split <;> simp [Da.id]
      · subst e
        rw [ids_cons, show ids [] = [] from rfl, List.append_nil, dat_id] at hb
        have := ((I.al a).1 ha).2.1; omega
    · rw [ids_app, List.mem_append, I.al, ids_cons, show ids [] = [] from rfl, List.append_nil, dat_id]
      constructor
      · rintro (⟨a, b, c⟩ | ⟨rfl, h⟩)
        · exact ⟨a, by omega, c⟩
        · refine ⟨h, by omega, Classical.byContradiction fun h => ?_⟩
          have := I.fx i h; omega
      · rintro ⟨a, b, c⟩
        by_cases h : i = i0
        · subst h; exact .inr ⟨rfl, a⟩
        · exact .inl ⟨a, by omega, c⟩
    · rcases List.mem_append.1 h with h | h
      · exact I.lt i h
      · have h := List.mem_singleton.1 h
        unfold Fam.dat at h; split at h
        · cases h
        · split at h
          · cases h
          · cases h; omega
  · -- ㅃ
    rcases sp L with hL | ⟨a, r, hL⟩
    · exact empty (by rw [e]; decide) (fun _ => by rw [e]; rfl) hL
    · skip
      refine ⟨true, [], L, j+1, i0, by rw [hL]; exact .du e, fun y _ b => ?_, less (by rw [hL]; simp), nP⟩
      rw [e, hL, Qv_succ]; cases j with
      | zero => rfl
      | succ j => rfl
  · exact ⟨true, [], L, j, i0, .st (.inr e), fun y _ b => by rw [e]; rfl, I, nP⟩
  · -- 타
    have e : fetch g k = .sub := by simpa using e
    have z0 : ∀ v : Int, wrap64 (v - v) = 0 := fun v => by rw [Int.sub_self]; rfl
    rcases sp L with hL | ⟨a, r, hL⟩
    · exact empty (by rw [e]; decide) (fun _ => by rw [e]; rfl) hL
    · skip
      have snoc0 : ∀ {L1 : List Da} {j1}, Inv W F j1 L1 i0 → Inv W F j1 (L1 ++ [.con 0]) i0 := fun {L1 j1} I1 =>
        I1.perm (fun h => by simp at h) (fun i p c h => by
          rcases List.mem_append.1 h with h | h
          · exact I1.sg i p c h
          · cases List.mem_singleton.1 h) (.inl (by rw [ids_app]; exact List.append_nil _)) (fun i h => by
          rcases List.mem_append.1 h with h | h
          · exact h
          · cases List.mem_singleton.1 h)
      match j with
      | j+2 =>
        refine ⟨true, [], L ++ [.con 0], j, i0, by rw [hL]; exact .a2 e, fun y _ b => ?_, snoc0 (less (by rw [hL]; simp)), nP⟩
        rw [← Qv_snoc (fun h => by rw [hL] at h; cases h), e, hL]
        show VEff.ok true [] 21 (Qv W y b j (a :: r) ++ [wrap64 (a.val W y b - a.val W y b)]) _ = _
        rw [z0]; rfl
      | 1 =>
        have q : ∀ y b, vexec wrap64 (fetch g k) 21 (Qv W y b 1 L) ((W.inp y b).drop i0) = .ok true [] 21 (r.map (Da.val W y b) ++ [0]) ((W.inp y b).drop i0) := fun y b => by
          rw [e, hL]; show VEff.ok true [] 21 (r.map _ ++ [wrap64 (a.val W y b - a.val W y b)]) _ = _; rw [z0]
        cases a with
        | lt i => exact (hm (.lt i) (by simp [hL])).1.elim
        | fr i p c => exact (lose (G := (· ++ [0])) I R hL fun y _ b => q y b).elim
        | con c =>
          exact ⟨true, [], r ++ [.con 0], 0, i0, by rw [hL]; exact .a1 e, fun y _ b => by rw [q, ← Qv_snoc fun _ => rfl, Qv_zero]; rfl, snoc0 (drop hL), nP⟩
      | 0 =>
        rcases sp r with hr | ⟨b, r', hr⟩
        · subst hr
          exact ⟨false, [], L, 0, i0, .sh (by rw [e]; decide) (by rw [hL]; simp), fun y _ b => by rw [e, hL]; rfl, I, nP⟩
        · subst hr
          have m1 := hm a (by simp [hL]); have m2 := hm b (by simp [hL])
          have sgn : ∀ {d}, d ∈ L → ∀ i p c, d = .fr i p c → (p = 1 ∨ p = -1) ∧ W.Fr i := fun {d} hd i p c h => by
            subst h; exact ⟨I.sg i p c hd, ((I.al i).1 (List.mem_flatMap.2 ⟨_, hd, by simp [Da.id]⟩)).1⟩
          have q : ∀ y z, vexec wrap64 (fetch g k) 21 (Qv W y z 0 L) ((W.inp y z).drop i0) = .ok true [] 21 (r'.map (Da.val W y z) ++ [b.val W y z - a.val W y z]) ((W.inp y z).drop i0) := fun y z => by
            have h1 := val_sm (W := W) (y := y) (e := z) m1.1 m1.2 (sgn (by rw [hL]; simp))
            have h2 := val_sm (W := W) (y := y) (e := z) m2.1 m2.2 (sgn (by rw [hL]; simp))
            rw [← wsm (v := b.val W y z - a.val W y z) (by omega), e, hL]; rfl
          have go : ∀ d : Da, (∀ y z, d.val W y z = b.val W y z - a.val W y z) → d.id = a.id ++ b.id → (∀ i p c, d = .fr i p c → p = 1 ∨ p = -1) → (∀ i, d ≠ .lt i) →
              Eff W F (fetch g k) 0 L i0 true [] 0 (r' ++ [d]) i0 ∧ Inv W F 0 (r' ++ [d]) i0 := fun d d1 d2 d3 d4 => by
            refine ⟨fun y _ z => by rw [q, ← Qv_snoc fun _ => rfl, Qv_zero, d1], I.perm (fun _ => rfl) (fun i p c h => ?_) (.inr ?_) (fun i h => ?_)⟩
            · rcases List.mem_append.1 h with h | h
              · exact I.sg i p c (by rw [hL]; simp [h])
              · exact d3 i p c (List.mem_singleton.1 h).symm
            · rw [hL, ids_app, ids_cons, ids_cons, ids_cons, show ids [] = [] from rfl, List.append_nil, d2]
              have := List.perm_append_comm (l₁ := ids r') (l₂ := a.id ++ b.id)
              rwa [List.append_assoc a.id] at this
            · rcases List.mem_append.1 h with h | h
              · rw [hL]; simp [h]
              · exact absurd (List.mem_singleton.1 h).symm (d4 i)
          cases a with
          | lt i => exact m1.1.elim
          | con c =>
            cases b with
            | lt i => exact m2.1.elim
            | con d =>
              obtain ⟨u1, u2⟩ := go (.con (d - c)) (fun y z => rfl) rfl (fun _ _ _ h => by cases h) (fun _ h => by cases h)
              exact ⟨true, [], _, 0, i0, by rw [hL]; exact .cc e, u1, u2, nP⟩
            | fr x p d =>
              obtain ⟨u1, u2⟩ := go (.fr x p (d - c)) (fun y z => by simp only [Da.val]; omega) rfl (fun _ _ _ h => by cases h; exact (sgn (by rw [hL]; simp) x p d rfl).1) (fun _ h => by cases h)
              exact ⟨true, [], _, 0, i0, by rw [hL]; exact .cf e, u1, u2, nP⟩
          | fr x p c =>
            have hx := sgn (d := .fr x p c) (by rw [hL]; simp) x p c rfl
            cases b with
            | lt i => exact m2.1.elim
            | con d =>
              obtain ⟨u1, u2⟩ := go (.fr x (-p) (d - c)) (fun y z => by simp only [Da.val]; rw [Int.neg_mul]; omega) rfl (fun _ _ _ h => by cases h; omega) (fun _ h => by cases h)
              exact ⟨true, [], _, 0, i0, by rw [hL]; exact .fc e, u1, u2, nP⟩
            | fr x' p' d =>
              -- 자유로운 글자 둘을 합친다
              exfalso
              have hx' := sgn (d := .fr x' p' d) (by rw [hL]; simp) x' p' d rfl
              have a1 := ((I.al x).1 (by rw [hL]; simp [ids, Da.id])).2
              have a2 := ((I.al x').1 (by rw [hL]; simp [ids, Da.id])).2
              have nd := I.nd; rw [hL, ids_cons, ids_cons, show (Da.fr x p c).id = [x] from rfl, show (Da.fr x' p' d).id = [x'] from rfl] at nd
              simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at nd
              obtain ⟨⟨n1, n2⟩, n3, _⟩ := nd
              obtain ⟨y0, hy0⟩ := U_ex F
              -- 두 글자를 함께 바꾸어도 합친 값이 같은 입력
              let y : Nat → Bool := fun i => if i = x then false else if i = x' then decide (p = -p') else y0 i
              have hy : U F y := fun i b h => by
                have h1 : i ≠ x := fun e => by rw [e, a1.2] at h; cases h
                have h2 : i ≠ x' := fun e => by rw [e, a2.2] at h; cases h
                show (if i = x then _ else if i = x' then _ else _) = b
                rw [if_neg h1, if_neg h2]; exact hy0 i b h
              have hy' : U F (fl (fl y x) x') := U_fl (U_fl hy a1.2) a2.2
              have e1 : y x = false := if_pos rfl
              have e2 : y x' = decide (p = -p') := by show (if x' = x then _ else if x' = x' then _ else _) = _; rw [if_neg (Ne.symm n1), if_pos rfl]
              have same : ∀ i, i ≠ x → i ≠ x' → y i = fl (fl y x) x' i := fun i h1 h2 => by rw [fl_ne h2, fl_ne h1]
              have q1 := q y true
              rw [map_same (y' := fl (fl y x) x') (fun i hi => same i (fun h => n2 (h ▸ hi)) (fun h => n3 (h ▸ hi))) (fun i hi => I.lt i (by rw [hL]; simp [hi])),
                show (Da.fr x' p' d).val W y true - (Da.fr x p c).val W y true = (Da.fr x' p' d).val W (fl (fl y x) x') true - (Da.fr x p c).val W (fl (fl y x) x') true by
                  rw [fr_val hx.2, fr_val hx.2, fr_val hx'.2, fr_val hx'.2, fl_at, fl_ne n1, fl_ne (Ne.symm n1), fl_at, e1, e2]
                  rcases hx.1 with rfl | rfl <;> rcases hx'.1 with rfl | rfl <;> simp [bit] <;> omega] at q1
              exact clash R hy hy' hx.2 (by rw [fl_ne n1, fl_at]; cases y x <;> decide) (fun i hi _ => same i (by omega) (by omega)) q1 (q _ true) (Nat.le_refl _)
  · -- 망
    rcases sp L with hL | ⟨a, r, hL⟩
    · exact empty (by rw [e]; decide) (fun _ => by rw [e]; rfl) hL
    · refine (noNum R hP e hL fun y => ?_).elim
      have := (hm a (by simp [hL])).1
      cases a with
      | lt i => exact this.elim
      | con c => rfl
      | fr i p c => rw [fr_val (front hL).1, fr_val (front hL).1]

end Aheui.Wall
