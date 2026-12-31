import Groups
import Rank
/-! # 갈림길의 깊이가 2 이하이면 -1000 을 알아채지 못한다
  고른 묶음마다 입력이 다르지만, 큐의 값은 모두 상수이거나 ±x + c (x 는 자유로운 글자 하나)이다. 명령이 하는 일은 이 꼴만 보고 정해진다.
  * 자유로운 글자 하나를 잃거나 둘을 합치면, 답이 다른 두 입력이 같은 상태가 되어 모순이다.
  * 입력에 따라 길이 갈리는 것은 `ㅊ` 이 자유로운 글자를 볼 때뿐이다. 그 글자가 한 번뿐이면 `ㅊ` 이 그것을 잃으므로 모순이다(`loseZ`).
    여러 번 있어도, 0 아닌 쪽으로 따라가다 다른 값과 만나기 전에 다 잃으면 모순이다(`wins`).
    여러 번 있으면 `φ` 가 주는 쪽을 고르고 그 글자의 묶음을 고정한다. 그러면 다시 한 길이 되고, 남은 것이 다음 `ㅊ` 에서 어느 쪽으로 갈지도 안다.
    그래서 한 글자를 찍을 때까지 많아야 두 묶음, 둘째 글자까지 많아야 네 묶음이 고정된다.
  * 고정되지 않은 묶음이 남고, 거기에 -1000 을 넣어도 둘째 글자까지 똑같이 찍는다. `-9` 와 `-1` 이 같을 수는 없다. -/
namespace Aheui.Blind

/-- 답에 대해 쓰는 것. `Ac σ T` 는 입력이 σ 일 때 모두 T 를 찍으면 맞는다는 뜻이다. -/
structure Goal (Ac : Asg → List Char → Prop) : Prop where
  apart : ∀ {σ σ' T}, Picks (fun _ => none) σ → Picks (fun _ => none) σ' → Diff σ σ' → Ac σ T → Ac σ' T → False
  nine : ∀ {σ T}, Picks (fun _ => none) σ → Ac σ T → ∃ r, T = '-' :: '9' :: r
  one : ∀ {σ γ T}, Picks (fun _ => none) σ → γ < 5 → Ac (put σ γ (big1 γ)) T → ∃ r, T = '-' :: '1' :: r

variable {E : List Char} {Ac : Asg → List Char → Prop} {g : List (List Char)} {fx : Nat → Option (List Int)} {k : Ctl} {m i0 : Nat} {D : List Dat} {P : List Char}

theorem fam0 {σ} (h : Picks fx σ) : Picks (fun _ => none) σ := fun γ hγ => ⟨(h γ hγ).1, fun _ h => nomatch h⟩

/-- 실제 큐. 맨 앞의 값은 m 번 있다. -/
def Qx (x : Nat → Int) (m : Nat) : List Dat → List Int
  | [] => []
  | a :: r => List.replicate m (a.val x) ++ r.map (Dat.val x)
theorem Qx_one (x : Nat → Int) (L) : Qx x 1 L = L.map (Dat.val x) := by cases L <;> rfl
theorem Qx_snoc {x : Nat → Int} {m D} (h : D = [] → m = 1) (v) : Qx x m (D ++ [v]) = Qx x m D ++ [v.val x] := by
  cases D with
  | nil => rw [h rfl]; rfl
  | cons a L => show _ ++ List.map _ (L ++ [v]) = (_ ++ _) ++ _; rw [List.map_append, List.append_assoc]; rfl

def Sg : Dat → Prop | .con _ => True | .fr _ p _ => p = 1 ∨ p = -1

/-- 큐에 있는 값들의 꼴. i0 글자를 읽었고, 읽은 자유로운 글자는 모두 큐에 하나씩 있다. -/
structure Inv (fx : Nat → Option (List Int)) (m : Nat) (D : List Dat) (i0 : Nat) : Prop where
  hm : 1 ≤ m
  h0 : D = [] → m = 1
  sg : ∀ d ∈ D, Sg d
  nd : (ids D).Nodup
  al : ∀ i, i ∈ ids D ↔ Live fx i ∧ i < i0
/-- 어느 입력이든 P 까지 찍은 지금 상태에서 끝까지 가서 옳은 답을 낸다. -/
def Runs (E : List Char) (Ac : Asg → List Char → Prop) (g : List (List Char)) (fx : Nat → Option (List Int)) (k : Ctl) (m : Nat) (D : List Dat) (i0 : Nat) (P : List Char) : Prop :=
  ∀ σ, PickA fx σ → ∃ n T, veval wrap64 g n k 21 (Qx (xl E σ) m D) ((full E σ).drop i0) = some T ∧ Ac σ (P ++ T)
/-- 이 상태들에서는 두 글자를 찍기 전에 값이 모자라지 않는다. -/
def Fats (E : List Char) (g : List (List Char)) (fx : Nat → Option (List Int)) (k : Ctl) (m : Nat) (D : List Dat) (i0 : Nat) (P : List Char) : Prop :=
  ∀ σ, Picks fx σ → Fat g P (k, 21, Qx (xl E σ) m D, (full E σ).drop i0)
/-- 명령 o 는 어느 입력에서나 f 로 나가며 큐를 (m', D') 로 바꾼다. -/
def Eff (E : List Char) (fx : Nat → Option (List Int)) (o : Op) (m : Nat) (D : List Dat) (i0 : Nat) (f : Bool) (m' : Nat) (D' : List Dat) (i1 : Nat) : Prop :=
  ∀ σ, PickA fx σ → vexec wrap64 o 21 (Qx (xl E σ) m D) ((full E σ).drop i0) = .ok f [] 21 (Qx (xl E σ) m' D') ((full E σ).drop i1)

theorem Runs.next (R : Runs E Ac g fx k m D i0 P) {f m' D' i1} (e : Eff E fx (fetch g k) m D i0 f m' D' i1) : Runs E Ac g fx (next g k f) m' D' i1 P := fun σ h => by
  obtain ⟨n, T, a1, a2⟩ := R σ h
  obtain ⟨n', _, a3⟩ := vstep' a1 (e σ h)
  exact ⟨n', T, a3, a2⟩

theorem Fats.next (F : Fats E g fx k m D i0 P) {f m' D' i1} (e : Eff E fx (fetch g k) m D i0 f m' D' i1) : Fats E g fx (next g k f) m' D' i1 P := fun σ h => by
  have := (F σ h).step (e σ (.inl h)); rwa [List.append_nil] at this

/-! ### 잃으면 모순 -/

theorem clash (G : Goal Ac) (R : Runs E Ac g fx k m D i0 P) {a b} (ha : Picks fx a) (hb : Picks fx b) (hd : Diff a b) (hx : ∀ j, i0 ≤ j → xl E a j = xl E b j) {f L}
    (e : vexec wrap64 (fetch g k) 21 (Qx (xl E a) m D) ((full E a).drop i0) = .ok f [] 21 L ((full E a).drop i0))
    (e' : vexec wrap64 (fetch g k) 21 (Qx (xl E b) m D) ((full E b).drop i0) = .ok f [] 21 L ((full E b).drop i0)) : False := by
  obtain ⟨n, T, a1, a2⟩ := R a (.inl ha)
  obtain ⟨n', T', b1, b2⟩ := R b (.inl hb)
  obtain ⟨m, _, a3⟩ := vstep' a1 e
  obtain ⟨m', _, b3⟩ := vstep' b1 e'
  rw [drop_same hx] at a3
  have := veval_det _ _ _ _ _ _ _ _ a3 b3; subst this
  exact G.apart (fam0 ha) (fam0 hb) hd a2 b2
theorem maps_eq {L : List Dat} {x x' : Nat → Int} (h : ∀ i ∈ ids L, x i = x' i) : L.map (Dat.val x) = L.map (Dat.val x') :=
  List.map_congr_left fun d hd => by
    cases d with
    | con c => rfl
    | fr i p c => show wrap64 _ = wrap64 _; rw [h i (mem_ids.2 ⟨_, hd, rfl⟩)]

/-- 맨 앞의 글자 하나를 잃으면 모순이다. -/
theorem loseA (G : Goal Ac) (hne : ∃ σ, Picks fx σ) (I : Inv fx m D i0) (R : Runs E Ac g fx k m D i0 P) {i p c L} (hD : D = .fr i p c :: L) {F : List Int → List Int} {f}
    (e : ∀ σ, Picks fx σ → vexec wrap64 (fetch g k) 21 (Qx (xl E σ) m D) ((full E σ).drop i0) = .ok f [] 21 (F (L.map (Dat.val (xl E σ)))) ((full E σ).drop i0)) : False := by
  obtain ⟨σ, hσ⟩ := hne
  have h1 := (I.al i).1 (by rw [hD]; exact List.mem_cons_self ..)
  have h2 := I.nd; rw [hD, ids_fr, List.nodup_cons] at h2
  obtain ⟨a, b, a1, a2, a3, _, a4⟩ := pair1 (E := E) hσ h1.1
  have e1 := e a a1
  rw [maps_eq (x := xl E a) (x' := xl E b) (fun j hj => a4 j (fun h => h2.1 (h ▸ hj)))] at e1
  exact clash G R a1 a2 a3 (fun j hj => a4 j (by omega)) e1 (e b a2)

/-- 맨 앞의 두 글자를 합치면 모순이다. -/
theorem loseB (G : Goal Ac) (hne : ∃ σ, Picks fx σ) (I : Inv fx 1 D i0) (R : Runs E Ac g fx k 1 D i0 P) {i p c j q d r} (hD : D = .fr i p c :: .fr j q d :: r) (ho : fetch g k = .sub) : False := by
  obtain ⟨σ, hσ⟩ := hne
  have h1 := (I.al i).1 (by rw [hD]; exact List.mem_cons_self ..)
  have h1' := (I.al j).1 (by rw [hD]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h2 := I.nd; rw [hD, ids_fr, ids_fr, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at h2
  have hp : p = 1 ∨ p = -1 := I.sg (.fr i p c) (hD ▸ List.mem_cons_self ..)
  have hq : q = 1 ∨ q = -1 := I.sg (.fr j q d) (hD ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨a, b, a1, a2, a3, a4, a5⟩ := pair2 (E := E) hσ h1.1 h1'.1 h2.1.1 (q := - p * q) (by rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide)
  have e : ∀ σ, vexec wrap64 (fetch g k) 21 (Qx (xl E σ) 1 D) ((full E σ).drop i0) =
      .ok true [] 21 (r.map (Dat.val (xl E σ)) ++ [wrap64 (wrap64 (q * xl E σ j + d) - wrap64 (p * xl E σ i + c))]) ((full E σ).drop i0) := fun σ => by rw [ho, hD]; rfl
  have e1 := e a
  rw [maps_eq (x := xl E a) (x' := xl E b) (fun j' hj => a5 j' (fun h => h2.1.2 (h ▸ hj)) (fun h => h2.2.1 (h ▸ hj))),
    show wrap64 (wrap64 (q * xl E a j + d) - wrap64 (p * xl E a i + c)) = wrap64 (wrap64 (q * xl E b j + d) - wrap64 (p * xl E b i + c)) by
      rw [wrap_l, wrap_r, wrap_l, wrap_r]; congr 1
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp at a4 ⊢ <;> omega] at e1
  exact clash G R a1 a2 a3 (fun j hj => a5 j (by omega) (by omega)) e1 (e b)

/-! ### 큐 다루기 -/

theorem ids_con (c L) : ids (.con c :: L) = ids L := rfl
/-- 끝에 값 v 를 붙인다. -/
theorem Inv.snoc (I : Inv fx m D i0) {v : Dat} {i1} (hs : Sg v) (hn : ∀ i, v.id = some i → i ∉ ids D) (ha : ∀ i, (i ∈ ids D ∨ v.id = some i) ↔ Live fx i ∧ i < i1) : Inv fx m (D ++ [v]) i1 := by
  refine ⟨I.hm, fun h => by simp at h, fun d hd => ?_, ?_, fun i => ?_⟩
  · rcases List.mem_append.1 hd with h | h
    · exact I.sg d h
    · rw [List.mem_singleton.1 h]; exact hs
  · rw [ids_app, List.nodup_append]
    exact ⟨I.nd, by cases v <;> simp [ids, Dat.id], fun a ha b hb e => hn b (ids_one.1 hb) (e ▸ ha)⟩
  · rw [ids_app, List.mem_append, ids_one]; exact ha i
/-- 맨 앞의 상수를 하나 꺼낸다. -/
theorem Inv.popc {c r} (I : Inv fx m (.con c :: r) i0) : ∃ m' D', Inv fx m' D' i0 ∧ (∀ x, Qx x m (.con c :: r) = c :: Qx x m' D') ∧ ∀ d ∈ D', d ∈ Dat.con c :: r := by
  have := I.hm
  by_cases h : m = 1
  · subst h
    exact ⟨1, r, ⟨Nat.le_refl _, fun _ => rfl, fun d hd => I.sg d (List.mem_cons_of_mem _ hd), I.nd, I.al⟩, fun x => by rw [Qx_one, Qx_one]; rfl, fun d hd => List.mem_cons_of_mem _ hd⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    exact ⟨m+1, .con c :: r, ⟨by omega, (fun h => nomatch h), I.sg, I.nd, I.al⟩, fun x => rfl, fun d hd => hd⟩
theorem Inv.popm {a r} (I : Inv fx (m+2) (a :: r) i0) : Inv fx (m+1) (a :: r) i0 := ⟨by omega, (fun h => nomatch h), I.sg, I.nd, I.al⟩

/-- 읽을 때의 큐 -/
theorem read_eff {σ} (L i) : vexec wrap64 .readChr 21 L ((full E σ).drop i) = .ok true [] 21 (L ++ [xl E σ i]) ((full E σ).drop (i+1)) := by
  unfold xl
  by_cases h : i < (full E σ).length
  · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]; rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none (by omega)]; rfl

/-! ### 맨 앞의 값에 대해 아는 것 -/

/-- 맨 앞의 값이 입력에 따라 달라지는가 -/
def frt : List Dat → Bool | .fr .. :: _ => true | _ => false
/-- 0 이 아닌지 안다고 할 때는 어느 입력에서나 정말 그렇다. -/
def Kn (E : List Char) (fx : Nat → Option (List Int)) (c : Option Bool) (D : List Dat) : Prop :=
  ∀ f, c = some f → ∃ a r, D = a :: r ∧ ∀ σ, Picks fx σ → decide (a.val (xl E σ) ≠ 0) = f
theorem Kn.no {D} : Kn E fx none D := fun _ h => nomatch h
theorem Kn.app {c D} (h : Kn E fx c D) (L) : Kn E fx c (D ++ L) := fun f hf => by
  obtain ⟨a, r, rfl, h'⟩ := h f hf; exact ⟨a, r ++ L, rfl, h'⟩
theorem Kn.con {c v r} (h : ∀ f, c = some f → decide (v ≠ 0) = f) : Kn E fx c (.con v :: r) := fun f hf => ⟨_, _, rfl, fun _ _ => h f hf⟩
theorem Kn.val {c v r} (hne : ∃ σ, Picks fx σ) (h : Kn E fx c (.con v :: r)) : ∀ f, c = some f → decide (v ≠ 0) = f := fun f hf => by
  obtain ⟨a, r', e, h⟩ := h f hf
  obtain ⟨σ, hσ⟩ := hne
  cases e; exact h σ hσ
theorem Kn.rl {c σ} (h0 : D = [] → m = 1) (hm : 1 ≤ m) (hk : Kn E fx c D) (hσ : Picks fx σ) : Rl m c (Qx (xl E σ) m D) := by
  cases D with
  | nil =>
    refine .inl ⟨h0 rfl, ?_⟩
    cases c with
    | none => rfl
    | some f => obtain ⟨_, _, e, _⟩ := hk f rfl; cases e
  | cons a r =>
    refine .inr ⟨hm, a.val (xl E σ), r.map (Dat.val (xl E σ)), rfl, fun f hf => ?_⟩
    obtain ⟨a', r', e, h⟩ := hk f hf
    cases e; exact h σ hσ
theorem frt_app {D} (h : D ≠ []) (L) : frt (D ++ L) = frt D := by
  cases D with
  | nil => exact absurd rfl h
  | cons a r => cases a <;> rfl
/-- 맨 앞의 상수를 하나 꺼낸다. c 는 꺼내면서 알게 된 것까지 담은 것이다. -/
theorem Inv.popk {v r c} (I : Inv fx m (.con v :: r) i0) (hc : ∀ f, c = some f → decide (v ≠ 0) = f) :
    ∃ m' D' c', Inv fx m' D' i0 ∧ (∀ x, Qx x m (.con v :: r) = v :: Qx x m' D') ∧ Kn E fx c' D' ∧ Pop 1 m false c m' (frt D') c' := by
  have := I.hm
  by_cases h : m = 1
  · subst h
    exact ⟨1, r, none, ⟨Nat.le_refl _, fun _ => rfl, fun d hd => I.sg d (List.mem_cons_of_mem _ hd), I.nd, I.al⟩, fun x => by rw [Qx_one, Qx_one]; rfl, .no, .inr ⟨Nat.le_refl _, rfl, rfl, rfl⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    exact ⟨m+1, .con v :: r, c, ⟨by omega, (fun h => nomatch h), I.sg, I.nd, I.al⟩, fun x => rfl, .con hc, .inl ⟨by omega, rfl, rfl, rfl⟩⟩

/-! ### 명령 하나 -/

theorem Inv.live {i p c r} (I : Inv fx m D i0) (hD : D = .fr i p c :: r) : Live fx i ∧ i < i0 ∧ (p = 1 ∨ p = -1) :=
  have h := (I.al i).1 (hD ▸ List.mem_cons_self ..)
  ⟨h.1, h.2, I.sg (.fr i p c) (hD ▸ List.mem_cons_self ..)⟩

/-- 모든 입력이 한 가지로 움직인다. -/
def Step (E : List Char) (g : List (List Char)) (fx : Nat → Option (List Int)) (k : Ctl) (c : Option Bool) (m : Nat) (D : List Dat) (i0 : Nat) : Prop :=
  ∃ f m' D' i1, Inv fx m' D' i1 ∧ Eff E fx (fetch g k) m D i0 f m' D' i1 ∧
    ((fetch g k ≠ .nop ∧ ∀ x, (Qx x m D).length < 2) ∨ ∃ c', Kn E fx c' D' ∧ fetch g k ≠ .printChr ∧ Drift g ⟨k, m, frt D, c⟩ ⟨next g k f, m', frt D', c'⟩)

/-- 모든 입력이 한 가지로 움직이거나, `ㅊ` 이 자유로운 글자를 보거나, 찍는다. -/
theorem stepx (G : Goal Ac) (hne : ∃ σ, Picks fx σ) (hok : Okay' [.sub] (fetch g k)) (I : Inv fx m D i0) (R : Runs E Ac g fx k m D i0 P) (hP : P.length ≤ 1) {c0} (K : Kn E fx c0 D) :
    Step E g fx k c0 m D i0 ∨ (fetch g k = .br ∧ ∃ i p c r, D = .fr i p c :: r) ∨ (fetch g k = .printChr ∧ D ≠ []) := by
  have short : ∀ {f}, Eff E fx (fetch g k) m D i0 f m D i0 → fetch g k ≠ .nop → (∀ x, (Qx x m D).length < 2) → Step E g fx k c0 m D i0 := fun {f} e h h' =>
    ⟨f, m, D, i0, I, e, .inl ⟨h, h'⟩⟩
  have stay : fetch g k = .nop ∨ fetch g k = .readChr ∨ fetch g k = .sel 21 → Eff E fx (fetch g k) m D i0 true m D i0 → Step E g fx k c0 m D i0 := fun h e =>
    ⟨true, m, D, i0, I, e, .inr ⟨c0, K, by rcases h with h | h | h <;> rw [h] <;> decide, .st h⟩⟩
  have hm := I.hm
  have empty : ∀ {o}, fetch g k = o → o ≠ .nop → (∀ i, vexec wrap64 o 21 [] i = .ok false [] 21 [] i) → D = [] → Step E g fx k c0 m D i0 := fun {o} e hn h hD =>
    short (f := false) (fun σ _ => by rw [e, hD]; exact h _) (by rw [e]; exact hn) fun x => by rw [hD]; exact Nat.zero_lt_succ _
  rcases hok with e | e | e | e | e | e | e | e | ⟨e, _⟩
  · exact .inl (stay (.inl e) fun σ _ => by rw [e]; rfl)
  · obtain ⟨σ, hσ⟩ := hne
    obtain ⟨n, T, a1, a2⟩ := R σ (.inl hσ)
    cases n with
    | zero => cases a1
    | succ n =>
      simp only [veval, e, vexec, Option.some.injEq] at a1; subst a1
      obtain ⟨r, hr⟩ := G.nine (fam0 hσ) a2
      rw [List.append_nil] at hr; rw [hr] at hP; simp at hP
  · by_cases hD : D = []
    · exact .inl (empty e (by decide) (fun _ => rfl) hD)
    · exact .inr (.inr ⟨e, hD⟩)
  · -- 마
    cases D with
    | nil => exact .inl (empty e (by decide) (fun _ => rfl) rfl)
    | cons a r =>
      cases a with
      | con c =>
        obtain ⟨m', D', c', a1, a2, a3, a4⟩ := I.popk (E := E) (K.val hne)
        exact .inl ⟨true, m', D', i0, a1, fun σ _ => by rw [e, a2]; rfl, .inr ⟨c', a3, by rw [e]; decide, .po e a4⟩⟩
      | fr i p c =>
        by_cases h : m = 1
        · subst h; exact (loseA G hne I R rfl (F := id) (f := true) fun σ _ => by rw [e, Qx_one]; rfl).elim
        · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
          exact .inl ⟨true, m+1, _, i0, I.popm, fun σ _ => by rw [e]; rfl, .inr ⟨c0, K, by rw [e]; decide, .po e (.inl ⟨by omega, rfl, rfl, rfl⟩)⟩⟩
  · -- ㅊ
    cases D with
    | nil => exact .inl (empty e (by decide) (fun _ => rfl) rfl)
    | cons a r =>
      cases a with
      | con c =>
        obtain ⟨m', D', c', a1, a2, a3, a4⟩ := I.popk (E := E) (c := some (decide (c ≠ 0))) fun f h => Option.some.inj h
        refine .inl ⟨decide (c ≠ 0), m', D', i0, a1, fun σ _ => by rw [e, a2]; rfl, .inr ⟨c', a3, by rw [e]; decide, .br e ?_ (fun h => nomatch h) a4⟩⟩
        cases c0 with
        | none => exact .inl rfl
        | some f => exact .inr (by rw [K.val hne f rfl])
      | fr i p c => exact .inr (.inl ⟨e, i, p, c, r, rfl⟩)
  · -- 밯
    classical
    obtain ⟨σ0, hσ0⟩ := hne
    let v : Dat := if Live fx i0 then .fr i0 1 0 else .con (xl E σ0 i0)
    have hid : ∀ i, v.id = some i ↔ i = i0 ∧ Live fx i0 := fun i => by
      show (if Live fx i0 then Dat.fr i0 1 0 else .con (xl E σ0 i0)).id = some i ↔ _
      by_cases h : Live fx i0
      · rw [if_pos h]; show some i0 = some i ↔ _; simp [h, eq_comm]
      · rw [if_neg h]; show none = some i ↔ _; simp [h]
    have fin : (fetch g k ≠ .nop ∧ ∀ x, (Qx x m D).length < 2) ∨ ∃ c', Kn E fx c' (D ++ [v]) ∧ fetch g k ≠ .printChr ∧ Drift g ⟨k, m, frt D, c0⟩ ⟨next g k true, m, frt (D ++ [v]), c'⟩ := by
      by_cases hD : D = []
      · exact .inl ⟨by rw [e]; decide, fun x => by rw [hD]; exact Nat.zero_lt_succ _⟩
      · exact .inr ⟨c0, K.app _, by rw [e]; decide, by rw [frt_app hD]; exact .st (.inr (.inl e))⟩
    refine .inl ⟨true, m, D ++ [v], i0 + 1, I.snoc ?_ (fun i hi hm => ?_) (fun i => ?_), fun σ hσ => ?_, fin⟩
    · show Sg (if Live fx i0 then Dat.fr i0 1 0 else .con (xl E σ0 i0)); split
      · exact .inl rfl
      · trivial
    · have := ((I.al i).1 hm).2; have := ((hid i).1 hi).1; omega
    · rw [I.al, hid]
      constructor
      · rintro (h | ⟨rfl, h⟩)
        · exact ⟨h.1, by omega⟩
        · exact ⟨h, by omega⟩
      · rintro ⟨h1, h2⟩
        by_cases h : i = i0
        · subst h; exact .inr ⟨rfl, h1⟩
        · exact .inl ⟨h1, by omega⟩
    · rw [e, read_eff, Qx_snoc I.h0]
      have : v.val (xl E σ) = xl E σ i0 := by
        show (if Live fx i0 then Dat.fr i0 1 0 else .con (xl E σ0 i0)).val _ = _
        by_cases h : Live fx i0
        · rw [if_pos h]; have := xl_rng (E := E) (σ := σ) (i := i0); show wrap64 (1 * xl E σ i0 + 0) = _; unfold wrap64; omega
        · rw [if_neg h]; exact dead_same (.inl hσ0) hσ h
      rw [this]
  · -- ㅃ
    cases D with
    | nil => exact .inl (empty e (by decide) (fun _ => rfl) rfl)
    | cons a r =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact .inl ⟨true, m+2, a :: r, i0, ⟨by omega, (fun h => nomatch h), I.sg, I.nd, I.al⟩, fun σ _ => by rw [e]; rfl, .inr ⟨c0, K, by rw [e]; decide, .du e⟩⟩
  · exact .inl (stay (.inr (.inr e)) fun σ _ => by rw [e]; rfl)
  · -- 타
    have e : fetch g k = .sub := by simpa using e
    have np : fetch g k ≠ .printChr := by rw [e]; decide
    have zero : ∀ v : Int, wrap64 (v - v) = 0 := fun v => by rw [Int.sub_self]; rfl
    cases D with
    | nil => exact .inl (empty e (by decide) (fun _ => rfl) rfl)
    | cons a r =>
      by_cases h3 : 3 ≤ m
      · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
        have I' : Inv fx (m+1) (a :: r) i0 := ⟨by omega, (fun h => nomatch h), I.sg, I.nd, I.al⟩
        refine .inl ⟨true, m+1, (a :: r) ++ [.con 0], i0, I'.snoc (v := .con 0) trivial (fun i hi => nomatch hi) (fun i => ?_), fun σ _ => ?_, .inr ⟨c0, K.app _, np, by rw [frt_app (D := a :: r) (List.cons_ne_nil _ _)]; exact .s2 e (by omega) (.inl ⟨by omega, by omega, rfl, rfl⟩)⟩⟩
        · rw [← I.al]; exact ⟨fun h => h.resolve_right (fun h => nomatch h), .inl⟩
        · rw [e, Qx_snoc I'.h0]
          show VEff.ok true [] 21 (Qx _ (m+1) (a :: r) ++ [wrap64 (a.val (xl E σ) - a.val (xl E σ))]) _ = _
          rw [zero]; rfl
      · by_cases h2 : m = 2
        · subst h2
          have q : ∀ σ, vexec wrap64 (fetch g k) 21 (Qx (xl E σ) 2 (a :: r)) ((full E σ).drop i0) = .ok true [] 21 (r.map (Dat.val (xl E σ)) ++ [0]) ((full E σ).drop i0) := fun σ => by
            rw [e]
            show VEff.ok true [] 21 (r.map (Dat.val (xl E σ)) ++ [wrap64 (a.val (xl E σ) - a.val (xl E σ))]) _ = _
            rw [zero]
          cases a with
          | fr i p c => exact (loseA G hne I R rfl (F := (· ++ [0])) (fun σ _ => q σ)).elim
          | con c =>
            have I' : Inv fx 1 r i0 := ⟨Nat.le_refl _, fun _ => rfl, fun d hd => I.sg d (List.mem_cons_of_mem _ hd), I.nd, I.al⟩
            refine .inl ⟨true, 1, r ++ [.con 0], i0, I'.snoc (v := .con 0) trivial (fun i hi => nomatch hi) (fun i => ?_), fun σ _ => ?_, .inr ⟨none, .no, np, .s2 e (by omega) (.inr ⟨Nat.le_refl _, rfl, rfl, rfl⟩)⟩⟩
            · rw [← I'.al]; exact ⟨fun h => h.resolve_right (fun h => nomatch h), .inl⟩
            · rw [q, Qx_snoc I'.h0, Qx_one]; rfl
        · have h1 : m = 1 := by omega
          subst h1
          cases r with
          | nil => exact .inl (short (f := false) (fun σ _ => by rw [e]; rfl) (by rw [e]; decide) fun x => by show 1 < 2; omega)
          | cons b r =>
            -- 둘을 합친 값 v
            have go : ∀ v : Dat, Sg v → (∀ i, v.id = some i → i ∉ ids r) → (∀ i, (i ∈ ids r ∨ v.id = some i) ↔ i ∈ ids (a :: b :: r)) →
                (∀ x : Nat → Int, wrap64 (b.val x - a.val x) = v.val x) → Step E g fx k c0 1 (a :: b :: r) i0 := fun v v1 v2 v3 v5 => by
              have I' : Inv fx 1 (r ++ [v]) i0 := by
                refine ⟨Nat.le_refl _, fun _ => rfl, fun d hd => ?_, ?_, fun i => ?_⟩
                · rcases List.mem_append.1 hd with h | h
                  · exact I.sg d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                  · rw [List.mem_singleton.1 h]; exact v1
                · rw [ids_app, List.nodup_append]
                  exact ⟨nodup_tail (nodup_tail I.nd), by cases v <;> simp [ids, Dat.id], fun a ha b hb e => v2 b (ids_one.1 hb) (e ▸ ha)⟩
                · rw [ids_app, List.mem_append, ids_one, v3, I.al]
              exact ⟨true, 1, r ++ [v], i0, I', fun σ _ => by
                rw [e, Qx_one, Qx_one, List.map_append]
                show VEff.ok true [] 21 (r.map (Dat.val (xl E σ)) ++ [wrap64 (b.val (xl E σ) - a.val (xl E σ))]) _ = _
                rw [v5]; rfl, .inr ⟨none, .no, np, .s1 e⟩⟩
            have nd := I.nd
            cases a with
            | con c =>
              cases b with
              | con d => exact .inl <| go (.con (wrap64 (d - c))) trivial (fun i hi => nomatch hi) (fun i => ⟨fun h => h.resolve_right (fun h => nomatch h), .inl⟩) (fun x => rfl)
              | fr j q d =>
                refine .inl <| go (.fr j q (d - c)) (I.sg (.fr j q d) (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (fun _ hi => by cases hi; exact (List.nodup_cons.1 nd).1) (fun i => ?_) (fun x => ?_)
                · rw [ids_con, ids_fr, List.mem_cons]; show _ ∨ some j = some i ↔ _; rw [Option.some.injEq, or_comm, eq_comm]
                · show wrap64 (wrap64 _ - c) = wrap64 _; rw [wrap_r]; congr 1; omega
            | fr i p c =>
              cases b with
              | con d =>
                refine .inl <| go (.fr i (-p) (d - c)) (by have : p = 1 ∨ p = -1 := I.sg (.fr i p c) (List.mem_cons_self ..); show -p = 1 ∨ -p = -1; omega) (fun _ hi => by cases hi; exact (List.nodup_cons.1 nd).1) (fun j => ?_) (fun x => ?_)
                · rw [ids_fr, ids_con, List.mem_cons]; show _ ∨ some i = some j ↔ _; rw [Option.some.injEq, or_comm, eq_comm]
                · show wrap64 (d - wrap64 _) = wrap64 _; rw [wrap_l]; congr 1; rw [Int.neg_mul]; omega
              | fr j q d => exact (loseB G hne I R rfl e).elim

/-! ### `ㅊ` 이 자유로운 글자를 볼 때와 찍을 때 -/

theorem fuel {n f m' D' i1 σ T} (e : Eff E fx (fetch g k) m D i0 f m' D' i1) (hσ : PickA fx σ) (h : veval wrap64 g (n+1) k 21 (Qx (xl E σ) m D) ((full E σ).drop i0) = some T) :
    ∃ T', veval wrap64 g n (next g k f) 21 (Qx (xl E σ) m' D') ((full E σ).drop i1) = some T' := by
  obtain ⟨T', a, _⟩ := veval_ok (e σ hσ) h; exact ⟨T', a⟩

/-- 자유로운 글자는 정해진 값일 수 없다. -/
theorem not_const {σ i p c v} (h : Picks fx σ) (hi : Live fx i) (hp : p = 1 ∨ p = -1) (hv : ∀ σ, Picks fx σ → wrap64 (p * xl E σ i + c) = v) : False := by
  obtain ⟨a, b, a1, a2, _, a4, _⟩ := pair1 (E := E) h hi
  have h1 := hv a a1; have h2 := hv b a2; rw [a4] at h2
  unfold wrap64 at h1 h2
  rcases hp with rfl | rfl <;> omega

/-- 한 번뿐인 자유로운 글자를 `ㅊ` 이 보면 모순이다. 0 이 되는 값은 많아야 하나이므로, 0 이 아닌 쪽으로 가며 그 글자를 잃는 두 입력이 있다. -/
theorem loseZ (G : Goal Ac) (hne : ∃ σ, Picks fx σ) (I : Inv fx 1 D i0) (R : Runs E Ac g fx k 1 D i0 P) (e : fetch g k = .br) {i p c L} (hD : D = .fr i p c :: L) : False := by
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨h1, h3, hp⟩ := I.live hD
  have h2 := I.nd; rw [hD, ids_fr, List.nodup_cons] at h2
  obtain ⟨a, b, a1, a2, a3, ⟨z1, z2⟩, a4⟩ := pair1' (E := E) hσ h1 (Z := fun v => wrap64 (p * v + c) = 0) fun s s' _ _ z z' => by
    have r1 := xl_rng (E := E) (σ := s) (i := i); have r2 := xl_rng (E := E) (σ := s') (i := i)
    simp only at z z'; unfold wrap64 at z z'
    rcases hp with rfl | rfl <;> omega
  have ev : ∀ σ, ¬ wrap64 (p * xl E σ i + c) = 0 → vexec wrap64 (fetch g k) 21 (Qx (xl E σ) 1 D) ((full E σ).drop i0) = .ok true [] 21 (L.map (Dat.val (xl E σ))) ((full E σ).drop i0) := fun σ h => by
    rw [e, hD, Qx_one]; show VEff.ok (decide (wrap64 (p * xl E σ i + c) ≠ 0)) _ _ _ _ = _; rw [decide_eq_true h]
  have e1 := ev a z1
  rw [maps_eq (x := xl E a) (x' := xl E b) (fun j hj => a4 j (fun h => h2.1 (h ▸ hj)))] at e1
  exact clash G R a1 a2 a3 (fun j hj => a4 j (by omega)) e1 (ev b z2)

theorem chr_code {v : Int} {c : Char} (hc : c.toNat ≠ 0xFFFD) (h : chr v = c) : v = c.toNat := by
  unfold chr at h; split at h
  · rename_i hv
    rw [← h, show (Char.ofNat v.toNat).toNat = v.toNat by unfold Char.ofNat; rw [dif_pos hv.2]; rfl]; omega
  · rw [← h] at hc; exact absurd (by decide) hc

/-- 맨 앞의 값만 다르고 그 값이 둘 다 0 이 아닌 두 실행을 나란히 돌린다. 답이 달라야 하므로 그 값은 살아남는다. -/
theorem wins (hok : ∀ k, Okay' [.sub] (fetch g k)) (G : Goal Ac) {a b} (ha : Picks (fun _ => none) a) (hb : Picks (fun _ => none) b) (hd : Diff a b) {va vb : Int} (hv : va ≠ vb) (za : va ≠ 0) (zb : vb ≠ 0) (hP : P.length ≤ 1) :
    ∀ n n' k m L i T T', Fat g P (k, 21, List.replicate (m+1) va ++ L, i) → veval wrap64 g n k 21 (List.replicate (m+1) va ++ L) i = some T → veval wrap64 g n' k 21 (List.replicate (m+1) vb ++ L) i = some T' →
      Ac a (P ++ T) → Ac b (P ++ T') → Wins g k (m+1) := by
  intro n; induction n with
  | zero => intro n' k m L i T T' _ h; cases h
  | succ n ih =>
    intro n' k m L i T T' F h h' ga gb
    cases n' with
    | zero => cases h'
    | succ n' =>
    -- 같은 상태가 되면 모순이다
    have same : ∀ {f l i'}, vexec wrap64 (fetch g k) 21 (List.replicate (m+1) va ++ L) i = .ok f [] 21 l i' → vexec wrap64 (fetch g k) 21 (List.replicate (m+1) vb ++ L) i = .ok f [] 21 l i' → False := fun e e' => by
      obtain ⟨T1, a1, rfl⟩ := veval_ok e h
      obtain ⟨T2, b1, rfl⟩ := veval_ok e' h'
      have := veval_det _ _ _ _ _ _ _ _ a1 b1; subst this
      exact G.apart ha hb hd ga gb
    have go : ∀ {m' L' i'}, vexec wrap64 (fetch g k) 21 (List.replicate (m+1) va ++ L) i = .ok true [] 21 (List.replicate (m'+1) va ++ L') i' → vexec wrap64 (fetch g k) 21 (List.replicate (m+1) vb ++ L) i = .ok true [] 21 (List.replicate (m'+1) vb ++ L') i' →
        Wins g (next g k true) (m'+1) := fun e e' => by
      obtain ⟨T1, a1, rfl⟩ := veval_ok e h
      obtain ⟨T2, b1, rfl⟩ := veval_ok e' h'
      exact ih _ _ _ _ _ _ _ (by have := F.step e; rwa [List.append_nil] at this) a1 b1 ga gb
    rcases hok k with q | q | q | q | q | q | q | q | ⟨q, _⟩
    · exact .st (.inl q) (go (by rw [q]; rfl) (by rw [q]; rfl))
    · simp only [veval, q, vexec, Option.some.injEq] at h; subst h
      obtain ⟨r, hr⟩ := G.nine ha ga
      rw [List.append_nil] at hr; rw [hr] at hP; simp at hP
    · -- 찍는 값은 정해져 있다
      exfalso
      obtain ⟨T1, _, rfl⟩ := veval_ok (f := true) (o := [chr va]) (s' := 21) (l' := List.replicate m va ++ L) (i' := i) (by rw [q]; rfl) h
      obtain ⟨T2, _, rfl⟩ := veval_ok (f := true) (o := [chr vb]) (s' := 21) (l' := List.replicate m vb ++ L) (i' := i) (by rw [q]; rfl) h'
      obtain ⟨r, hr⟩ := G.nine ha ga
      obtain ⟨r', hr'⟩ := G.nine hb gb
      rcases P with _ | ⟨x, _ | ⟨y, P⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr hr'
        exact hv ((chr_code (by decide) hr.1).trans (chr_code (by decide) hr'.1).symm)
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hr hr'
        exact hv ((chr_code (by decide) hr.2.1).trans (chr_code (by decide) hr'.2.1).symm)
      · simp at hP
    · cases m with
      | zero => exact (same (f := true) (l := L) (i' := i) (by rw [q]; rfl) (by rw [q]; rfl)).elim
      | succ m => exact .po (.inl q) (go (by rw [q]; rfl) (by rw [q]; rfl))
    · have e : ∀ {v : Int}, v ≠ 0 → ∀ l, vexec wrap64 (fetch g k) 21 (v :: l) i = .ok true [] 21 l i := fun h l => by
        rw [q]; show VEff.ok (decide _) _ _ _ _ = _; rw [decide_eq_true h]
      cases m with
      | zero => exact (same (e za L) (e zb L)).elim
      | succ m => exact .po (.inr q) (go (e za _) (e zb _))
    · cases i with
      | nil => exact .st (.inr (.inl q)) (go (L' := L ++ [-1]) (i' := []) (by rw [q]; simp [vexec, ins]) (by rw [q]; simp [vexec, ins]))
      | cons c r => exact .st (.inr (.inl q)) (go (L' := L ++ [(c.toNat : Int)]) (i' := r) (by rw [q]; simp [vexec, ins]) (by rw [q]; simp [vexec, ins]))
    · exact .du q (go (m' := m+1) (L' := L) (i' := i) (by rw [q]; rfl) (by rw [q]; rfl))
    · exact .st (.inr (.inr q)) (go (by rw [q]; rfl) (by rw [q]; rfl))
    · have q : fetch g k = .sub := by simpa using q
      match m with
      | 0 => exact .sub q
      | 1 =>
        refine (same (f := true) (l := L ++ [0]) (i' := i) ?_ ?_).elim
        · rw [q]; show VEff.ok true [] 21 (L ++ [wrap64 (va - va)]) i = _; rw [Int.sub_self]; rfl
        · rw [q]; show VEff.ok true [] 21 (L ++ [wrap64 (vb - vb)]) i = _; rw [Int.sub_self]; rfl
      | m+2 =>
        refine .s2 q (go (L' := L ++ [0]) (i' := i) ?_ ?_)
        · rw [q]; show VEff.ok true [] 21 ((List.replicate (m+1) va ++ L) ++ [wrap64 (va - va)]) i = _; rw [Int.sub_self, List.append_assoc]; rfl
        · rw [q]; show VEff.ok true [] 21 ((List.replicate (m+1) vb ++ L) ++ [wrap64 (vb - vb)]) i = _; rw [Int.sub_self, List.append_assoc]; rfl

/-- `ㅊ` 이 보는 자유로운 글자는 살아남는다. -/
theorem wins_fr (hok : ∀ k, Okay' [.sub] (fetch g k)) (G : Goal Ac) (hne : ∃ σ, Picks fx σ) (I : Inv fx m D i0) (R : Runs E Ac g fx k m D i0 P) (F : Fats E g fx k m D i0 P) (hP : P.length ≤ 1) {i p c L} (hD : D = .fr i p c :: L) : Wins g k m := by
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨h1, h3, hp⟩ := I.live hD
  have h2 := I.nd; rw [hD, ids_fr, List.nodup_cons] at h2
  obtain ⟨a, b, a1, a2, a3, ⟨z1, z2⟩, a4⟩ := pair1' (E := E) hσ h1 (Z := fun v => wrap64 (p * v + c) = 0) fun s s' _ _ z z' => by
    have r1 := xl_rng (E := E) (σ := s) (i := i); have r2 := xl_rng (E := E) (σ := s') (i := i)
    simp only at z z'; unfold wrap64 at z z'
    rcases hp with rfl | rfl <;> omega
  obtain ⟨n, T, ra, ga⟩ := R a (.inl a1)
  obtain ⟨n', T', rb, gb⟩ := R b (.inl a2)
  have Fa := F a a1
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := I.hm; omega⟩
  have q : ∀ σ, Qx (xl E σ) (m+1) D = List.replicate (m+1) (wrap64 (p * xl E σ i + c)) ++ L.map (Dat.val (xl E σ)) := fun σ => by rw [hD]; rfl
  rw [q, maps_eq (x := xl E a) (x' := xl E b) (fun j hj => a4 j (fun h => h2.1 (h ▸ hj))), drop_same fun j hj => a4 j (by omega)] at ra Fa
  rw [q] at rb
  by_cases hv : wrap64 (p * xl E a i + c) = wrap64 (p * xl E b i + c)
  · rw [hv] at ra
    have := veval_det _ _ _ _ _ _ _ _ ra rb; subst this
    exact (G.apart (fam0 a1) (fam0 a2) a3 ga gb).elim
  · exact wins hok G (fam0 a1) (fam0 a2) a3 hv z1 z2 hP _ _ _ _ _ _ _ _ Fa ra rb ga gb

/-- 고를 수 있는 입력이 모두 같은 쪽으로 나가면 그쪽은 0 이 아닌 쪽이고, 한 길로 움직인다. -/
theorem br_same (hne : ∃ σ, Picks fx σ) (I : Inv fx (m+2) D i0) (e : fetch g k = .br) {i p c r} (hD : D = .fr i p c :: r) {f}
    (h : ∀ σ, Picks fx σ → decide (wrap64 (p * xl E σ i + c) ≠ 0) = f) : f = true ∧ Inv fx (m+1) D i0 ∧ Eff E fx (fetch g k) (m+2) D i0 f (m+1) D i0 ∧ Kn E fx (some f) D := by
  obtain ⟨σ, hσ⟩ := hne
  obtain ⟨h1, _, hp⟩ := I.live hD
  subst hD
  refine ⟨?_, I.popm, fun σ hσ => ?_, fun f' hf' => ⟨_, _, rfl, fun σ hσ => (h σ hσ).trans (Option.some.inj hf')⟩⟩
  · cases f
    · exact (not_const (E := E) (v := 0) hσ h1 hp fun σ hσ => by simpa using h σ hσ).elim
    · rfl
  · obtain ⟨a, a1, a2⟩ := cover (E := E) hσ h1
    have := h a a1; rw [a2] at this
    rw [e]; show VEff.ok (decide (wrap64 (p * xl E σ i + c) ≠ 0)) _ _ _ _ = _; rw [this]; rfl

/-- 찍는 값은 상수이고, 지금까지 찍은 것에 따라 45(`-`)나 57(`9`)이다. -/
theorem print_val (G : Goal Ac) (hne : ∃ σ, Picks fx σ) (I : Inv fx m D i0) (R : Runs E Ac g fx k m D i0 P) (hP : P.length ≤ 1) (e : fetch g k = .printChr) (hD : D ≠ []) :
    ∃ c r, D = .con c :: r ∧ (P = [] ∧ c = 45 ∨ P = ['-'] ∧ c = 57) := by
  have hm := I.hm
  cases D with
  | nil => exact absurd rfl hD
  | cons a r =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have key : ∀ σ, Picks fx σ → (P = [] ∧ a.val (xl E σ) = 45 ∨ P = ['-'] ∧ a.val (xl E σ) = 57) := fun σ hσ => by
      obtain ⟨n, T, a1, a2⟩ := R σ (.inl hσ)
      have ev : vexec wrap64 (fetch g k) 21 (Qx (xl E σ) (m+1) (a :: r)) ((full E σ).drop i0) = .ok true [chr (a.val (xl E σ))] 21 (List.replicate m (a.val (xl E σ)) ++ r.map (Dat.val (xl E σ))) ((full E σ).drop i0) := by rw [e]; rfl
      obtain ⟨_, T', _, rfl⟩ := vstep a1 ev
      obtain ⟨q, hq⟩ := G.nine (fam0 hσ) a2
      rcases P with _ | ⟨x, _ | ⟨y, P⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hq
        exact .inl ⟨rfl, chr_code (by decide) hq.1⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hq
        exact .inr ⟨by rw [hq.1], chr_code (by decide) hq.2.1⟩
      · simp at hP
    obtain ⟨σ, hσ⟩ := hne
    cases a with
    | con c => exact ⟨c, r, rfl, key σ hσ⟩
    | fr i p c =>
      obtain ⟨h1, _, h3⟩ := I.live rfl
      exfalso
      rcases key σ hσ with ⟨h, _⟩ | ⟨h, _⟩
      · exact not_const (E := E) (v := 45) hσ h1 h3 fun σ hσ => by
          rcases key σ hσ with h' | h'
          · exact h'.2
          · rw [h] at h'; cases h'.1
      · exact not_const (E := E) (v := 57) hσ h1 h3 fun σ hσ => by
          rcases key σ hσ with h' | h'
          · rw [h] at h'; cases h'.1
          · exact h'.2

/-! ### 묶음 하나를 고정하기 -/

def nf (fx : Nat → Option (List Int)) : Nat :=
  let c := fun γ => if fx γ = none then 0 else 1
  c 0 + c 1 + c 2 + c 3 + c 4
def setf (fx : Nat → Option (List Int)) (γ : Nat) (t : List Int) : Nat → Option (List Int) := fun γ' => if γ' = γ then some t else fx γ'
theorem setf_eq {γ t} : setf fx γ t γ = some t := if_pos rfl
theorem setf_ne {γ γ' t} (h : γ' ≠ γ) : setf fx γ t γ' = fx γ' := if_neg h
theorem nf_set {γ t} (h : γ < 5) (h' : fx γ = none) : nf (setf fx γ t) = nf fx + 1 := by
  have : γ = 0 ∨ γ = 1 ∨ γ = 2 ∨ γ = 3 ∨ γ = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [nf, setf, h'] <;> omega
theorem free {fx} (h : nf fx ≤ 4) : ∃ γ < 5, fx γ = none := by
  apply Classical.byContradiction; intro hno
  have c : ∀ γ < 5, fx γ ≠ none := fun γ h1 h2 => hno ⟨γ, h1, h2⟩
  unfold nf at h; simp only [if_neg (c 0 (by omega)), if_neg (c 1 (by omega)), if_neg (c 2 (by omega)), if_neg (c 3 (by omega)), if_neg (c 4 (by omega))] at h
  omega

theorem setf_pick {a σ : Asg} {γ} (h1 : fx γ = none) (h : Picks (setf fx γ (a γ)) σ) : Picks fx σ :=
  fun γ' hγ' => ⟨(h γ' hγ').1, fun t ht => (h γ' hγ').2 t (by rw [setf_ne (fun e => by rw [e, h1] at ht; cases ht)]; exact ht)⟩
theorem setf_fam {a σ : Asg} {γ} (h1 : fx γ = none) (h : PickA (setf fx γ (a γ)) σ) : PickA fx σ := by
  rcases h with h | ⟨σ0, γ', h, h3, h4, rfl⟩
  · exact .inl (setf_pick h1 h)
  · refine .inr ⟨σ0, γ', setf_pick h1 h, h3, ?_, rfl⟩
    by_cases e : γ' = γ
    · rw [e]; exact h1
    · rwa [setf_ne e] at h4

/-- 묶음 γ 의 글자를 a 의 값으로 바꾼 큐 -/
def fix (x : Nat → Int) (γ : Nat) : Dat → Dat
  | .con c => .con c
  | .fr j q d => if gp j = γ then .con (wrap64 (q * x j + d)) else .fr j q d
theorem fix_id {x γ d j} : (fix x γ d).id = some j ↔ d.id = some j ∧ gp j ≠ γ := by
  cases d with
  | con c => exact ⟨(fun h => nomatch h), fun h => nomatch h.1⟩
  | fr i q d =>
    show (if gp i = γ then Dat.con _ else .fr i q d).id = some j ↔ some i = some j ∧ _
    by_cases h : gp i = γ
    · rw [if_pos h]; exact ⟨(fun h => nomatch h), fun h' => by have := Option.some.inj h'.1; subst this; exact absurd h h'.2⟩
    · rw [if_neg h]; exact ⟨fun h' => ⟨h', by have := Option.some.inj h'; subst this; exact h⟩, fun h' => h'.1⟩
theorem fix_ids {x γ} : ∀ D : List Dat, ids (D.map (fix x γ)) = (ids D).filter fun j => decide (gp j ≠ γ) := by
  intro D; induction D with
  | nil => rfl
  | cons d D ih =>
    cases d with
    | con c => exact ih
    | fr i q d =>
      rw [ids_fr, List.filter_cons, List.map_cons]
      by_cases h : gp i = γ
      · rw [show fix x γ (.fr i q d) = .con _ from if_pos h, if_neg (by simp [h])]; exact ih
      · rw [show fix x γ (.fr i q d) = .fr i q d from if_neg h, if_pos (by simp [h]), ids_fr, ih]

theorem Inv.fix (I : Inv fx m D i0) {a : Asg} {γ} : Inv (setf fx γ (a γ)) m (D.map (fix (xl E a) γ)) i0 := by
  refine ⟨I.hm, fun h => I.h0 (List.map_eq_nil_iff.1 h), fun d hd => ?_, ?_, fun j => ?_⟩
  · obtain ⟨d, h, rfl⟩ := List.mem_map.1 hd
    cases d with
    | con c => trivial
    | fr j q d =>
      show Sg (if gp j = γ then _ else _); split
      · trivial
      · exact I.sg _ h
  · rw [fix_ids]; exact I.nd.sublist List.filter_sublist
  · rw [fix_ids, List.mem_filter, I.al]
    unfold Live
    by_cases e : gp j = γ
    · rw [e, setf_eq]; simp
    · rw [setf_ne e]; simp [e]
theorem fix_val (I : Inv fx m D i0) {a γ σ} (ha : Picks fx a) (hσ : PickA (setf fx γ (a γ)) σ) : Qx (xl E σ) m (D.map (fix (xl E a) γ)) = Qx (xl E σ) m D := by
  have hA : Picks (setf fx γ (a γ)) a := fun γ' h' => ⟨(ha γ' h').1, fun t ht => by
    by_cases e : γ' = γ
    · subst e; rw [setf_eq] at ht; exact Option.some.inj ht
    · rw [setf_ne e] at ht; exact (ha γ' h').2 t ht⟩
  have hv : ∀ d, (Blind.fix (xl E a) γ d).val (xl E σ) = d.val (xl E σ) := fun d => by
    cases d with
    | con c => rfl
    | fr j q d =>
      show (if gp j = γ then Dat.con _ else .fr j q d).val _ = _; split
      · rename_i e
        show wrap64 _ = wrap64 _
        rw [dead_same (.inl hA) hσ (i := j) fun h => by have := h.2; rw [e, setf_eq] at this; cases this]
      · rfl
  cases D with
  | nil => rfl
  | cons d D =>
    show List.replicate m ((Blind.fix _ γ d).val _) ++ (D.map _).map _ = _
    rw [hv, List.map_map]; congr 1
    exact List.map_congr_left fun d _ => hv d

/-! ### 두 글자까지 찍는다 -/

theorem late {φ : Front → Nat} (hok : ∀ k, Okay' [.sub] (fetch g k)) (K : Rank g φ) (G : Goal Ac) :
    ∀ u n fx k m D i0 P σ T c0, nf fx + u = 5 → Inv fx m D i0 → Runs E Ac g fx k m D i0 P → Fats E g fx k m D i0 P → Kn E fx c0 D → Seen g ⟨k, m, frt D, c0⟩ → P.length ≤ 1 →
      (Can g ⟨k, m, frt D, c0⟩ → nf fx + φ ⟨k, m, frt D, c0⟩ ≤ 2 * (P.length + 1)) → Picks fx σ → veval wrap64 g n k 21 (Qx (xl E σ) m D) ((full E σ).drop i0) = some T → False := by
  have deadend : ∀ {fx k m D i0 P σ n T c0}, Inv fx m D i0 → Kn E fx c0 D → Runs E Ac g fx k m D i0 P → Fats E g fx k m D i0 P → P.length ≤ 1 → Picks fx σ →
      veval wrap64 g n k 21 (Qx (xl E σ) m D) ((full E σ).drop i0) = some T → Can g ⟨k, m, frt D, c0⟩ := by
    intro fx k m D i0 P σ n T c0 I C R F hP hσ hT
    apply Classical.byContradiction; intro hc
    have := mute hok hP n _ _ _ _ _ _ T hc (C.rl I.h0 I.hm hσ) (F σ hσ) hT
    subst this
    obtain ⟨n', T', a1, a2⟩ := R σ (.inl hσ)
    have := veval_det _ _ _ _ _ _ _ _ hT a1; subst this
    obtain ⟨r, hr⟩ := G.nine (fam0 hσ) a2
    rw [List.append_nil] at hr; rw [hr] at hP; simp at hP
  intro u; induction u with
  | zero =>
    intro n fx k m D i0 P σ T c0 hu I R F C _ hP hN hσ hT
    have := hN (deadend I C R F hP hσ hT); omega
  | succ u ihu =>
    intro n; induction n with
    | zero => intro fx k m D i0 P σ T c0 _ _ _ _ _ _ _ _ _ h; cases h
    | succ n ih =>
      intro fx k m D i0 P σ T c0 hu I R F C hr hP hN hσ hT
      have hc := deadend I C R F hP hσ hT
      replace hN := hN hc
      rcases stepx G ⟨σ, hσ⟩ (hok k) I R hP C with ⟨f, m', D', i1, I', e, hf⟩ | ⟨hb, i, p, c, r, hD⟩ | ⟨hp, hD⟩
      · -- 한 가지로 움직인다
        obtain ⟨T', hT'⟩ := fuel e (.inl hσ) hT
        rcases hf with ⟨h1, h2⟩ | ⟨c', C', hp, mv⟩
        · have := (F σ hσ).now hP h1; have h3 := h2 (xl E σ); simp only at this; omega
        · exact ih fx _ m' D' i1 P σ T' c' hu I' (R.next e) (F.next e) C' (.go hr mv) hP (fun hc' => by have := K.fw _ _ hr hp mv hc'; omega) hσ hT'
      · -- `ㅊ` 이 자유로운 글자를 본다
        obtain ⟨hl, _, _⟩ := I.live hD
        by_cases h1 : m = 1
        · subst h1; exact loseZ G ⟨σ, hσ⟩ I R hb hD
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by have := I.hm; omega⟩
        have hf : frt D = true := by rw [hD]; rfl
        -- 모두 같은 쪽으로 가면 값을 치르지 않는다
        have same : ∀ f, (c0 = none ∨ c0 = some f) → (∀ σ, Picks fx σ → decide (wrap64 (p * xl E σ i + c) ≠ 0) = f) → False := fun f h0 h => by
          obtain ⟨ht, I', e, C'⟩ := br_same ⟨σ, hσ⟩ I hb hD h
          obtain ⟨T', hT'⟩ := fuel e (.inl hσ) hT
          have mv : Drift g ⟨k, m+2, frt D, c0⟩ ⟨next g k f, m+1, frt D, some f⟩ := .br hb h0 (fun _ => ht) (.inl ⟨by omega, rfl, rfl, rfl⟩)
          exact ih fx _ (m+1) D i0 P σ T' _ hu I' (R.next e) (F.next e) C' (.go hr mv) hP (fun hc' => by have := K.fw _ _ hr (by rw [hb]; decide) mv hc'; omega) hσ hT'
        cases c0 with
        | some f =>
          obtain ⟨a, r', e, h⟩ := C f rfl
          rw [hD] at e; cases e
          exact same f (.inr rfl) h
        | none =>
        rw [hf] at hr hc hN
        obtain ⟨b, hlt⟩ := K.br k _ hr hb (by omega) hc (wins_fr hok G ⟨σ, hσ⟩ I R F hP hD)
        by_cases hex : ∃ a, Picks fx a ∧ decide (wrap64 (p * xl E a i + c) ≠ 0) = b
        · -- `φ` 가 주는 쪽으로 가는 입력이 있으면 그 글자의 묶음을 고정한다
          obtain ⟨a, ha, hv⟩ := hex
          have I1 := I.fix (E := E) (a := a) (γ := gp i)
          have eD : D.map (Blind.fix (xl E a) (gp i)) = .con (wrap64 (p * xl E a i + c)) :: r.map (Blind.fix (xl E a) (gp i)) := by
            rw [hD, List.map_cons, show Blind.fix (xl E a) (gp i) (.fr i p c) = _ from if_pos rfl]
          rw [eD] at I1
          have kv : ∀ f, some b = some f → decide (wrap64 (p * xl E a i + c) ≠ 0) = f := fun f h => hv.trans (Option.some.inj h)
          have I2 := I1.popm
          have q : ∀ x, Qx x (m+2) (.con (wrap64 (p * xl E a i + c)) :: r.map (Blind.fix (xl E a) (gp i))) = wrap64 (p * xl E a i + c) :: Qx x (m+1) (.con (wrap64 (p * xl E a i + c)) :: r.map (Blind.fix (xl E a) (gp i))) := fun _ => rfl
          have R1 : Runs E Ac g (setf fx (gp i) (a (gp i))) k (m+2) (D.map (Blind.fix (xl E a) (gp i))) i0 P := fun σ h => by
            rw [fix_val I ha h]; exact R σ (setf_fam hl.2 h)
          have F1 : Fats E g (setf fx (gp i) (a (gp i))) k (m+2) (D.map (Blind.fix (xl E a) (gp i))) i0 P := fun σ h => by
            rw [fix_val I ha (.inl h)]; exact F σ (setf_pick hl.2 h)
          have e : Eff E (setf fx (gp i) (a (gp i))) (fetch g k) (m+2) (D.map (Blind.fix (xl E a) (gp i))) i0 b (m+1) (.con (wrap64 (p * xl E a i + c)) :: r.map (Blind.fix (xl E a) (gp i))) i0 := fun σ _ => by
            rw [hb, eD, q]; show VEff.ok (decide (wrap64 (p * xl E a i + c) ≠ 0)) _ _ _ _ = _; rw [hv]
          have ha' : Picks (setf fx (gp i) (a (gp i))) a := fun γ' h' => ⟨(ha γ' h').1, fun t ht => by
            by_cases e : γ' = gp i
            · rw [e, setf_eq] at ht; rw [e]; exact Option.some.inj ht
            · rw [setf_ne e] at ht; exact (ha γ' h').2 t ht⟩
          obtain ⟨n', T', c1, _⟩ := (R1.next e) a (.inl ha')
          have hs := nf_set (t := a (gp i)) hl.1 hl.2
          exact ihu n' _ _ (m+1) _ i0 P a T' _ (by omega) I2 (R1.next e) (F1.next e) (.con kv) (.pay hr hb (by omega)) hP (fun hc' => by have := hlt hc'; show nf _ + φ ⟨next g k b, m+2-1, false, some b⟩ ≤ _; omega) ha' c1
        · exact same (!b) (.inl rfl) fun a ha => Classical.byContradiction fun h => hex ⟨a, ha, by
            generalize decide (wrap64 (p * xl E a i + c) ≠ 0) = z at h ⊢; cases z <;> cases b <;> simp at h ⊢⟩
      · -- 찍는다
        obtain ⟨c, r, hD, hv⟩ := print_val G ⟨σ, hσ⟩ I R hP hp hD
        subst hD
        have hc0 : c ≠ 0 := by rcases hv with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        obtain ⟨m', D', c', I', q, C', pp⟩ := I.popk (E := E) (c := some true) fun f h => by rw [← Option.some.inj h]; exact decide_eq_true hc0
        have mv : Drift g ⟨k, m, false, c0⟩ ⟨next g k true, m', frt D', c'⟩ := .pr hp pp
        have ev : ∀ σ, vexec wrap64 (fetch g k) 21 (Qx (xl E σ) m (.con c :: r)) ((full E σ).drop i0) = .ok true [chr c] 21 (Qx (xl E σ) m' D') ((full E σ).drop i0) := fun σ => by rw [hp, q]; rfl
        have R' : Runs E Ac g fx (Aheui.next g k true) m' D' i0 (P ++ [chr c]) := fun σ hσ => by
          obtain ⟨n, T, a1, a2⟩ := R σ hσ
          obtain ⟨n', T', b1, rfl⟩ := vstep a1 (ev σ)
          exact ⟨n', T', b1, by rw [List.append_assoc]; exact a2⟩
        have F' : Fats E g fx (Aheui.next g k true) m' D' i0 (P ++ [chr c]) := fun σ hσ => (F σ hσ).step (ev σ)
        rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨T', hT', _⟩ := veval_ok (ev σ) hT
          exact ih fx _ m' D' i0 _ σ T' _ hu I' R' F' C' (.go hr mv) (by simp) (fun _ => by
            have := K.le ⟨Aheui.next g k true, m', frt D', c'⟩; simp only [List.length_nil, List.nil_append, List.length_cons] at hN ⊢; omega) hσ hT'
        · -- 둘째 글자: -1000 을 넣어도 `9` 를 찍는다
          obtain ⟨γ, g1, g3⟩ := free (fx := fx) (by simp at hN; omega)
          obtain ⟨_, T', _, a2⟩ := R' _ (.inr ⟨σ, γ, hσ, g1, g3, rfl⟩)
          obtain ⟨q, hq⟩ := G.one (fam0 hσ) g1 a2
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at hq
          exact absurd hq.2.1 (by decide)

end Aheui.Blind
#print axioms Aheui.Blind.stepx
#print axioms Aheui.Blind.late
