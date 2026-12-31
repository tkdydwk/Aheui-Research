import Carry
/-! # `라` 와 `파`: `9` 는 뒤로 가지 못한다
  산술이 `라` 뿐이면 x 를 y 로 나눈 나머지는 y 보다 작다. x 가 y 보다 작으면 x 그대로 큐의 뒤로 가지만 그때 y 가 없어진다. 가장 큰 숫자 `9` 는 다시 만들 수도, 뒤로 보낼 수도 없다.
  `상` 뒤에 9 와 d 를 차례로 넣는다. d 는 읽던 줄의 나머지에 없는 숫자(2~8)이고, 그 뒤에는 9 와 d 를 다시 넣지 않는다. 정답에서는 d 와 9 가 음수들보다 뒤에, 이 차례로 나온다.
  * 음수를 한 줄 찍을 때마다 앞쪽 글자가 하나씩 없어진다(`Carry.lean` 과 같다). `파` 로 `9` 를 붙들고 있어도, d 를 지나려면 d 를 버리거나 `9` 로 나누어야 한다. 나누면 `9` 가 없어진다.
  * d 를 버리고 `9` 를 붙든 채로는 나눗셈을 할 수 없다. 그러니 d 를 다시 만들 수 없다. -/
namespace Aheui
open Wall

/-- 명령: ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 라 파 -/
def Omw (o : Op) : Prop := o = .nop ∨ o = .halt ∨ o = .printChr ∨ o = .pop ∨ o = .br ∨ o = .readChr ∨ o = .dup ∨ o = .sel 21 ∨ o = .mod ∨ o = .swap

variable {w : Int → Int} {g : List (List Char)}

/-- 큐와 남은 입력을 이은 줄이 S 이고 큐의 길이가 q 인 상태에서 T 를 찍고 멈춘다. -/
def Wk (w : Int → Int) (g : List (List Char)) (n q : Nat) (S : List Int) (T : List Char) : Prop :=
  ∃ k l i, l ++ cds i = S ∧ l.length = q ∧ veval w g n k 21 l i = some T

/-- 한 걸음. 맨 앞의 값 a 는 j 개 더 있다. -/
inductive Nx (w : Int → Int) (g : List (List Char)) (n q j : Nat) (a : Int) (R : List Int) (T : List Char) : Prop where
  | done : T = [] → Nx w g n q j a R T
  | stay {q'} : q ≤ q' → Wk w g n q' (List.replicate j a ++ a :: R) T → Nx w g n q j a R T
  | eof {q'} : q ≤ q' → Wk w g n q' (List.replicate j a ++ a :: (R ++ [-1])) T → Nx w g n q j a R T
  | dup : 1 ≤ q → Wk w g n (q+1) (List.replicate (j+1) a ++ a :: R) T → Nx w g n q j a R T
  | pop {j'} : j = j'+1 → Wk w g n (q-1) (List.replicate j' a ++ a :: R) T → Nx w g n q j a R T
  | pop0 : j = 0 → Wk w g n (q-1) R T → Nx w g n q j a R T
  | pr {j' T'} : T = chr a :: T' → j = j'+1 → Wk w g n (q-1) (List.replicate j' a ++ a :: R) T' → Nx w g n q j a R T
  | pr0 {T'} : T = chr a :: T' → j = 0 → Wk w g n (q-1) R T' → Nx w g n q j a R T
  | m2 {j' t u} : a ≠ 0 → j = j'+2 → R = t ++ u → q = j'+3+t.length → Wk w g n (q-1) (List.replicate j' a ++ a :: (t ++ w (a.fmod a) :: u)) T → Nx w g n q j a R T
  | m1 {t u} : a ≠ 0 → j = 1 → R = t ++ u → q = 2+t.length → Wk w g n (q-1) (t ++ w (a.fmod a) :: u) T → Nx w g n q j a R T
  | m0 {b t u} : a ≠ 0 → j = 0 → R = b :: (t ++ u) → q = 2+t.length → Wk w g n (q-1) (t ++ w (b.fmod a) :: u) T → Nx w g n q j a R T
  | sw {b R'} : j = 0 → R = b :: R' → 2 ≤ q → Wk w g n q (b :: a :: R') T → Nx w g n q j a R T

theorem rep_snoc (j : Nat) (a : Int) (R) : List.replicate j a ++ a :: R = a :: (List.replicate j a ++ R) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.cons_append, ih]; rfl
/-- 앞에서 j + 1 개는 a 이다. -/
theorem split_rep {a : Int} : ∀ {j : Nat} {t u R : List Int}, t ++ u = List.replicate j a ++ R → j ≤ t.length → ∃ t', t = List.replicate j a ++ t' ∧ t' ++ u = R
  | 0, t, u, R, h, _ => ⟨t, rfl, h⟩
  | j+1, [], u, R, h, h' => by simp at h'
  | j+1, c :: t, u, R, h, h' => by
    rw [List.replicate_succ, List.cons_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨t', e1, e2⟩ := split_rep h.2 (by simpa using h')
    exact ⟨t', by rw [h.1, e1]; rfl, e2⟩

theorem nx (hok : ∀ k, Omw (fetch g k)) {n q j a R T} (hj : j = 0 ∨ j + 1 ≤ q) (h : Wk w g (n+1) q (List.replicate j a ++ a :: R) T) : Nx w g n q j a R T := by
  obtain ⟨k, l, i, hs, hl, h⟩ := h
  have go : ∀ {f l' i'}, vexec w (fetch g k) 21 l i = .ok f [] 21 l' i' → ∀ S, l' ++ cds i' = S → Wk w g n l'.length S T := fun {f l' i'} e S hS => by
    obtain ⟨y, e1, e2⟩ := veval_ok e h
    exact ⟨_, l', i', hS, rfl, by rw [e1, e2]; rfl⟩
  have same : ∀ {f}, vexec w (fetch g k) 21 l i = .ok f [] 21 l i → Nx w g n q j a R T := fun e => .stay (Nat.le_refl q) (hl ▸ go e _ hs)
  have hd : ∀ {v t}, l = v :: t → v = a ∧ (∀ j', j = j' + 1 → t ++ cds i = List.replicate j' a ++ a :: R) ∧ (j = 0 → t ++ cds i = R) := by
    intro v t e; subst e
    rcases j with _ | j
    · simp only [List.cons_append, List.replicate_zero, List.nil_append, List.cons.injEq] at hs
      exact ⟨hs.1, (fun _ h => by cases h), fun _ => hs.2⟩
    · simp only [List.cons_append, List.replicate_succ, List.cons.injEq] at hs
      exact ⟨hs.1, (fun j' h => by cases h; exact hs.2), fun h => by cases h⟩
  have pop : ∀ {v t f}, l = v :: t → vexec w (fetch g k) 21 l i = .ok f [] 21 t i → Nx w g n q j a R T := fun {v t f} e ex => by
    obtain ⟨_, d1, d0⟩ := hd e
    have hq : t.length = q - 1 := by rw [← hl, e]; simp
    rcases hjj : j with _ | j'
    · exact .pop0 rfl (hq ▸ go ex _ (d0 hjj))
    · exact .pop rfl (hq ▸ go ex _ (d1 _ hjj))
  rcases hok k with e | e | e | e | e | e | e | e | e | e
  · exact same (f := true) (by rw [e]; rfl)
  · simp only [veval, e, vexec] at h; cases h; exact .done rfl
  · rcases hc : l with _ | ⟨v, t⟩
    · exact same (f := false) (by rw [e, hc]; rfl)
    · obtain ⟨rfl, d1, d0⟩ := hd hc
      obtain ⟨y, e1, rfl⟩ := veval_ok (f := true) (o := [chr v]) (s' := 21) (l' := t) (i' := i) (by rw [e, hc]; rfl) h
      have hq : t.length = q - 1 := by rw [← hl, hc]; simp
      rcases hjj : j with _ | j'
      · exact .pr0 rfl rfl ⟨_, t, i, d0 hjj, hq, e1⟩
      · exact .pr rfl rfl ⟨_, t, i, d1 _ hjj, hq, e1⟩
  · rcases hc : l with _ | ⟨v, t⟩
    · exact same (f := false) (by rw [e, hc]; rfl)
    · exact pop hc (f := true) (by rw [e, hc]; rfl)
  · rcases hc : l with _ | ⟨v, t⟩
    · exact same (f := false) (by rw [e, hc]; rfl)
    · exact pop hc (f := decide (v ≠ 0)) (by rw [e, hc]; rfl)
  · rcases hi : i with _ | ⟨c, r⟩
    · refine .eof (q' := (l ++ [-1]).length) (by simp; omega) (go (f := true) (l' := l ++ [-1]) (i' := []) (by rw [e, hi]; rfl) _ ?_)
      rw [hi] at hs; simp only [cds, List.map_nil, List.append_nil] at hs ⊢; rw [hs]; simp
    · refine .stay (q' := (l ++ [(c.toNat : Int)]).length) (by simp; omega) (go (f := true) (l' := l ++ [(c.toNat : Int)]) (i' := r) (by rw [e, hi]; rfl) _ ?_)
      rw [← hs, hi]; simp [cds]
  · rcases hc : l with _ | ⟨v, t⟩
    · exact same (f := false) (by rw [e, hc]; rfl)
    · obtain ⟨rfl, d1, d0⟩ := hd hc
      have := go (f := true) (l' := v :: v :: t) (i' := i) (by rw [e, hc]; rfl) (List.replicate (j+1) v ++ v :: R) (by rw [List.replicate_succ]; show v :: (v :: t ++ cds i) = v :: (List.replicate j v ++ v :: R); rw [← hs, hc])
      rw [show (v :: v :: t).length = q + 1 by rw [← hl, hc]; rfl] at this
      exact .dup (by rw [← hl, hc]; simp) this
  · exact same (f := true) (by rw [e]; rfl)
  · rcases hc : l with _ | ⟨v, _ | ⟨u, t⟩⟩
    · exact same (f := false) (by rw [e, hc]; rfl)
    · exact same (f := false) (by rw [e, hc]; rfl)
    · obtain ⟨rfl, d1, d0⟩ := hd hc
      have hq : (t ++ [w (u.fmod v)]).length = q - 1 := by rw [← hl, hc]; simp
      have hq' : q = 2 + t.length := by rw [← hl, hc]; simp; omega
      by_cases h0 : v = 0
      · simp only [veval, e, hc, h0, vexec, vbin, binFun, if_true] at h; cases h
      have ex : vexec w (fetch g k) 21 l i = .ok true [] 21 (t ++ [w (u.fmod v)]) i := by rw [e, hc]; simp only [vexec, vbin, binFun, if_neg h0]; rfl
      have G := fun S h => hq ▸ go ex S h
      rcases hjj : j with _ | _ | j'
      · have := d0 hjj
        exact .m0 h0 rfl (t := t) (u := cds i) this.symm hq' (G _ (by simp))
      · have := d1 0 hjj
        simp only [List.replicate_zero, List.nil_append, List.cons_append, List.cons.injEq] at this
        exact .m1 h0 rfl (t := t) (u := cds i) this.2.symm hq' (G _ (by rw [this.1]; simp))
      · have := d1 (j'+1) hjj
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at this
        obtain ⟨u1, this⟩ := this
        obtain ⟨t', e1, e2⟩ := split_rep (j := j'+1) (a := v) (t := t) (u := cds i) (R := R) (by rw [this, List.replicate_succ, List.cons_append, rep_snoc]) (by omega)
        refine .m2 h0 rfl e2.symm (by rw [hq', e1]; simp; omega) (G _ ?_)
        rw [u1, e1, rep_snoc, List.replicate_succ]; simp
  · rcases hc : l with _ | ⟨v, _ | ⟨u, t⟩⟩
    · exact same (f := false) (by rw [e, hc]; rfl)
    · exact same (f := false) (by rw [e, hc]; rfl)
    · obtain ⟨rfl, d1, d0⟩ := hd hc
      have hq : (u :: v :: t).length = q := by rw [← hl, hc]; rfl
      have ex : vexec w (fetch g k) 21 l i = .ok true [] 21 (u :: v :: t) i := by rw [e, hc]; rfl
      rcases hjj : j with _ | j'
      · exact .sw rfl (d0 hjj).symm (by rw [← hq]; simp) (hq ▸ go ex _ rfl)
      · have := d1 _ hjj
        have hu : u = v := by
          rw [rep_snoc] at this; simp only [List.cons_append, List.cons.injEq] at this; exact this.1
        refine .stay (Nat.le_refl q) (hq ▸ go ex _ ?_)
        rw [← hjj, ← hs, hc, hu]

theorem nx0 (hok : ∀ k, Omw (fetch g k)) {n q T} (h : Wk w g (n+1) q [] T) : T = [] ∨ ∃ q', Wk w g n q' [] T ∨ Wk w g n q' [-1] T := by
  obtain ⟨k, l, i, hs, hl, h⟩ := h
  obtain ⟨rfl, hi⟩ := List.append_eq_nil_iff.1 hs
  have hi : i = [] := by simpa [cds] using hi
  subst hi
  have go : ∀ {f l'}, vexec w (fetch g k) 21 [] [] = .ok f [] 21 l' [] → Wk w g n l'.length l' T := fun {f l'} e => by
    obtain ⟨y, e1, e2⟩ := veval_ok e h
    exact ⟨_, l', [], by simp [cds], rfl, by rw [e1, e2]; rfl⟩
  rcases hok k with e | e | e | e | e | e | e | e | e | e
  · exact .inr ⟨_, .inl (go (f := true) (by rw [e]; rfl))⟩
  · simp only [veval, e, vexec] at h; cases h; exact .inl rfl
  · exact .inr ⟨_, .inl (go (f := false) (by rw [e]; rfl))⟩
  · exact .inr ⟨_, .inl (go (f := false) (by rw [e]; rfl))⟩
  · exact .inr ⟨_, .inl (go (f := false) (by rw [e]; rfl))⟩
  · exact .inr ⟨_, .inr (go (f := true) (by rw [e]; rfl))⟩
  · exact .inr ⟨_, .inl (go (f := false) (by rw [e]; rfl))⟩
  · exact .inr ⟨_, .inl (go (f := true) (by rw [e]; rfl))⟩
  · exact .inr ⟨_, .inl (go (f := false) (by rw [e]; rfl))⟩
  · exact .inr ⟨_, .inl (go (f := false) (by rw [e]; rfl))⟩

theorem md_tab : ∀ a < 58, ∀ b < 58, a ≠ 0 → 0 ≤ ((b : Nat) : Int).fmod (a : Nat) ∧ ((b : Nat) : Int).fmod (a : Nat) < a ∧ (((b : Nat) : Int).fmod (a : Nat) = b ∨ ((b : Nat) : Int).fmod (a : Nat) < 48) := by decide +kernel
theorem md_lt : ∀ a < 58, ∀ b < a, ((b : Nat) : Int).fmod (a : Nat) = b := by decide +kernel
theorem md_eq : ∀ a < 58, ((a : Nat) : Int).fmod (a : Nat) = 0 := by decide +kernel
theorem md_neg : ∀ a < 58, a ≠ 0 → 0 ≤ (-1 : Int).fmod (a : Nat) ∧ (-1 : Int).fmod (a : Nat) < a := by decide
theorem md_one : ∀ b < 59, (((b : Nat) : Int) - 1).fmod (-1) = 0 := by decide

section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v)
include hw
/-- 나머지는 0 이상 56 이하이다. -/
theorem md_rng {a b : Int} (ha : -1 ≤ a ∧ a ≤ 57) (h0 : a ≠ 0) (hb : -1 ≤ b ∧ b ≤ 57) : 0 ≤ w (b.fmod a) ∧ w (b.fmod a) ≤ 56 := by
  by_cases a1 : a = -1
  · subst a1
    have := md_one (b + 1).toNat (by omega)
    rw [show (((b + 1).toNat : Nat) : Int) - 1 = b by omega] at this
    rw [this, hw _ (by omega) (by omega)]; omega
  · by_cases b1 : b = -1
    · subst b1
      have := md_neg a.toNat (by omega) (by omega)
      rw [show ((a.toNat : Nat) : Int) = a by omega] at this
      rw [hw _ (by omega) (by omega)]; omega
    · have := md_tab a.toNat (by omega) b.toNat (by omega) (by omega)
      rw [show ((a.toNat : Nat) : Int) = a by omega, show ((b.toNat : Nat) : Int) = b by omega] at this
      rw [hw _ (by omega) (by omega)]; omega
theorem md_self {a : Int} (ha : -1 ≤ a ∧ a ≤ 57) (h0 : a ≠ 0) : w (a.fmod a) = 0 := by
  by_cases a1 : a = -1
  · subst a1; exact hw 0 (by omega) (by omega)
  · have := md_eq a.toNat (by omega)
    rw [show ((a.toNat : Nat) : Int) = a by omega] at this
    rw [this]; exact hw 0 (by omega) (by omega)
/-- 음수가 아니면 나머지는 그대로이거나 48 보다 작다. 1 로 나누거나 0, 1 을 나누면 0, 1 이다. -/
theorem md_pos {a b : Int} (ha : 0 ≤ a ∧ a ≤ 57) (h0 : a ≠ 0) (hb : 0 ≤ b ∧ b ≤ 57) : (w (b.fmod a) = b ∨ w (b.fmod a) < 48) ∧ (ltr (w (b.fmod a)) = true → ltr a = true ∧ ltr b = true) := by
  have := md_tab a.toNat (by omega) b.toNat (by omega) (by omega)
  rw [show ((a.toNat : Nat) : Int) = a by omega, show ((b.toNat : Nat) : Int) = b by omega] at this
  rw [hw _ (by omega) (by omega)]
  refine ⟨this.2.2, fun h => ?_⟩
  unfold ltr at h ⊢; simp only [decide_eq_true_eq] at h ⊢
  have := md_lt a.toNat (by omega) b.toNat
  rw [show ((a.toNat : Nat) : Int) = a by omega, show ((b.toNat : Nat) : Int) = b by omega] at this
  constructor
  · omega
  · constructor
    · intro e; subst e; omega
    · intro e; subst e
      by_cases a1 : a = 1
      · omega
      · have := this (by omega); omega

/-- `9` 가 없어졌으면 다시 나오지 않는다. -/
theorem dead9 (hok : ∀ k, Omw (fetch g k)) : ∀ n q S T, (∀ v ∈ S, -1 ≤ v ∧ v ≤ 56) → Wk w g n q S T → '9' ∉ T := by
  intro n; induction n with
  | zero => intro q S T _ h; obtain ⟨_, _, _, _, _, h⟩ := h; cases h
  | succ n ih =>
    intro q S T hS h
    rcases S with _ | ⟨a, R⟩
    · rcases nx0 hok h with rfl | ⟨q', h | h⟩
      · simp
      · exact ih _ _ _ hS h
      · exact ih _ _ _ (by simp) h
    · have ha := hS a (by simp)
      have hR : ∀ v ∈ R, -1 ≤ v ∧ v ≤ 56 := fun v hv => hS v (by simp [hv])
      have ca : '9' ≠ chr a := fun h => by have := chr_code (c := '9') (by decide) h.symm; have : a = 57 := this; omega
      have N := nx hok (j := 0) (.inl rfl) h
      clear h
      rcases N with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨e, _⟩ | ⟨_, h⟩ | ⟨_, e, _⟩ | ⟨rfl, _, h⟩ | ⟨_, e, _⟩ | ⟨_, e, _⟩ | ⟨h0, _, rfl, _, h⟩ | ⟨_, rfl, _, h⟩
      · subst h; simp
      · exact ih _ _ _ hS h
      · refine ih _ _ _ (fun v hv => ?_) h
        rcases List.mem_cons.1 hv with q | q
        · omega
        · rcases List.mem_append.1 q with q | q
          · exact hR v q
          · rw [List.mem_singleton.1 q]; omega
      · refine ih _ _ _ (fun v hv => ?_) h
        rcases List.mem_cons.1 hv with q | q
        · omega
        · exact hS v q
      · cases e
      · exact ih _ _ _ hR h
      · cases e
      · simp only [List.mem_cons, not_or]; exact ⟨ca, ih _ _ _ hR h⟩
      · cases e
      · cases e
      · rename_i b t u h1 h2
        have hb := hR b (by simp)
        have := md_rng hw (a := a) (b := b) (by omega) h0 (by omega)
        refine ih _ _ _ (fun v hv => ?_) h
        rcases List.mem_append.1 hv with q | q
        · exact hR v (by simp [q])
        · rcases List.mem_cons.1 q with q | q
          · omega
          · exact hR v (by simp [q])
      · refine ih _ _ _ (fun v hv => ?_) h
        rcases List.mem_cons.1 hv with q | q
        · exact hR v (by simp [q])
        · rcases List.mem_cons.1 q with q | q
          · omega
          · exact hR v (by simp [q])
end

/-- d 가 나오고 그 뒤에 9 가 나온다. -/
def b9 (d : Char) : Base := ⟨fun T => ∃ u v, T = u ++ d :: v ∧ '9' ∈ v, fun {S T} h a => by
  obtain ⟨p, rfl⟩ := h; obtain ⟨u, v, rfl, h⟩ := a; exact ⟨p ++ u, v, by simp, h⟩⟩
theorem b9_nine {d T} (h : (b9 d).P T) : '9' ∈ T := by obtain ⟨u, v, rfl, h⟩ := h; simp [h]
theorem b9_nil {d} (h : (b9 d).P []) : False := by have := b9_nine h; simp at this
theorem b9_tl {d c T} (h : (b9 d).P (c :: T)) (hc : c ≠ d) : (b9 d).P T := by
  obtain ⟨u, v, e, h⟩ := h
  rcases u with _ | ⟨x, u⟩
  · simp only [List.nil_append, List.cons.injEq] at e; exact absurd e.1 hc
  · simp only [List.cons_append, List.cons.injEq] at e; exact ⟨u, v, e.2, h⟩

section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Omw (fetch g k)) {d : Char} (hd : 49 ≤ d.toNat ∧ d.toNat ≤ 56)
include hw hok hd

/-- 9 와 d 말고 다른 값 -/
def Rest (d : Char) (Y : List Int) : Prop := ∀ v ∈ Y, (-1 ≤ v ∧ v ≤ 56) ∧ v ≠ d.toNat
omit hw hok hd in
theorem Rest.ins {t u : List Int} {v : Int} (h : Rest d (t ++ u)) (hv : (-1 ≤ v ∧ v ≤ 56) ∧ v ≠ d.toNat) : Rest d (t ++ v :: u) := fun x hx => by
  rcases List.mem_append.1 hx with q | q
  · exact h x (by simp [q])
  · rcases List.mem_cons.1 q with q | q
    · rw [q]; exact hv
    · exact h x (by simp [q])

/-- d 를 버리고 9 를 붙들고 있으면 끝낼 수 없다. -/
theorem d_no : ∀ n q T j Y, Rest d Y → (b9 d).P T →
    ((j = 0 ∨ j + 1 ≤ q) ∧ Wk w g n q (List.replicate j (57 : Int) ++ 57 :: Y) T) ∨ (∃ y : Int, ((-1 ≤ y ∧ y ≤ 56) ∧ y ≠ d.toNat) ∧ j + 2 ≤ q ∧ Wk w g n q (List.replicate j y ++ y :: 57 :: Y) T) → False := by
  intro n; induction n with
  | zero => intro q T j Y _ _ h; rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ <;> cases h
  | succ n ih =>
    intro q T j Y hY hT h
    have dead : ∀ {q S T'}, (b9 d).P T' → (∀ v ∈ S, -1 ≤ v ∧ v ≤ 56) → Wk w g n q S T' → False := fun h1 h2 h3 => dead9 hw hok n _ _ _ h2 h3 (b9_nine h1)
    have hY' : ∀ v ∈ Y, -1 ≤ v ∧ v ≤ 56 := fun v hv => (hY v hv).1
    have z0 : (-1 ≤ (0 : Int) ∧ (0 : Int) ≤ 56) ∧ (0 : Int) ≠ d.toNat := ⟨by omega, by omega⟩
    have eY : Rest d (Y ++ [-1]) := fun v hv => by
      rcases List.mem_append.1 hv with q | q
      · exact hY v q
      · rw [List.mem_singleton.1 q]; exact ⟨by omega, by omega⟩
    have rgi : ∀ {t u : List Int} {v}, (∀ x ∈ t ++ u, -1 ≤ x ∧ x ≤ 56) → (-1 ≤ v ∧ v ≤ 56) → ∀ x ∈ t ++ v :: u, -1 ≤ x ∧ x ≤ 56 := fun h1 h2 x hx => by
      rcases List.mem_append.1 hx with q | q
      · exact h1 x (by simp [q])
      · rcases List.mem_cons.1 q with q | q
        · rw [q]; exact h2
        · exact h1 x (by simp [q])
    rcases h with ⟨hj, h⟩ | ⟨y, hy, hj, h⟩
    · have c9 : chr 57 ≠ d := fun e => by
        have := congrArg Char.toNat e; have h57 : (chr 57).toNat = 57 := by decide
        omega
      have N := nx hok hj h
      clear h
      rcases N with h | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, _, h⟩ | ⟨h0, rfl, rfl, hq, h⟩ | ⟨h0, rfl, rfl, hq, h⟩ | ⟨h0, rfl, rfl, hq, h⟩ | ⟨rfl, rfl, hq, h⟩
      · subst h; exact b9_nil hT
      · exact ih _ _ j Y hY hT (.inl ⟨by omega, h⟩)
      · exact ih _ _ j _ eY hT (.inl ⟨by omega, h⟩)
      · exact ih _ _ (j+1) Y hY hT (.inl ⟨by omega, h⟩)
      · exact ih _ _ _ Y hY hT (.inl ⟨by omega, h⟩)
      · exact dead hT hY' h
      · exact ih _ _ _ Y hY (b9_tl hT c9) (.inl ⟨by omega, h⟩)
      · exact dead (b9_tl hT c9) hY' h
      · rw [md_self hw (by omega) h0] at h
        exact ih _ _ _ _ (hY.ins z0) hT (.inl ⟨by omega, h⟩)
      · rw [md_self hw (by omega) h0] at h
        exact dead hT (rgi hY' (by omega)) h
      · rename_i b t u
        have := md_rng hw (a := 57) (b := b) (by omega) (by omega) (by have := hY' b (by simp); omega)
        exact dead hT (rgi (fun x hx => hY' x (List.mem_cons_of_mem _ hx)) (by omega)) h
      · rename_i b R'
        exact ih _ _ 0 R' (fun v hv => hY v (by simp [hv])) hT (.inr ⟨b, hY b (by simp), hq, h⟩)
    · have cy : chr y ≠ d := fun e => hy.2 (chr_code (by omega) e)
      have one : ∀ {t u : List Int}, 57 :: Y = t ++ u → 1 ≤ t.length → ∃ t', t = 57 :: t' ∧ Y = t' ++ u := fun {t u} e hl => by
        rcases t with _ | ⟨x, t⟩
        · simp at hl
        · simp only [List.cons_append, List.cons.injEq] at e; exact ⟨t, by rw [e.1], e.2⟩
      have N := nx hok (.inr (by omega)) h
      clear h
      rcases N with h | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, _, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨rfl, e, hq, h⟩
      · subst h; exact b9_nil hT
      · exact ih _ _ j Y hY hT (.inr ⟨y, hy, by omega, h⟩)
      · exact ih _ _ j _ eY hT (.inr ⟨y, hy, by omega, h⟩)
      · exact ih _ _ (j+1) Y hY hT (.inr ⟨y, hy, by omega, h⟩)
      · exact ih _ _ _ Y hY hT (.inr ⟨y, hy, by omega, h⟩)
      · exact ih _ _ 0 Y hY hT (.inl ⟨.inl rfl, h⟩)
      · exact ih _ _ _ Y hY (b9_tl hT cy) (.inr ⟨y, hy, by omega, h⟩)
      · exact ih _ _ 0 Y hY (b9_tl hT cy) (.inl ⟨.inl rfl, h⟩)
      · rw [md_self hw (by omega) h0] at h
        obtain ⟨t', rfl, rfl⟩ := one e (by omega)
        exact ih _ _ _ _ (hY.ins z0) hT (.inr ⟨y, hy, by simp at hq; omega, h⟩)
      · rw [md_self hw (by omega) h0] at h
        obtain ⟨t', rfl, rfl⟩ := one e (by omega)
        exact ih _ _ 0 _ (hY.ins z0) hT (.inl ⟨.inl rfl, h⟩)
      · rename_i b t u
        simp only [List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := md_rng hw (a := y) (b := 57) (by omega) h0 (by omega)
        exact dead hT (rgi hY' (by omega)) h
      · rename_i b R'
        simp only [List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ih _ _ 0 (y :: Y) (fun v hv => ?_) hT (.inl ⟨.inl rfl, h⟩)
        rcases List.mem_cons.1 hv with q | q
        · rw [q]; exact hy
        · exact hY v q
end

/-- d 의 앞이나 뒤에 값 하나를 끼운다. -/
theorem put2 {v p : Int} {t u Z Y : List Int} (h : t ++ u = Z ++ p :: Y) :
    ∃ Z1 Y1, t ++ v :: u = Z1 ++ p :: Y1 ∧ ((∃ a b, Z = a ++ b ∧ Z1 = a ++ v :: b) ∧ Y1 = Y ∨ Z1 = Z ∧ ∃ a b, Y = a ++ b ∧ Y1 = a ++ v :: b) := by
  rcases List.append_eq_append_iff.1 h with ⟨m, rfl, rfl⟩ | ⟨m, rfl, e⟩
  · exact ⟨t ++ v :: m, Y, by simp, .inl ⟨⟨t, m, rfl, rfl⟩, rfl⟩⟩
  · rcases m with _ | ⟨x, m⟩
    · simp only [List.nil_append] at e; subst e
      exact ⟨Z ++ [v], Y, by simp, .inl ⟨⟨Z, [], by simp, rfl⟩, rfl⟩⟩
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨Z, m ++ v :: u, by simp, .inr ⟨rfl, m, u, rfl, rfl⟩⟩


/-- 앞의 둘이 없어지고 나머지 v 가 끼어들어도 글자는 하나 이상 준다. -/
theorem win_put [Base] {a b v X p r T} (h : Win (a :: b :: (p ++ r)) T) (hX : X = p ++ v :: r) (hv : ltr v = true → ltr a = true ∧ ltr b = true) : Win X T := by
  subst hX
  by_cases h1 : ltr v = true
  · obtain ⟨ha, hb⟩ := hv h1
    unfold Win at h; simp only [List.filter_cons, ha, hb, if_true] at h
    refine win_of ((h.mono (cutP_suf ..)).le ?_)
    unfold nl'; simp [List.filter_append, h1]
  · refine win_eq ?_ (win_pop (win_pop h))
    simp [List.filter_append, h1]

section
variable (hw : ∀ v, -1000 ≤ v → v ≤ 1000 → w v = v) (hok : ∀ k, Omw (fetch g k)) {d : Char} (hd : 49 ≤ d.toNat ∧ d.toNat ≤ 56)
include hw hok hd

/-- 앞쪽 글자가 다 없어지기 전에는 음수를 다 찍지 못한다. 앞쪽 글자의 마지막은 d 이다. 둘째 경우는 9 와 d 만 남아 자리를 바꾼 것이다. -/
theorem a_no : letI := b9 d
    ∀ n q T j Y, Rest d Y → (∀ c ∈ T, c ≠ chr 0 ∧ c ≠ chr 1) →
    (∃ (a : Int) (Z : List Int), (j = 0 ∨ j + 1 ≤ q) ∧ (∀ v ∈ a :: Z, (0 ≤ v ∧ v ≤ 57) ∧ v ≠ d.toNat) ∧ 57 ∈ a :: Z ∧ Win (a :: (Z ++ [(d.toNat : Int)])) T ∧ Wk w g n q (List.replicate j a ++ a :: (Z ++ (d.toNat : Int) :: Y)) T) ∨
    (j + 2 ≤ q ∧ (b9 d).P (cutP 57 d.toNat T) ∧ Wk w g n q (List.replicate j (d.toNat : Int) ++ (d.toNat : Int) :: 57 :: Y) T) → False := by
  letI := b9 d
  intro n; induction n with
  | zero => intro q T j Y _ _ h; rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;> cases h
  | succ n ih =>
    intro q T j Y hY hT h
    have dead : ∀ {q S T'}, (b9 d).P T' → (∀ v ∈ S, -1 ≤ v ∧ v ≤ 56) → Wk w g n q S T' → False := fun h1 h2 h3 => dead9 hw hok n _ _ _ h2 h3 (b9_nine h1)
    have hY' : ∀ v ∈ Y, -1 ≤ v ∧ v ≤ 56 := fun v hv => (hY v hv).1
    have z0 : (-1 ≤ (0 : Int) ∧ (0 : Int) ≤ 56) ∧ (0 : Int) ≠ d.toNat := ⟨by omega, by omega⟩
    have l0 : ltr 0 = true → False := by decide
    have eY : Rest d (Y ++ [-1]) := fun v hv => by
      rcases List.mem_append.1 hv with q | q
      · exact hY v q
      · rw [List.mem_singleton.1 q]; exact ⟨by omega, by omega⟩
    have f2 : ([57, (d.toNat : Int)] : List Int).filter ltr = [57, (d.toNat : Int)] := by
      have : ltr (d.toNat : Int) = true := by unfold ltr; rw [decide_eq_true_eq]; omega
      simp [this, show ltr 57 = true by decide]
    have two : Win [57, (d.toNat : Int)] T → (b9 d).P (cutP 57 d.toNat T) := fun h => by unfold Win at h; rw [f2] at h; exact h
    have owt : (b9 d).P (cutP 57 d.toNat T) → Win [57, (d.toNat : Int)] T := fun h => by unfold Win; rw [f2]; exact h
    -- 새 줄이 Z d Y' 꼴이면 된다
    have ent : ∀ {q T'} {Z Y' : List Int}, Rest d Y' → (∀ c ∈ T', c ≠ chr 0 ∧ c ≠ chr 1) → (∀ v ∈ Z, (0 ≤ v ∧ v ≤ 57) ∧ v ≠ d.toNat) → Win (Z ++ [(d.toNat : Int)]) T' → Wk w g n q (Z ++ (d.toNat : Int) :: Y') T' → False := by
      intro q T' Z Y' h1 h2 h3 h4 h5
      by_cases h9 : (57 : Int) ∈ Z
      · rcases Z with _ | ⟨a, Z⟩
        · cases h9
        · exact ih q T' 0 Y' h1 h2 (.inl ⟨a, Z, .inl rfl, h3, h9, h4, h5⟩)
      · refine dead h4.zero (fun v hv => ?_) h5
        rcases List.mem_append.1 hv with r | r
        · have := h3 v r; have : v ≠ 57 := fun e => h9 (e ▸ r); omega
        · rcases List.mem_cons.1 r with r | r
          · omega
          · exact (h1 v r).1
    rcases h with ⟨a, Z, hj, hZ, h9, hW, h⟩ | ⟨hj, hQ, h⟩
    · have ha := hZ a (by simp)
      have hZ' : ∀ v ∈ Z, (0 ≤ v ∧ v ≤ 57) ∧ v ≠ d.toNat := fun v hv => hZ v (by simp [hv])
      have pr : ∀ {T'}, T = chr a :: T' → Win (a :: (Z ++ [(d.toNat : Int)])) T' ∧ ∀ c ∈ T', c ≠ chr 0 ∧ c ≠ chr 1 := fun {T'} e => by
        subst e
        have hv : ltr a = true := by
          have := hT (chr a) (by simp)
          unfold ltr; rw [decide_eq_true_eq]
          exact ⟨fun h => this.1 (by rw [h]), fun h => this.2 (by rw [h])⟩
        refine ⟨win_pr hv (fun h => ?_) hW, fun c hc => hT c (by simp [hc])⟩
        have := List.filter_eq_nil_iff.1 h (d.toNat : Int) (by simp)
        exact this (by unfold ltr; rw [decide_eq_true_eq]; omega)
      -- 값 v 를 끼운 뒤
      have mid : ∀ {q} {t u Z0 : List Int} {v : Int}, t ++ u = Z0 ++ (d.toNat : Int) :: Y → (∀ v ∈ Z0, (0 ≤ v ∧ v ≤ 57) ∧ v ≠ d.toNat) → ((0 ≤ v ∧ v ≤ 56) ∧ v ≠ (d.toNat : Int)) →
          (∀ p r, Z0 ++ [(d.toNat : Int)] = p ++ r → Win (p ++ v :: r) T) → Win (Z0 ++ [(d.toNat : Int)]) T → Wk w g n q (t ++ v :: u) T → False := by
        intro q t u Z0 v e h1 h2 h3 h4 h5
        obtain ⟨Z1, Y1, e1, ⟨⟨p, r, rfl, rfl⟩, rfl⟩ | ⟨rfl, p, r, rfl, rfl⟩⟩ := put2 (v := v) e
        · rw [e1] at h5
          refine ent hY hT (fun x hx => ?_) (by have := h3 p (r ++ [(d.toNat : Int)]) (by simp); simpa using this) h5
          rcases List.mem_append.1 hx with q | q
          · exact h1 x (by simp [q])
          · rcases List.mem_cons.1 q with q | q
            · rw [q]; exact ⟨by omega, h2.2⟩
            · exact h1 x (by simp [q])
        · rw [e1] at h5
          exact ent (hY.ins ⟨by omega, h2.2⟩) hT h1 h4 h5
      have N := nx hok hj h
      clear h
      rcases N with h | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨e, rfl, h⟩ | ⟨e, _, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨rfl, e, hq, h⟩
      · subst h; exact b9_nil hW.zero
      · exact ih _ _ j Y hY hT (.inl ⟨a, Z, by omega, hZ, h9, hW, h⟩)
      · rw [List.append_assoc, List.cons_append] at h
        exact ih _ _ j _ eY hT (.inl ⟨a, Z, by omega, hZ, h9, hW, h⟩)
      · exact ih _ _ (j+1) Y hY hT (.inl ⟨a, Z, by omega, hZ, h9, hW, h⟩)
      · exact ih _ _ _ Y hY hT (.inl ⟨a, Z, by omega, hZ, h9, hW, h⟩)
      · exact ent hY hT hZ' (win_pop hW) h
      · exact ih _ _ _ Y hY (pr e).2 (.inl ⟨a, Z, by omega, hZ, h9, (pr e).1, h⟩)
      · exact ent hY (pr e).2 hZ' (win_pop (pr e).1) h
      · rw [md_self hw (by omega) h0] at h
        obtain ⟨Z1, Y1, e1, ⟨⟨p, r, rfl, rfl⟩, rfl⟩ | ⟨rfl, p, r, rfl, rfl⟩⟩ := put2 (v := 0) e.symm
        · rw [e1] at h
          refine ih _ _ _ _ hY hT (.inl ⟨a, p ++ 0 :: r, by omega, fun x hx => ?_, ?_, ?_, h⟩)
          · rcases List.mem_cons.1 hx with q | q
            · rw [q]; exact ha
            · rcases List.mem_append.1 q with q | q
              · exact hZ' x (by simp [q])
              · rcases List.mem_cons.1 q with q | q
                · rw [q]; exact ⟨by omega, by omega⟩
                · exact hZ' x (by simp [q])
          · rcases List.mem_cons.1 h9 with q | q
            · simp [q]
            · rcases List.mem_append.1 q with q | q <;> simp [q]
          · refine win_eq ?_ hW
            simp [List.filter_cons, List.filter_append, show ltr 0 = false by decide]
        · rw [e1] at h
          exact ih _ _ _ _ (hY.ins z0) hT (.inl ⟨a, _, by omega, hZ, h9, hW, h⟩)
      · rw [md_self hw (by omega) h0] at h
        refine mid e.symm hZ' ⟨by omega, by omega⟩ (fun p r e' => win_eq ?_ (win_pop hW)) (win_pop hW) h
        rw [e']; simp [List.filter_append, show ltr 0 = false by decide]
      · rename_i b t u
        rcases Z with _ | ⟨b', Z⟩
        · simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have := md_rng hw (a := a) (b := (d.toNat : Int)) (by omega) h0 (by omega)
          refine dead hW.zero (fun x hx => ?_) h
          rcases List.mem_append.1 hx with q | q
          · exact hY' x (by simp [q])
          · rcases List.mem_cons.1 q with q | q
            · omega
            · exact hY' x (by simp [q])
        · simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, e⟩ := e
          have hb := hZ' b' (by simp)
          have r1 := md_rng hw (a := a) (b := b') (by omega) h0 (by omega)
          have r2 := md_pos hw (a := a) (b := b') (by omega) h0 (by omega)
          refine mid e.symm (fun v hv => hZ' v (by simp [hv])) ⟨r1, fun q => ?_⟩ (fun p r e' => ?_) (win_pop (win_pop hW)) h
          · rcases r2.1 with q' | q'
            · exact hb.2 (q'.symm.trans q)
            · omega
          · exact win_put (a := a) (b := b') (p := p) (r := r) (by rw [← e']; exact hW) rfl r2.2
      · rename_i b R'
        rcases Z with _ | ⟨b', Z⟩
        · simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have a57 : a = 57 := by simp at h9; exact h9.symm
          subst a57
          refine ih _ _ 0 Y hY hT (.inr ⟨hq, ?_, h⟩)
          exact (two hW)
        · simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine ih _ _ 0 Y hY hT (.inl ⟨b', a :: Z, .inl rfl, fun v hv => hZ v ?_, ?_, win_sw hW, h⟩)
          · simp only [List.mem_cons] at hv ⊢; rcases hv with q | q | q <;> simp [q]
          · simp only [List.mem_cons] at h9 ⊢; rcases h9 with q | q | q <;> simp [q]
    · have hP := (b9 d).up (cutP_suf ..) hQ
      have N := nx hok (.inr (by omega)) h
      clear h
      have one : ∀ {t u : List Int}, 57 :: Y = t ++ u → 1 ≤ t.length → ∃ t', t = 57 :: t' ∧ Y = t' ++ u := fun {t u} e hl => by
        rcases t with _ | ⟨x, t⟩
        · simp at hl
        · simp only [List.cons_append, List.cons.injEq] at e; exact ⟨t, by rw [e.1], e.2⟩
      have pr : ∀ {T'}, T = chr (d.toNat : Int) :: T' → (b9 d).P (cutP 57 d.toNat T') ∧ ∀ c ∈ T', c ≠ chr 0 ∧ c ≠ chr 1 := fun {T'} e => by
        subst e
        refine ⟨?_, fun c hc => hT c (by simp [hc])⟩
        unfold cutP at hQ; rwa [if_pos (.inr rfl)] at hQ
      rcases N with h | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨hq, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨e, rfl, h⟩ | ⟨e, _, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨h0, rfl, e, hq, h⟩ | ⟨rfl, e, hq, h⟩
      · subst h; exact b9_nil hP
      · exact ih _ _ j Y hY hT (.inr ⟨by omega, hQ, h⟩)
      · exact ih _ _ j _ eY hT (.inr ⟨by omega, hQ, h⟩)
      · exact ih _ _ (j+1) Y hY hT (.inr ⟨by omega, hQ, h⟩)
      · exact ih _ _ _ Y hY hT (.inr ⟨by omega, hQ, h⟩)
      · exact d_no hw hok hd n _ _ 0 Y hY hP (.inl ⟨.inl rfl, h⟩)
      · exact ih _ _ _ Y hY (pr e).2 (.inr ⟨by omega, (pr e).1, h⟩)
      · exact d_no hw hok hd n _ _ 0 Y hY ((b9 d).up (cutP_suf ..) (pr e).1) (.inl ⟨.inl rfl, h⟩)
      · rw [md_self hw (by omega) h0] at h
        obtain ⟨t', rfl, rfl⟩ := one e (by omega)
        exact ih _ _ _ _ (hY.ins z0) hT (.inr ⟨by simp at hq; omega, hQ, h⟩)
      · rw [md_self hw (by omega) h0] at h
        obtain ⟨t', rfl, rfl⟩ := one e (by omega)
        exact d_no hw hok hd n _ _ 0 _ (hY.ins z0) hP (.inl ⟨.inl rfl, h⟩)
      · rename_i b t u
        simp only [List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := md_rng hw (a := (d.toNat : Int)) (b := 57) (by omega) h0 (by omega)
        refine dead hP (fun x hx => ?_) h
        rcases List.mem_append.1 hx with q | q
        · exact hY' x (by simp [q])
        · rcases List.mem_cons.1 q with q | q
          · omega
          · exact hY' x (by simp [q])
      · rename_i b R'
        simp only [List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine ih _ _ 0 Y hY hT (.inl ⟨57, [], .inl rfl, fun v hv => ?_, by simp, ?_, h⟩)
        · rw [List.mem_singleton.1 hv]; exact ⟨by omega, by omega⟩
        · exact owt hQ
end


/-! ### 입력 -/

/-- 9 도 d 도 없는 수. 음수를 먼저 적는다. -/
def padd (d : Char) : List Int := (((List.range 917).map fun n : Nat => (n : Int) - 917) ++ (List.range 1000).map fun n : Nat => (n : Int)).filter fun v => decide (v ≠ 100 ∧ '9' ∉ showInt v ∧ d ∉ showInt v)
theorem padd_ok : ∀ d ∈ ['2', '3', '4', '5', '6', '7', '8'], 899 ≤ (padd d).length ∧ ((padd d).head?.getD 0) ≤ -700 ∧ ((padd d).take 10).countP neg = 10 ∧
    showInt ((d.toNat : Int) - 48) = [d] := by decide +kernel

theorem nd_le : ∀ (l m : List Char), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, h, hs => by
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (hs x (by simp))
    have h' := List.nodup_cons.1 h
    have := nd_le l (p ++ q) h'.2 fun y hy => by
      have hne : y ≠ x := fun e => h'.1 (e ▸ hy)
      have := hs y (by simp [hy])
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | h | h
      · exact .inl h
      · exact absurd h hne
      · exact .inr h
    simp only [List.length_append, List.length_cons] at this ⊢; omega
theorem fresh {rl : List Char} (h : rl.length ≤ 5) : ∃ d ∈ ['2', '3', '4', '5', '6', '7', '8'], d ∉ rl := by
  apply Classical.byContradiction; intro hn
  have hs : ∀ d ∈ ['2', '3', '4', '5', '6', '7', '8'], d ∈ rl := fun d hd => Classical.byContradiction fun h => hn ⟨d, hd, h⟩
  have := nd_le _ rl (by decide) hs
  simp at this; omega

theorem pad9 {d : Char} (hd : d ∈ ['2', '3', '4', '5', '6', '7', '8']) : Pad [9, (d.toNat : Int) - 48] (padd d) := by
  obtain ⟨h1, h2, h3, h4⟩ := padd_ok d hd
  have r : 49 ≤ d.toNat ∧ d.toNat ≤ 56 := by
    have : ∀ d ∈ ['2', '3', '4', '5', '6', '7', '8'], 49 ≤ d.toNat ∧ d.toNat ≤ 56 := by decide
    exact this d hd
  have mem : ∀ v ∈ padd d, (-917 ≤ v ∧ v ≤ 1000) ∧ v ≠ 100 ∧ '9' ∉ showInt v ∧ d ∉ showInt v := fun v hv => by
    obtain ⟨a, b⟩ := List.mem_filter.1 hv
    refine ⟨?_, by simpa using b⟩
    rcases List.mem_append.1 a with a | a
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 a; have := List.mem_range.1 hn; omega
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 a; have := List.mem_range.1 hn; omega
  refine ⟨by simp, h1, ?_, h3, fun v hv => ?_, pads_nd, ?_, fun v hv => ?_⟩
  · generalize padd d = P at h1 h2
    rcases P with _ | ⟨z, Q⟩
    · simp at h1
    · exact ⟨z, Q, rfl, h2⟩
  · have := mem v hv; exact ⟨by omega, by omega, this.2.1⟩
  · simp; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by omega, by omega, fun h => (mem _ h).2.2.1 (by decide)⟩
    · exact ⟨by omega, by omega, fun h => (mem _ h).2.2.2 (by rw [h4]; simp)⟩

/-- **산술이 `라` 뿐이면 `파` 를 함께 써도 풀이가 아니다.** 나머지는 ㅇ ㅎ 맣 마 ㅊ 밯 ㅃ 상 이다. 한글은 2^20 자까지 된다. -/
theorem no_mod_swap {src : List Char} (h : Solves wrap64 src) (hc : hangulCount src ≤ 2^20) (hok : ∀ k, Omw (fetch (rows src) k)) : False := by
  have hokw : ∀ k, Okw [.mod] (fetch (rows src) k) := fun k => by
    rcases hok k with e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> simp [Okw, Okn, Okay, arith]
  obtain ⟨A, rl, c, o, k, pA, h2, h3, h57, hcut⟩ := cut_in h hc hokw
  obtain ⟨d, hd, hdr⟩ := fresh h3
  have r : 49 ≤ d.toNat ∧ d.toNat ≤ 56 := by
    have : ∀ d ∈ ['2', '3', '4', '5', '6', '7', '8'], 49 ≤ d.toNat ∧ d.toNat ≤ 56 := by decide
    exact this d hd
  have hsd := (padd_ok d hd).2.2.2
  letI := b9 d
  obtain ⟨n, T, b0, hN, hT, _⟩ := use_in h hokw pA h2 hcut (pad9 hd) fun {v} L T hp hm e => by
    -- d 가 9 보다 먼저 있다
    have m9 := hm 9 (by simp); have md := hm ((d.toNat : Int) - 48) (by simp)
    obtain ⟨p, q, rfl⟩ := List.append_of_mem md
    have m9' : (9 : Int) ∈ q := by
      rcases List.mem_append.1 m9 with m | m
      · have := (List.pairwise_append.1 hp).2.2 9 m _ (List.mem_cons_self ..); omega
      · rcases List.mem_cons.1 m with m | m
        · omega
        · exact m
    obtain ⟨p', q', rfl⟩ := List.append_of_mem m9'
    have e' : T ++ nlv v = (text p ++ d :: '\n' :: (text p' ++ ['9'])) ++ ('\n' :: text q') := by
      rw [e]; simp [text, hsd, show showInt 9 = ['9'] by decide]
    rcases List.append_eq_append_iff.1 e' with ⟨m, m1, m2⟩ | ⟨m, m1, m2⟩
    · have l1 := congrArg List.length m2
      have l2 := nlv_len v
      have : m = [] := by simp only [List.length_append, List.length_cons] at l1; exact List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rw [List.append_nil] at m1
      exact ⟨text p, '\n' :: (text p' ++ ['9']), m1.symm, by simp⟩
    · exact ⟨text p, '\n' :: (text p' ++ ['9']) ++ m, by rw [m1]; simp, by simp⟩
  have tl : ∀ {c : Char} {p : Char}, (c.toNat : Int) = p.toNat → c = p := fun h => Char.ext (UInt32.toNat_inj.1 (Int.ofNat.inj h))
  have hY : Rest d (cds ('\n' :: (text ((padd d).take (900 - [9, (d.toNat : Int) - 48].length - A.length)) ++ text [zz true]))) := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    have r1 : 10 ≤ x.toNat ∧ x.toNat ≤ 57 ∧ x ≠ '9' ∧ x ≠ d := by
      have nl : ∀ y : Char, y = '\n' → 10 ≤ y.toNat ∧ y.toNat ≤ 57 ∧ y ≠ '9' ∧ y ≠ d := fun y e => by
        subst e; exact ⟨by decide, by decide, by decide, fun e => by rw [← e] at r; exact absurd r.1 (by decide)⟩
      rcases List.mem_cons.1 hx with q | q
      · exact nl x q
      rcases List.mem_append.1 q with q | q
      · obtain ⟨y, hy, q'⟩ := List.mem_flatMap.1 q
        have P := (pad9 hd).rg y (List.mem_of_mem_take hy)
        have b := (List.mem_filter.1 (List.mem_of_mem_take hy)).2
        simp only [decide_eq_true_eq] at b
        have g := text_rng (L := [y]) (fun z hz => by rw [List.mem_singleton.1 hz]; omega) x (by simpa [text] using q')
        rcases List.mem_append.1 q' with q' | q'
        · exact ⟨g.1, g.2, fun e => b.2.1 (e ▸ q'), fun e => b.2.2 (e ▸ q')⟩
        · exact nl x (List.mem_singleton.1 q')
      · have : text [zz true] = ['-','1','0','0','0','\n'] := by decide
        rw [this] at q
        have g : ∀ x ∈ ['-','1','0','0','0','\n'], 10 ≤ x.toNat ∧ x.toNat ≤ 57 ∧ x ≠ '9' ∧ ∀ d ∈ ['2', '3', '4', '5', '6', '7', '8'], x ≠ d := by decide
        have := g x q
        exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2 d hd⟩
    exact ⟨⟨by omega, by have : x.toNat ≠ 57 := fun e => r1.2.2.1 (tl (p := '9') (by rw [e]; rfl))
                         omega⟩, fun e => r1.2.2.2 (tl e)⟩
  have hS : cds (rl ++ (text [9, (d.toNat : Int) - 48] ++ (text ((padd d).take (900 - [9, (d.toNat : Int) - 48].length - A.length)) ++ text [zz true]))) =
      (cds rl ++ [57, 10]) ++ (d.toNat : Int) :: cds ('\n' :: (text ((padd d).take (900 - [9, (d.toNat : Int) - 48].length - A.length)) ++ text [zz true])) := by
    rw [show text [9, (d.toNat : Int) - 48] = ['9', '\n', d, '\n'] by simp [text, hsd, show showInt 9 = ['9'] by decide]]
    simp [cds]
  have hZ : ∀ v ∈ cds rl ++ [(57 : Int), 10], (0 ≤ v ∧ v ≤ 57) ∧ v ≠ d.toNat := fun v hv => by
    rcases List.mem_append.1 hv with q | q
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 q
      have := h57 x hx
      exact ⟨by omega, fun e => hdr (tl e ▸ hx)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at q; omega
  have hW : Win ((cds rl ++ [57, 10]) ++ [(d.toNat : Int)]) T := by
    refine win_of (hN.le ?_)
    have : nl' ((cds rl ++ [57, 10]) ++ [(d.toNat : Int)]) ≤ ((cds rl ++ [57, 10]) ++ [(d.toNat : Int)]).length := List.length_filter_le _ _
    have hl : ((cds rl ++ [57, 10]) ++ [(d.toNat : Int)]).length = rl.length + 3 := by simp [cds]
    rw [hl] at this; omega
  have h9 : (57 : Int) ∈ cds rl ++ [57, 10] := by simp
  generalize cds rl ++ [57, 10] = Z at hS hZ hW h9
  rcases Z with _ | ⟨a, Z⟩
  · cases h9
  · exact a_no nice_wrap64.small hok r n 0 T 0 _ hY hT (.inl ⟨a, Z, .inl rfl, hZ, h9, hW, k, [], _, hS, rfl, b0⟩)

end Aheui
#print axioms Aheui.no_mod_swap
