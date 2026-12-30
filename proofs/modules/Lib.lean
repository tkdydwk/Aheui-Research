import Feed
import Twin
/-! # 증명서의 입력들
  되풀이의 증명서에 쓰는 수들(`resv`)을 비워 두고, 그 가운데 다섯씩 고른 목록으로 `다` 증명의 입력들(`Fz`)을 만든다. -/
namespace Aheui

/-- 증명서의 입력에 쓰는 수 -/
def resv : List Nat := [153, 155, 353, 377, 513, 515, 533, 551, 553, 555, 557, 559, 571, 573, 575, 593, 595, 715, 735, 737, 751, 753, 755, 797, 935, 953, 955]
def Rv (v : Int) : Bool := resv.contains v.natAbs


theorem rv_even (i : Int) (h : i % 2 = 0) : Rv i = false := by
  have key : ∀ n ∈ resv, n % 2 = 1 := by decide
  cases e : Rv i with
  | false => rfl
  | true =>
    have : i.natAbs ∈ resv := by simpa [Rv] using e
    have := key _ this; omega
theorem rv_small {v : Int} (h1 : -99 ≤ v) (h2 : v ≤ 99) : Rv v = false := by
  have key : ∀ n ∈ resv, 100 ≤ n := by decide
  cases e : Rv v with
  | false => rfl
  | true =>
    have : v.natAbs ∈ resv := by simpa [Rv] using e
    have := key _ this; omega
theorem rv_range {v : Int} (h : Rv v = true) : -1000 < v ∧ v < 1000 := by
  have key : ∀ n ∈ resv, n < 1000 := by decide
  have : v.natAbs ∈ resv := by simpa [Rv] using h
  have := key _ this; omega
theorem rsv_rv : Rsv Rv := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, rv_even, fun _ => rv_small, fun _ => rv_range, by decide +kernel⟩

theorem show_c : ∀ f n, ∀ c ∈ showNatAux f n, c.toNat % 32 ≠ 0 ∧ c.toNat < 1000 := by
  have hd : ∀ k, (digit k).toNat % 32 ≠ 0 ∧ (digit k).toNat < 1000 := by intro k; unfold digit; split <;> decide
  intro f; induction f with
  | zero => intro n c h; simp [showNatAux] at h; subst h; exact hd _
  | succ f ih =>
    intro n c h; simp only [showNatAux] at h; split at h
    · simp at h; subst h; exact hd _
    · rcases List.mem_append.1 h with h | h
      · exact ih _ c h
      · simp at h; subst h; exact hd _

/-! ### 입력들의 모임 -/

/-- 증명서의 입력을 수로 적은 목록이 갖추어야 할 것 -/
def libOk (L : List (List Int)) : Bool :=
  L.all (fun ns => ns.length == 5 && ns.all (fun v => decide (0 < v) && Rv v) && (cod ns).all (fun a => decide (a < 1000)) &&
    [false, true].all (fun neg => decide (sgn neg ns).Nodup)) &&
  L.all fun ns => L.all fun ms => [false, true].all fun neg => ns == ms || (sgn neg ns).any fun v => !(sgn neg ms).contains v

theorem libOk_1 {L ns} (h : libOk L = true) (hn : ns ∈ L) : ns.length = 5 ∧ (∀ v ∈ ns, 0 < v ∧ Rv v = true) ∧ Ch (cod ns) ∧ ∀ neg, (sgn neg ns).Nodup := by
  unfold libOk at h; rw [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.1 ns hn
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1, fun v hv => h.1.1.2 v hv, fun a ha => h.1.2 a ha, fun neg => h.2 neg (by cases neg <;> simp)⟩
theorem libOk_2 {L ns ms} (h : libOk L = true) (hn : ns ∈ L) (hm : ms ∈ L) (hne : ns ≠ ms) (neg) : ∃ v ∈ sgn neg ns, v ∉ sgn neg ms := by
  unfold libOk at h; rw [Bool.and_eq_true] at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h.2 ns hn) ms hm) neg (by cases neg <;> simp)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (by simpa using h) hne
  · obtain ⟨v, h1, h2⟩ := List.any_eq_true.1 h
    exact ⟨v, h1, by simpa using h2⟩

theorem sgn_rv {ns : List Int} (h : ∀ v ∈ ns, 0 < v ∧ Rv v = true) (neg) : ∀ v ∈ sgn neg ns, Rv v = true := by
  intro v hv
  unfold sgn at hv
  split at hv
  · cases ns with
    | nil => cases hv
    | cons n t =>
      rcases List.mem_cons.1 hv with rfl | hv
      · have := (h n (by simp)).2; simpa [Rv] using this
      · exact (h v (by simp [hv])).2
  · exact (h v hv).2
theorem libOk_gd {L ns} (h : libOk L = true) (hn : ns ∈ L) (neg) : Gd Rv 5 neg ns := by
  obtain ⟨h1, h2, _, h4⟩ := libOk_1 h hn; exact ⟨h1, sgn_rv h2 neg, h4 neg⟩

variable {p : List Char} {c : List Nat} {neg : Bool} {A C : List Int} {L : List (List Int)}

theorem okc_text (xs : List Int) : Okc (text xs) := by
  intro c h
  obtain ⟨y, _, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h
  · cases y with
    | ofNat n => exact show_c _ _ c h
    | negSucc n =>
      rcases List.mem_cons.1 h with e | e
      · subst e; decide
      · exact show_c _ _ c e
  · simp at h; subst h; decide

/-- `상` 을 만나기 전에 o 를 찍었을 때, 그 뒤의 입력들 -/
def Jt.fz (J : Jt Rv 5 p c neg A C) (hL : libOk L = true) (o : List Char) (ho : o.length ≤ 1) : Fz where
  Z := fun z => ∃ ns ∈ L, z = cod ns
  R := text (C ++ [-1000])
  Ans := fun z T => ∃ ns ∈ L, z = cod ns ∧ Accept (nms A C neg ns) (o ++ T)
  ch := by rintro _ ⟨ns, h, rfl⟩; exact (libOk_1 hL h).2.2.1
  sg := by
    rintro z T _ ⟨ns, h, rfl, ha⟩
    obtain ⟨r, e⟩ := J.head rsv_rv (libOk_gd hL h neg) ha
    rcases o with _ | ⟨c, _ | ⟨c', o⟩⟩
    · exact ⟨_, _, e, .inl rfl⟩
    · exact ⟨_, _, (List.cons.inj e).2, .inr rfl⟩
    · simp at ho
  dif := by
    rintro z z' T _ _ hne ⟨ns, h, rfl, ha⟩ ⟨ms, h', rfl, ha'⟩
    have hne : ns ≠ ms := fun e => hne (by rw [e])
    obtain ⟨v, h1, h2⟩ := libOk_2 hL h h' hne neg
    exact h2 (J.same rsv_rv (libOk_gd hL h neg) (libOk_gd hL h' neg) ha ha' v h1)

end Aheui
#print axioms Aheui.rsv_rv
#print axioms Aheui.Jt.fz
