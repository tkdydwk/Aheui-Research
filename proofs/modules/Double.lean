import AddF
import Link
/-! # `다` 만 쓰는 코드 (7): 두 배만 하는 순환은 숫자를 잃는다
  순환이 큐의 맨 앞 x 를 `ㅃ` 으로 복사해 x+x 만 뒤로 보낸다고 하자(이웃한 두 값을 더하지 않는다). 한 바퀴 돌 때마다 값이 두 배가 된다.
  숫자 하나만 8 만큼 다른 두 입력은 61바퀴 뒤에 64비트에서 같아진다. `ㅊ` 이 0 을 보는 것은 그보다 뒤이므로, 두 입력은 그때까지 같은 길을 걷고
  결국 출력이 같다. 걸음 수, 넘침, 큐의 길이에 조건이 없다. -/
namespace Aheui

/-- M 바퀴 더 돌면 두 값이 같아지고, 그 전에는 0 이 되지 않는다. -/
def Mt (M : Nat) (x y : Int) : Prop :=
  (wrap64 x = x ∧ wrap64 y = y) ∧ (2^M * (x - y)) % 2^64 = 0 ∧ (1 ≤ M → (2^(M-1) * x) % 2^64 ≠ 0 ∧ (2^(M-1) * y) % 2^64 ≠ 0)

theorem Mt.eq {x y} (h : Mt 0 x y) : x = y := by
  obtain ⟨⟨h1, h2⟩, h3, _⟩ := h
  unfold wrap64 at h1 h2; simp at h3; omega
theorem Mt.ne {M x y} (h : Mt (M+1) x y) : x ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨_, _, h⟩ := h
  have := h (by omega)
  constructor
  · intro e; subst e; exact this.1 (by simp)
  · intro e; subst e; exact this.2 (by simp)
theorem mul_wrap (a v : Int) : (a * wrap64 v) % 2^64 = (a * v) % 2^64 := by
  have : wrap64 v = v - 2^64 * ((v + 9223372036854775808) / 18446744073709551616) := by unfold wrap64; omega
  rw [this, Int.mul_sub, Int.mul_left_comm, Int.sub_mul_emod_self_left]
theorem wrap_wrap (v : Int) : wrap64 (wrap64 v) = wrap64 v := by unfold wrap64; omega
theorem Mt.dbl {M x y} (h : Mt (M+1) x y) : Mt M (wrap64 (x + x)) (wrap64 (y + y)) := by
  obtain ⟨_, h1, h2⟩ := h
  have h2 := h2 (by omega)
  refine ⟨⟨wrap_wrap _, wrap_wrap _⟩, ?_, fun hM => ?_⟩
  · rw [Int.mul_sub, Int.sub_emod, mul_wrap, mul_wrap, ← Int.sub_emod, ← Int.mul_sub]
    rw [Int.pow_succ] at h1
    rw [show (x + x - (y + y)) = 2 * (x - y) by omega, ← Int.mul_assoc]; exact h1
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h2 ⊢
    rw [mul_wrap, mul_wrap, show x + x = 2 * x by omega, show y + y = 2 * y by omega, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_succ]
    exact h2

/-- 새로 읽는 값은 둘이 같고, 남은 바퀴 안에 0 이 되지 않는다. -/
theorem Mt.same {M v} (hM : M ≤ 60) (h1 : wrap64 v = v) (h2 : v % 32 ≠ 0) : Mt M v v := by
  refine ⟨⟨h1, h1⟩, by simp, fun h => ?_⟩
  have key : (2^(M-1) * v) % 2^64 ≠ 0 := by
    intro h3
    have h4 : (2:Int)^64 = 2^(M-1) * 2^(65-M) := by rw [← Int.pow_add]; congr 1; omega
    rw [h4, Int.mul_emod_mul_of_pos _ _ (Int.pow_pos (by decide))] at h3
    have h5 : v % 2^(65-M) = 0 := by
      rcases Int.mul_eq_zero.1 h3 with h | h
      · exact absurd h (Int.ne_of_gt (Int.pow_pos (by decide)))
      · exact h
    have h6 : (2:Int)^(65-M) = 32 * 2^(60-M) := by rw [show (32:Int) = 2^5 by decide, ← Int.pow_add]; congr 1; omega
    rw [h6] at h5
    have := Int.emod_emod_of_dvd v (Int.dvd_mul_right 32 (2^(60-M)))
    rw [h5] at this; omega
  exact ⟨key, key⟩

/-- 길을 따라 맨 앞 값의 사본이 h 개이고, 그 값의 두 배를 이미 뒤로 보냈으면 o 이다. 이웃한 두 값을 더하지 않고, 두 배를 보내지 않은 값을 버리지 않는다. -/
structure OnlyDbl (g : List (List Char)) (k : Ctl) (h : Nat → Nat) (o : Nat → Bool) : Prop where
  pos : ∀ t, 1 ≤ h t
  op : ∀ t, (fetch g (it g k t) = .dup ∧ h (t+1) = h t + 1 ∧ o (t+1) = o t) ∨
    (fetch g (it g k t) = .br ∧ (2 ≤ h t ∧ h (t+1) = h t - 1 ∧ o (t+1) = o t ∨ h t = 1 ∧ o t = true ∧ h (t+1) = 1 ∧ o (t+1) = false)) ∨
    (fetch g (it g k t) = .add ∧ (3 ≤ h t ∧ h (t+1) = h t - 2 ∧ o (t+1) = true ∨ h t = 2 ∧ h (t+1) = 1 ∧ o (t+1) = false)) ∨
    ((fetch g (it g k t) = .readChr ∨ fetch g (it g k t) = .nop ∨ ∃ j, fetch g (it g k t) = .sel j) ∧ h (t+1) = h t ∧ o (t+1) = o t)

variable {g : List (List Char)}

/-- 나란히 가는 두 큐. 두 값씩 짝지어 적는다. 맨 앞 값의 사본 h 개, 이번 바퀴에 아직 앞에 나오지 않은 값 L, 이미 두 배가 된 값과 새로 읽은 값 R. -/
structure Twin (M h : Nat) (o : Bool) (v : Int × Int) (L R : List (Int × Int)) : Prop where
  hd : Mt (M+1) v.1 v.2
  l : ∀ p ∈ L, Mt (M+1) p.1 p.2
  r : ∀ p ∈ R, Mt M p.1 p.2
  o : o = true → R ≠ []

def twq (h : Nat) (v : Int × Int) (L R : List (Int × Int)) : List (Int × Int) := List.replicate h v ++ (L ++ R)

/-- 맨 앞 값의 사본을 모두 쓴 뒤: 다음 값이 맨 앞이 되거나, 한 바퀴가 끝났거나, 두 큐가 똑같다. -/
theorem Twin.next {M L R} (hL : ∀ p ∈ L, Mt (M+1) p.1 p.2) (hR : ∀ p ∈ R, Mt M p.1 p.2) (h0 : R ≠ []) :
    (L ++ R).map Prod.fst = (L ++ R).map Prod.snd ∨ ∃ M' v L' R', M' ≤ M ∧ L ++ R = twq 1 v L' R' ∧ Twin M' 1 false v L' R' := by
  cases L with
  | cons v L => exact .inr ⟨M, v, L, R, Nat.le_refl _, rfl, hL v (by simp), fun p h => hL p (List.mem_cons_of_mem _ h), hR, by simp⟩
  | nil =>
    cases M with
    | zero => left; exact List.map_congr_left fun p hp => (hR p hp).eq
    | succ M =>
      cases R with
      | nil => exact absurd rfl h0
      | cons v R => exact .inr ⟨M, v, R, [], by omega, by simp [twq], hR v (by simp), fun p h => hR p (List.mem_cons_of_mem _ h), by simp, by simp⟩

/-- 입력의 글자는 32의 배수가 아니다 -/
def Okc (i : List Char) : Prop := ∀ c ∈ i, c.toNat % 32 ≠ 0 ∧ c.toNat < 1000

/-- **두 배만 하는 순환에서 나란히 가는 두 입력은 같은 것을 출력한다.** -/
theorem dbl_same {k h o} (hD : OnlyDbl g k h o) : ∀ n n' t M v L R i T T', M ≤ 60 → Okc i → Twin M (h t) (o t) v L R →
    veval wrap64 g n (it g k t) 21 ((twq (h t) v L R).map Prod.fst) i = some T →
    veval wrap64 g n' (it g k t) 21 ((twq (h t) v L R).map Prod.snd) i = some T' → T = T' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro n' t M v L R i T T' hM hi hT e1 e2
    -- 한 걸음 뒤의 두 큐가 다시 같은 모양이면 끝난다
    have go : ∀ Q i', vexec wrap64 (fetch g (it g k t)) 21 ((twq (h t) v L R).map Prod.fst) i = .ok true [] 21 (Q.map Prod.fst) i' →
        vexec wrap64 (fetch g (it g k t)) 21 ((twq (h t) v L R).map Prod.snd) i = .ok true [] 21 (Q.map Prod.snd) i' → Okc i' →
        (Q.map Prod.fst = Q.map Prod.snd ∨ ∃ M' v' L' R', M' ≤ M ∧ Q = twq (h (t+1)) v' L' R' ∧ Twin M' (h (t+1)) (o (t+1)) v' L' R') → T = T' := by
      intro Q i' x1 x2 hi' hQ
      obtain ⟨m, hm, y1⟩ := vstep' e1 x1
      obtain ⟨m', _, y2⟩ := vstep' e2 x2
      rcases hQ with hQ | ⟨M', v', L', R', a, rfl, b⟩
      · rw [hQ] at y1; exact veval_det _ _ _ _ _ _ _ _ y1 y2
      · exact ih m (by omega) m' (t+1) M' v' L' R' i' T T' (by omega) hi' b y1 y2
    have hp := hD.pos t
    obtain ⟨c, hc⟩ : ∃ c, h t = c + 1 := ⟨h t - 1, by omega⟩
    have ne := hT.hd.ne
    rcases hD.op t with ⟨ho, h1, h2⟩ | ⟨ho, hb⟩ | ⟨ho, ha⟩ | ⟨ho, h1, h2⟩
    · -- ㅃ
      refine go (twq (h (t+1)) v L R) i ?_ ?_ hi (.inr ⟨M, v, L, R, Nat.le_refl _, rfl, hT.hd, hT.l, hT.r, by rw [h2]; exact hT.o⟩)
      · rw [ho, h1, hc]; simp [twq, vexec, List.replicate_succ]
      · rw [ho, h1, hc]; simp [twq, vexec, List.replicate_succ]
    · -- ㅊ
      have x1 : vexec wrap64 (fetch g (it g k t)) 21 ((twq (h t) v L R).map Prod.fst) i = .ok true [] 21 ((twq c v L R).map Prod.fst) i := by
        rw [ho, hc]; simp [twq, vexec, List.replicate_succ, ne.1]
      have x2 : vexec wrap64 (fetch g (it g k t)) 21 ((twq (h t) v L R).map Prod.snd) i = .ok true [] 21 ((twq c v L R).map Prod.snd) i := by
        rw [ho, hc]; simp [twq, vexec, List.replicate_succ, ne.2]
      refine go _ i x1 x2 hi ?_
      rcases hb with ⟨a, h1, h2⟩ | ⟨a, a2, h1, h2⟩
      · right; refine ⟨M, v, L, R, Nat.le_refl _, by rw [h1, hc]; rfl, hT.hd, hT.l, hT.r, by rw [h2]; exact hT.o⟩
      · have : c = 0 := by omega
        subst this
        rw [h1, h2]; simpa [twq] using Twin.next hT.l hT.r (hT.o a2)
    · -- 다
      obtain ⟨c, hc⟩ : ∃ c, h t = c + 2 := ⟨h t - 2, by omega⟩
      let u : Int × Int := (wrap64 (v.1 + v.1), wrap64 (v.2 + v.2))
      have x1 : vexec wrap64 (fetch g (it g k t)) 21 ((twq (h t) v L R).map Prod.fst) i = .ok true [] 21 ((twq c v L (R ++ [u])).map Prod.fst) i := by
        rw [ho, hc]; simp [twq, vexec, List.replicate_succ, binFun, vbin, ins, u]
      have x2 : vexec wrap64 (fetch g (it g k t)) 21 ((twq (h t) v L R).map Prod.snd) i = .ok true [] 21 ((twq c v L (R ++ [u])).map Prod.snd) i := by
        rw [ho, hc]; simp [twq, vexec, List.replicate_succ, binFun, vbin, ins, u]
      have hR : ∀ p ∈ R ++ [u], Mt M p.1 p.2 := fun p hp => by
        rcases List.mem_append.1 hp with h | h
        · exact hT.r p h
        · rw [List.mem_singleton.1 h]; exact hT.hd.dbl
      refine go _ i x1 x2 hi ?_
      rcases ha with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
      · right; exact ⟨M, v, L, _, Nat.le_refl _, by rw [h1, hc]; rfl, hT.hd, hT.l, hR, by simp⟩
      · have : c = 0 := by omega
        subst this
        rw [h1, h2]; simpa [twq] using Twin.next hT.l hR (by simp)
    · rcases ho with ho | ho | ⟨j, ho⟩
      · -- 밯
        have rd : ∀ c : Int, wrap64 c = c → c % 32 ≠ 0 → Twin M (h (t+1)) (o (t+1)) v L (R ++ [(c, c)]) := fun c c1 c2 =>
          ⟨hT.hd, hT.l, fun p hp => by
            rcases List.mem_append.1 hp with h | h
            · exact hT.r p h
            · rw [List.mem_singleton.1 h]; exact Mt.same hM c1 c2, by simp⟩
        cases i with
        | nil =>
          refine go (twq (h t) v L (R ++ [(-1, -1)])) [] ?_ ?_ hi (.inr ⟨M, v, L, _, Nat.le_refl _, by rw [h1], rd _ (by decide) (by decide)⟩)
          · rw [ho]; simp [twq, vexec, ins]
          · rw [ho]; simp [twq, vexec, ins]
        | cons ch i =>
          have hch := hi ch (by simp)
          refine go (twq (h t) v L (R ++ [((ch.toNat : Int), (ch.toNat : Int))])) i ?_ ?_ (fun c hc => hi c (List.mem_cons_of_mem _ hc))
            (.inr ⟨M, v, L, _, Nat.le_refl _, by rw [h1], rd _ (by unfold wrap64; omega) (by omega)⟩)
          · rw [ho]; simp [twq, vexec, ins]
          · rw [ho]; simp [twq, vexec, ins]
      · exact go _ i (by rw [ho]; rfl) (by rw [ho]; rfl) hi (.inr ⟨M, v, L, R, Nat.le_refl _, by rw [h1], by rw [h1, h2]; exact hT⟩)
      · exact go _ i (by rw [ho]; rfl) (by rw [ho]; rfl) hi (.inr ⟨M, v, L, R, Nat.le_refl _, by rw [h1], by rw [h1, h2]; exact hT⟩)

end Aheui
#print axioms Aheui.dbl_same
