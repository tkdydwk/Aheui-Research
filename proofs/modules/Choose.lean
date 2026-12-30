import Board
import Feed
/-! # 자유 숫자로 된 입력
  앞부분 뒤에 이어 붙이는 다섯 수의 숫자를 자유 숫자로 고른다. 자유 숫자 x i 는 1·3 또는 5·7 이고, 그래서 다섯 수는 어떻게 골라도 서로 다르다. -/
namespace Aheui

/-- i 번째 자유 숫자의 작은 쪽 값: `1` 이나 `5`. 다섯 수마다 세 자리의 1·5 배열이 다르다. -/
def low (i : Nat) : Int := if ((i - 2) / 4) / 2^((i - 2) % 4) % 2 = 1 then 53 else 49
theorem low_or (i) : low i = 49 ∨ low i = 53 := by unfold low; split <;> simp
theorem low_vals : low 2 = 49 ∧ low 3 = 49 ∧ low 4 = 49 ∧ low 6 = 53 ∧ low 7 = 49 ∧ low 8 = 49 ∧ low 10 = 49 ∧ low 11 = 53 ∧ low 12 = 49 ∧
    low 14 = 53 ∧ low 15 = 53 ∧ low 16 = 49 ∧ low 18 = 49 ∧ low 19 = 49 ∧ low 20 = 53 := by decide

theorem on_vals {x} (hx : On low x) (i) : x i = 49 ∨ x i = 51 ∨ x i = 53 ∨ x i = 55 := by have := hx i; have := low_or i; omega

/-- i 번째 글자 -/
def cc (x : Nat → Int) (i : Nat) : Char := if i = 0 then '8' else if i % 4 = 1 then '\n' else Char.ofNat (x i).toNat
/-- i 번째부터 21 번째까지, 그리고 그 뒤 -/
def Ip (R : List Char) (x : Nat → Int) (i : Nat) : List Char := (List.range' i (22 - i)).map (cc x) ++ R

theorem cc_val {x} (hx : On low x) (i) : ((cc x i).toNat : Int) = (rdD i).val x := by
  unfold cc rdD
  by_cases h0 : i = 0
  · rw [if_pos h0, if_pos h0]; rfl
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : i % 4 = 1
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]
      show _ = wrap64 (1 * x i + 0)
      rcases on_vals hx i with e | e | e | e <;> rw [e] <;> decide

theorem ip_step (R x) {i} (h : i ≤ 20) : Ip R x i = cc x i :: Ip R x (i+1) := by
  unfold Ip; rw [show 22 - i = (22 - (i+1)) + 1 by omega, List.range'_succ]; rfl
theorem ip_tail (R) {x x'} {i} (h : ∀ j, i ≤ j → x j = x' j) : Ip R x i = Ip R x' i := by
  unfold Ip; congr 1
  refine List.map_congr_left fun j hj => ?_
  have := (List.mem_range'_1.1 hj).1
  unfold cc; rw [h j this]

/-! ### 자유 숫자로 된 수 -/

def num (x : Nat → Int) (m : Nat) : Int := 100 * (x (4*m+2) - 48) + 10 * (x (4*m+3) - 48) + (x (4*m+4) - 48)
theorem show_num {x} (hx : On low x) (m) : showInt (num x m) = [Char.ofNat (x (4*m+2)).toNat, Char.ofNat (x (4*m+3)).toNat, Char.ofNat (x (4*m+4)).toNat] := by
  have key : ∀ a ∈ [(49:Int), 51, 53, 55], ∀ b ∈ [(49:Int), 51, 53, 55], ∀ c ∈ [(49:Int), 51, 53, 55],
      showInt (100 * (a - 48) + 10 * (b - 48) + (c - 48)) = [Char.ofNat a.toNat, Char.ofNat b.toNat, Char.ofNat c.toNat] := by decide +kernel
  exact key _ (by simpa using on_vals hx _) _ (by simpa using on_vals hx _) _ (by simpa using on_vals hx _)
theorem num_range {x} (hx : On low x) (m) : 100 ≤ num x m ∧ num x m ≤ 999 := by
  have h1 := on_vals hx (4*m+2); have h2 := on_vals hx (4*m+3); have h3 := on_vals hx (4*m+4)
  unfold num; omega

/-- 어떻게 고르든 다섯 수는 서로 다르고, 수가 같으면 숫자가 모두 같다 -/
theorem num_inj {x x'} (hx : On low x) (hx' : On low x') {m m'} (h : m < 5) (h' : m' < 5) (e : num x m = num x' m') :
    m = m' ∧ x (4*m+2) = x' (4*m+2) ∧ x (4*m+3) = x' (4*m+3) ∧ x (4*m+4) = x' (4*m+4) := by
  have a1 := on_vals hx (4*m+2); have a2 := on_vals hx (4*m+3); have a3 := on_vals hx (4*m+4)
  have b1 := on_vals hx' (4*m'+2); have b2 := on_vals hx' (4*m'+3); have b3 := on_vals hx' (4*m'+4)
  have e1 : x (4*m+2) = x' (4*m'+2) ∧ x (4*m+3) = x' (4*m'+3) ∧ x (4*m+4) = x' (4*m'+4) := by unfold num at e; omega
  obtain ⟨c1, c2, c3⟩ := e1
  have hm : m = m' := by
    have h1 := hx (4*m+2); have h2 := hx (4*m+3); have h3 := hx (4*m+4)
    have h4 := hx' (4*m'+2); have h5 := hx' (4*m'+3); have h6 := hx' (4*m'+4)
    rw [c1] at h1; rw [c2] at h2; rw [c3] at h3
    obtain ⟨l2, l3, l4, l6, l7, l8, l10, l11, l12, l14, l15, l16, l18, l19, l20⟩ := low_vals
    clear a1 a2 a3 b1 b2 b3 e c1 c2 c3
    match m, h, m', h' with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 2, _, 0, _ | 2, _, 1, _
    | 2, _, 3, _ | 2, _, 4, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ =>
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6; omega
    | n+5, h, _, _ => omega
    | _, _, n+5, h => omega
  subst hm
  exact ⟨rfl, c1, c2, c3⟩

/-- 다섯 수 -/
def nl5 (x : Nat → Int) : List Int := [num x 0, num x 1, num x 2, num x 3, num x 4]
theorem text_num {x} (hx : On low x) (m l) : text (num x m :: l) = Char.ofNat (x (4*m+2)).toNat :: Char.ofNat (x (4*m+3)).toNat :: Char.ofNat (x (4*m+4)).toNat :: '\n' :: text l := by
  rw [text_cons', show_num hx]; rfl
theorem ip2 {x} (hx : On low x) (R) : Ip R x 2 = text (nl5 x) ++ R := by
  unfold nl5; rw [text_num hx, text_num hx, text_num hx, text_num hx, text_num hx]; rfl
theorem ip1 (R x) : Ip R x 1 = '\n' :: Ip R x 2 := ip_step R x (by decide)
theorem ip0 (R x) : Ip R x 0 = '8' :: '\n' :: Ip R x 2 := by rw [ip_step R x (by decide), ip1]; rfl

/-- 읽은 글자가 r0 개일 때 남은 정해진 글자 -/
def cr : Nat → List Nat | 0 => [56, 10] | 1 => [10] | _ => []
theorem ip_cr {x} (hx : On low x) (R) {r0} (h : r0 ≤ 2) : txt (cr r0 ++ cod (nl5 x)) ++ R = Ip R x r0 := by
  rw [txt_app, txt_cod, List.append_assoc, ← ip2 hx]
  match r0, h with
  | 0, _ => exact (ip0 R x).symm
  | 1, _ => exact (ip1 R x).symm
  | 2, _ => rfl

/-! ### 비워 둘 수 -/

/-- m 번째 수의 부호: `-` 까지 읽었으면 첫 수가 음수이다 -/
def sg (neg : Bool) (m : Nat) : Int := if neg && m == 0 then -1 else 1
/-- 다섯 수로 나올 수 있는 모든 수. 앞의 여덟은 첫 수이다. -/
def rt : List Nat := [111, 113, 131, 133, 311, 313, 331, 333, 511, 513, 531, 533, 711, 713, 731, 733, 151, 153, 171, 173, 351, 353, 371, 373,
  551, 553, 571, 573, 751, 753, 771, 773, 115, 117, 135, 137, 315, 317, 335, 337]
def Rt (v : Int) : Bool := match v with | .ofNat n => rt.contains n | .negSucc n => (rt.take 8).contains (n + 1)
theorem num_rt {x} (hx : On low x) {m} (hm : m < 5) (neg) : Rt (sg neg m * num x m) = true := by
  have key : ∀ m < 5, ∀ a ∈ [(0:Int), 2], ∀ b ∈ [(0:Int), 2], ∀ c ∈ [(0:Int), 2], ∀ neg, Rt (sg neg m * (100 * (low (4*m+2) + a - 48) + 10 * (low (4*m+3) + b - 48) + (low (4*m+4) + c - 48))) = true := by decide +kernel
  have two : ∀ i, ∃ b ∈ [(0:Int), 2], x i = low i + b := fun i => by
    rcases hx i with e | e
    · exact ⟨0, by simp, by omega⟩
    · exact ⟨2, by simp, e⟩
  obtain ⟨a, ha, e1⟩ := two (4*m+2)
  obtain ⟨b, hb, e2⟩ := two (4*m+3)
  obtain ⟨c, hc, e3⟩ := two (4*m+4)
  unfold num; rw [e1, e2, e3]; exact key m hm a ha b hb c hc neg
theorem rt_ok {v} (h : Rt v = true) : v % 2 = 1 ∧ (v < -99 ∨ 99 < v) ∧ -1000 < v ∧ v < 1000 := by
  have key : ∀ n ∈ rt, n % 2 = 1 ∧ 99 < n ∧ n < 1000 := by decide
  cases v with
  | ofNat n => have := key n (List.contains_iff_mem.1 h); simp only [Int.ofNat_eq_natCast]; omega
  | negSucc n => have := key (n+1) (List.mem_of_mem_take (List.contains_iff_mem.1 h)); omega
theorem rsv_rt : Rsv Rt := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, fun v hv => ?_, fun v h1 h2 => ?_, fun v hv => (rt_ok hv).2.2, by decide +kernel⟩
  all_goals
    cases e : Rt v with
    | false => rfl
    | true => have := rt_ok e; omega

theorem mem_sgn {neg x v} : v ∈ sgn neg (nl5 x) ↔ ∃ m < 5, v = sg neg m * num x m := by
  have e : sgn neg (nl5 x) = (List.range 5).map fun m => sg neg m * num x m := by
    cases neg <;> simp [sgn, nl5, sg, List.range_succ]
  rw [e, List.mem_map]
  constructor
  · rintro ⟨m, h, rfl⟩; exact ⟨m, List.mem_range.1 h, rfl⟩
  · rintro ⟨m, h, rfl⟩; exact ⟨m, List.mem_range.2 h, rfl⟩
/-- 부호까지 같으면 같은 자리의 같은 숫자이다 -/
theorem sg_inj {x x'} (hx : On low x) (hx' : On low x') {neg m m'} (h : m < 5) (h' : m' < 5) (e : sg neg m * num x m = sg neg m' * num x' m') :
    m = m' ∧ x (4*m+2) = x' (4*m+2) ∧ x (4*m+3) = x' (4*m+3) ∧ x (4*m+4) = x' (4*m+4) := by
  have h1 := num_range hx m; have h2 := num_range hx' m'
  refine num_inj hx hx' h h' ?_
  unfold sg at e; split at e <;> split at e <;> omega
theorem gd_nl {x} (hx : On low x) (neg) : Gd Rt neg (nl5 x) := by
  refine ⟨rfl, fun v h => ?_, ?_⟩
  · obtain ⟨m, hm, rfl⟩ := mem_sgn.1 h; exact num_rt hx hm neg
  · have e : sgn neg (nl5 x) = (List.range 5).map fun m => sg neg m * num x m := by
      cases neg <;> simp [sgn, nl5, sg, List.range_succ]
    rw [e, List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.pairwise_lt_range.imp_of_mem fun {a b} ha hb h e => by
      have := (sg_inj hx hx (List.mem_range.1 ha) (List.mem_range.1 hb) e).1; omega

end Aheui
#print axioms Aheui.gd_nl
#print axioms Aheui.rsv_rt
