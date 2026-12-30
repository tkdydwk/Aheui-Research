import Pair
import Wrap
/-! # 읽으면서 자라는 되풀이를 배치 탐색에 넣기 -/
namespace Aheui
noncomputable section

/-- 순환이 `ㅃ` 으로 끝나면 돌아왔을 때 맨 앞의 두 값이 같다 -/
def hd0 (h : Nat) : Nat := if (dcd h).getLast? = some 3 then 2 else 1
/-- 표 ps 에 있는 되풀이이면, 거기서 벗어날 수 없는 자리들의 모임을 찾는다 -/
def tbR (T : List (List Nat)) (N : List Nat) (ps : List (Nat × Nat)) : TB := fun past key XA XB Z m F a h' h =>
  bif' (ps.any fun x => Nat.beq x.2 h && Nat.beq x.1 h') (svK N XA XB Z m a fun XA XB => clz T N 200 XA XB F (etab past key) [] [(key, hd0 h, false)] []) true
def QR (T : List (List Nat)) (N H : List Nat) (ps : List (Nat × Nat)) (W : Wd) (p0 : Ps) (u v : List Nat) (p : Ps) : Prop :=
  (cde u, cde (u ++ v)) ∈ ps → ∃ past XA XB F, Bk W p0 past (u ++ v) p ∧ Sv T N H W XA XB F ∧ clz T N 200 XA XB F (etab past (ky p)) [] [(ky p, hd0 (cde (u ++ v)), false)] [] = true

def tbA (a b : TB) : TB := fun past key XA XB Z m F x h' h => bif' (a past key XA XB Z m F x h' h) (b past key XA XB Z m F x h' h) false
theorem tbA_ok {T N H W p0 a b} {Q Q' : List Nat → List Nat → Ps → Prop} (h1 : TbOk T N H W a Q p0) (h2 : TbOk T N H W b Q' p0) : TbOk T N H W (tbA a b) (fun u v p => Q u v p ∧ Q' u v p) p0 := by
  intro len rd h past XA XB Z m F a p o cs u v hn e h
  have h := bif_and h
  exact ⟨h1 hn e h.1, h2 hn e h.2⟩
theorem tbR_ok {T N H ps W p0} (hT : TabOk T N H) (hN : N.length = 5) : TbOk T N H W (tbR T N ps) (QR T N H ps W p0) p0 := by
  intro len rd h past XA XB Z m F a p o cs u v hn e h hm
  subst e
  have h : (bif' (ps.any fun x => Nat.beq x.2 (cde (u ++ v)) && Nat.beq x.1 (cde u)) (svK N XA XB Z m a fun XA XB => clz T N 200 XA XB F (etab past (ky p)) [] [(ky p, hd0 (cde (u ++ v)), false)] []) true) = true := h
  rw [List.any_eq_true.2 ⟨_, hm, by simp⟩] at h
  obtain ⟨XA', XB', h3, h4⟩ := sv_ok hT hN hn.st h
  exact ⟨past, XA', XB', F, hn.bk, h3, h4⟩

end
end Aheui
#print axioms Aheui.tbR_ok
