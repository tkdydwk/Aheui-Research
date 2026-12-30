/-! # 커널이 빨리 계산하게 하는 작은 함수들 -/
namespace Aheui

/-- 목록의 i 번째 (없으면 d) -/
noncomputable def nth {α : Type} (d : α) (l : List α) : Nat → α :=
  List.rec (fun _ => d) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l
/-- 자연수를 먼저 계산한 뒤 넘긴다 (커널이 같은 계산을 되풀이하지 않게) -/
def frc {α : Type} (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) n
/-- 참이면 t, 아니면 f. 고른 쪽만 계산한다. -/
macro "bif' " b:term:max t:term:max f:term:max : term => `(Bool.rec (motive := fun _ => Bool) $f $t $b)

/-! 커널은 큰 수의 해시를 아래 64비트만으로 만든다. 비트집합은 아래쪽이 거의 0 이라 해시가 겹쳐서 몹시 느려진다.
  그래서 번호를 64 부터 쓰고, 아래 64비트에는 뜻 없는 값을 섞는다. -/

/-- 아래 64비트에 전체의 나머지를 섞는다. 64번부터의 비트는 그대로다. -/
def salt (X : Nat) : Nat := Nat.xor X (Nat.mod X 18446744073709551557)
/-- 64번부터의 비트가 하나도 없다 -/
def emp (X : Nat) : Bool := Nat.ble X 18446744073709551615

end Aheui
