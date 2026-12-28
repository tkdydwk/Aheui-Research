import NoSub
import Walks
/-! # 7자에서 남는 것은 `다` 뿐이다
  `Walks.lean` 은 `genwalk.py` 가 만드는 파일이다. 탐색 374만 갈래를 커널이 확인한 결과(`walks_fin`)를 `NoSub` 에 넣는다. -/
namespace Aheui

/-- **`타` 를 쓰는 7자 이하의 풀이는 없다.** 가정도 걸음 제한도 없다. -/
theorem no_sub (src : List Char) (h7 : hangulCount src ≤ 7) (hs : Uses src .sub) : ¬ Solves wrap64 src :=
  fun h => no_sub_of walks_fin h h7 hs

/-- **한글 7자 이하의 풀이가 있다면 `다` 를 쓴다.** -/
theorem seven_uses_add (src : List Char) (h : Solves wrap64 src) (h7 : hangulCount src ≤ 7) : Uses src .add :=
  seven_add_only walks_fin h h7

end Aheui
#print axioms Aheui.no_sub
#print axioms Aheui.seven_uses_add
