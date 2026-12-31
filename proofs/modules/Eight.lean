import EightTa
import LastTab
/-! # 64비트에서 한글 7자로는 풀 수 없다
  7자 이하의 풀이가 있다면 `다` 를 쓰는데(`seven_uses_add`), `다` 를 쓰는 7자 이하의 풀이도 없다(`no_add`).
  걸음 수, 메모리, 배치, 넘침에 조건이 없다. -/
namespace Aheui

/-- **모든 풀이는 한글이 8자 이상이다.** -/
theorem lower8_all (src : List Char) (h : Solves wrap64 src) : 8 ≤ hangulCount src := by
  apply Classical.byContradiction
  intro hn
  have h7 : hangulCount src ≤ 7 := by omega
  exact no_add h h7 (seven_uses_add src h h7)

end Aheui
#print axioms Aheui.lower8_all
