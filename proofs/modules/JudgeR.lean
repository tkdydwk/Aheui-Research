import JudgeFn
/-! `ㅃ` 이 되돌리는 경우의 탐색. 커널이 직접 셈한다(10 초쯤). -/
theorem Aheui.Wall.Judge.kR : judge envR 2 60 = true := by decide +kernel
