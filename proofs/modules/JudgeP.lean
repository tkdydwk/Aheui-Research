import JudgeFn
/-! `ㅃ` 이 지나보내는 경우의 탐색. 커널이 직접 셈한다(1 분쯤, 5 GB 쯤). -/
theorem Aheui.Wall.Judge.kP : judge envP 2 60 = true := by decide +kernel
