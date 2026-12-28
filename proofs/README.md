# Lean 증명

`AheuiSort.lean` 하나에 정의와 증명이 모두 들어 있다. Lean 4.28.0으로 확인한다. `sorry`와 `native_decide`는 쓰지 않았고, 쓰인 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.

| 정리 | 내용 |
| --- | --- |
| `lower6` `lower7` `lower8` | 모든 풀이에 대한 글자 수의 하한 |
| `code23_solves` `code23_exit` | 코드 1의 정당성 |
| `codeB_solves` `codeB_both` | 코드 2의 정당성. 크기를 옛 방식으로 세는 판도 포함 |
| `codeC_solves` `codeC_both` | 코드 3의 정당성. 크기를 옛 방식으로 세는 판도 포함 |
| `kinds_exact6` `kinds_exact7` | 필요한 명령 종류의 최솟값 |
| `flow_exact` | 코드 1의 흐름도 안에서 25자가 최소 |

64비트 하한의 증명은 `modules`에만 있고 합친 파일에는 넣지 않았다. 목록은 `docs/lower_bound_64bit.md` 8절에 있다. 마지막 파일은 `Seven7.lean`이고, 한글 7자 이하의 풀이가 있다면 `다`를 쓴다는 정리(`seven_uses_add`)가 들어 있다. 그 가운데 비행의 표 96개는 `modules/genflights.py`로, `타`의 탐색 조각 404개는 `modules/genwalk.py`로 만든 파일을 확인한다.

`modules`에는 합치기 전의 파일과 합치는 스크립트 `merge.py`, 도중에 쓴 시험 파일이 들어 있다. `D3`–`D5`는 합친 파일에 넣지 않은 다른 23자 코드의 증명이다.
