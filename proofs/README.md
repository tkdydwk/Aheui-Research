# Lean 증명

`AheuiSort.lean` 하나에 정의와 증명이 모두 들어 있다. Lean 4.28.0으로 확인한다. `sorry`와 `native_decide`는 쓰지 않았고, 쓰인 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.

| 정리 | 내용 |
| --- | --- |
| `lower6` `lower7` `lower8` | 모든 풀이에 대한 글자 수의 하한 |
| `code23_solves` `code23_exit` | 코드 1의 정당성 |
| `codeB_solves` `codeB_both` | 코드 2의 정당성. 크기를 옛 방식으로 세는 판도 포함 |
| `codeC_solves` `codeC_both` | 코드 3의 정당성. 크기를 옛 방식으로 세는 판도 포함 |
| `code22_solves` `code22_both` | 코드 4(한글 22자)의 정당성. 크기를 옛 방식으로 세는 판도 포함 |
| `code21_solves` `code21_exit` | 코드 5(한글 21자)의 정당성. 명세대로 세는 기계만 |
| `code21b_solves` `code21b_exit` | 코드 6(한글 21자, 백준 판에서도 시험을 통과한 것)의 정당성. 명세대로 세는 기계만 |
| `kinds_exact6` `kinds_exact7` | 필요한 명령 종류의 최솟값 |
| `flow_exact` | 코드 1의 흐름도 안에서 25자가 최소 |

64비트에서는 **모든 풀이의 한글이 8자 이상이다**(`lower8_all`). 걸음 수, 메모리, 배치, 넘침에 조건이 없다. 이 증명은 `modules`에만 있고 합친 파일에는 넣지 않았다. 목록과 설명은 `docs/lower_bound_64bit.md` 8절에 있다. 마지막 파일은 `Eight.lean`이다. `타`를 쓰는 코드를 없앤 `EightTa.lean`과 `다`를 쓰는 코드를 없앤 `LastTab.lean`을 합친다. 8자에서 남는 경우를 적은 정리는 `Cases8.lean`의 `eight_cases`이다. 큰 표는 `gen*.py`가 만드는 파일로 확인한다. 한꺼번에 확인하려면 다음을 실행한다.

```bash
python3 modules/build.py -j 3 만들폴더
```

`modules`에는 합치기 전의 파일과 합치는 스크립트 `merge.py`, 도중에 쓴 시험 파일이 들어 있다. `D3`–`D5`는 합친 파일에 넣지 않은 다른 23자 코드의 증명이다.
