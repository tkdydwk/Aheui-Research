# 전수 탐색

`flow_search.cpp`는 코드 1의 흐름도를 줄바꿈까지 24자 이하인 격자에 놓을 수 있는지 모두 살핀다. 읽기 쉽게 다시 쓴 판은 `../programs/layout.cpp`와 `../programs/layout.py`다.

| 결과 파일 | 내용 |
| --- | --- |
| `results/full_search_2026-12-26.txt` | 모양 726,206가지, 살핀 상태 23,276,818,692개, 배치 0개 |
| `results/shrink_naive_seed7.txt` | 37노드 흐름도를 23노드로 줄인 기록 |
| `results/twins_1000000.txt` | 쌍둥이 실행 실험 |
| `results/hunt_69.txt` `results/hunt_68.txt` | 69바이트, 68바이트 코드를 찾은 실행 기록 |
| `results/ladder_21.txt` | 첫 21자 코드를 찾은 실행 기록. `ladder.cpp`의 이전 판으로 돌렸다 |

처음 판에는 갈 길이 정확히 두 개 남은 경우를 잘못 버리는 버그가 있었다. 2026-12-26에 고치고 전체를 다시 계산했다. 결론은 바뀌지 않았다.

# 22자와 21자 코드를 찾은 탐색

`pack` 폴더에 있다. 과정은 [해설](../docs/search.md)에, 프로그램 목록은 [pack/README.md](pack/README.md)에 적었다.
