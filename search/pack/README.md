# 22자와 21자 코드를 찾은 프로그램

무엇을 왜 했는지는 [22자와 21자 코드를 찾은 과정](../../docs/search.md)에 적었다. 절 번호는 그 글의 것이다. C++20만 있으면 된다.

```
g++ -O3 -march=native -std=c++20 -o hunt hunt.cpp
```

| 파일 | 하는 일 | 절 |
| --- | --- | --- |
| `shrink_fast.cpp` | 흐름도 줄이기 | 3 |
| `layout_base.h` `layout.h` | 배치 찾기의 처음 판과 마지막 판 | 4, 5.3 |
| `prep.h` | 갈래마다 대신 갈 수 있는 곳 구하기, 시험 입력 | 4 |
| `judge.h` `judge_grid.h` `judge_chart.h` | 백준 판의 컴파일과 `-O2` 최적화, 실행을 옮긴 것 | 5.1 |
| `judge_filter.cpp` `judge_test.cpp` | 백준 판에서도 옳은 흐름도와 코드 고르기 | 5.1 |
| `hunt.cpp` | 배치가 될 만한 쪽으로 흐름도를 바꾸며 코드 찾기 | 5.2, 5.5, 5.6 |
| `known_layout.cpp` | 배치 찾기의 빠르기 재기 | 5.3 |
| `share_stats.cpp` `shared_letters.py` | 어떤 글자가 겸용되는지 세기 | 5.4 |
| `cheap_repeats.cpp` | 되풀이되는 외길 글자를 거의 공짜로 치는 흐름도 줄이기 | 5.4 |
| `speed.cpp` | 걸음 수 재기 | 5.5 |
| `density.cpp` | 격자 모양마다 배치가 나오는 빈도 재기 | 5.7 |
| `all_orders.cpp` | 모든 순서로 시험하기 | 7 |
| `ladder.cpp` | 사다리 점수로 코드 찾기 | 8 |
| `shrink_stack.cpp` | ㄷ을 셋째 스택으로 쓰는 흐름도 줄이기 | 9.1 |
| `shrink_essential.cpp` | 필수 글자 수를 줄이는 흐름도 떠돌기 | 9.2 |
| `ladder_share.cpp` `layout_share.h` `shapes.h` | 겸용할 수 있는 짝만 고르는 사다리. 빈 줄도 쓴다 | 9.3 |
| `repair.cpp` `layout_repair.h` | 다 놓은 배치를 고쳐 가며 코드 찾기 | 9.3 |
| `probe.cpp` | 흐름도를 그대로 두고 배치만 거듭 찾기 | 8 |
| `screen.cpp` | 흐름도 수만 개를 추리기 | |
| `machine.h` `machine_step.h` | 흐름도를 빠르게 실행하는 기계 | |
| `to_charts.py` | 아희 코드를 흐름도 목록으로 바꾸기 | |

사용법은 파일마다 첫머리에 있다. 방식 번호는 0이 명세, 1이 크기를 옛 방식으로 세는 판, 3이 백준 판의 `-O2`까지다. 격자 모양은 `줄 수:빈칸 수:가장 긴 줄과 짧은 줄의 차`로 적는다.

`charts` 폴더의 흐름도는 한 줄에 하나다. 맨 앞이 노드의 수이고, 노드마다 명령, 성공하면 갈 노드, 실패하면 갈 노드를 적는다. −1은 쓰지 않는 갈래다.

| 파일 | 내용 |
| --- | --- |
| `near.pool.xz` | 백준 판에서 옳고 격자에 거의 들어가던 흐름도 1,164가지 |
| `lowcost.pool.xz` | 외길 글자의 되풀이를 공짜로 쳐서 모은 흐름도 25,756가지 |
| `start_68.pool.xz` | 68바이트 코드를 찾은 탐색의 출발점 |
| `solved22.pool` | 앞서 찾은 22자 코드의 흐름도 |
| `start_21.pool.xz` | 첫 21자 코드를 찾은 탐색의 출발점 |
| `solved21_spec.pool` | 명세대로 도는 기계에서 21자에 놓이는 흐름도 350가지 |
| `ring.chart` `ring29.pool` | 큐를 돌리는 정렬의 처음 흐름도(노드 41개)와 줄인 것(29개) |
| `designs/*.chart` | 새로 짠 알고리즘 18가지의 처음 흐름도 |
| `nodes22.pool.xz` | 노드 22개짜리 흐름도 24,375가지 |
| `essential18.pool.xz` | 필수 글자 수가 18이나 19인 흐름도 9,110가지 |
| `start_21_boj.txt` | 백준 판 21자 코드를 찾은 탐색의 출발점. 22자 코드 413개 |
| `solved21_boj.pool` | 백준 판 21자 코드 172,310개를 이루는 흐름도 32가지 |
| `screened21.pool` | 21자 배치가 깊이 들어가는 흐름도 200가지. 여기서는 코드가 나오지 않았다 |
