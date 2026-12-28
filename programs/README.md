# 아희 정렬 코드: 프로그램 모음

절 번호와 정리 이름은 [해설](../docs/guide.md)을 따른다.

| 하는 일 | 파이썬 | C++ |
| --- | --- | --- |
| 코드 1, 2, 3을 옮긴 것. 코드 4와 5는 코드 3과, 코드 6은 코드 2와 하는 일이 같다 | `sort1.py` `sort2.py` `sort3.py` | `sort1.cpp` `sort2.cpp` `sort3.cpp` |
| 아희 실행기 (`--old`는 백준의 옛 판) | `aheui.py` | `aheui.hpp` `aheui.cpp` |
| 옮긴 코드와 아희 코드 견주기 | `check.py` | `check.cpp` |
| 흐름도 뽑기와 실행 | `flowchart.py` | `flowchart.hpp` `flowchart.cpp` |
| 쌍둥이 실행 실험 (정리 A, B) | `twins.py` | `twins.cpp` |
| 여섯 가지 명령만 쓰는 코드 만들기 (정리 C) | `tree6.py` | `tree6.cpp` |
| 배치 찾기 (정리 D와 6.3절) | `layout.py` | `layout.cpp` |
| 흐름도 줄이기 (6.1절) | `shrink.py` | `shrink.cpp` |

아희 코드는 `sort23.aheui`(코드 1), `sort23_boj.aheui`(코드 2), `sort24_boj.aheui`(코드 3), `sort22.aheui`(코드 4), `sort21.aheui`(코드 5), `sort21_boj.aheui`(코드 6)이고, `naive.chart`는 평범하게 쓴 37노드 흐름도다.

파이썬은 3.10 이상, C++은 C++20이면 된다. 다른 라이브러리는 필요 없다.

```
g++ -O3 -march=native -std=c++20 -o shrink shrink.cpp
./shrink naive.chart 600 7
```

사용법은 파일마다 첫머리에 있다.
