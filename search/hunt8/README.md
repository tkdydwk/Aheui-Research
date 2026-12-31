# 8자 배치 찾기 (증명이 아니다)

`docs/lower_bound_64bit.md` 9절의 표본 수치를 얻은 프로그램이다. 산술이 `타`뿐이고 `ㅊ`이 하나인 8자 배치 가운데 어려운 것을 담금질로 찾고, Lean 정리의 조건에 드는지 본다. 조건은 여기서 따로 짠 것이고, Lean이 확인한 것이 아니다.

| 폴더 | 하는 일 |
| --- | --- |
| `hunt` | 갈림길의 깊이가 끝없는 배치를 찾는다. `../lay_글자.txt`에 쓴다 |
| `grow` | 거기에 큐가 자라는 것까지 겨냥한다. `../lay_G_글자.txt` |
| `grow3` | `no_grow` `no_feed` `no_made`를 모두 피하는 것을 겨냥한다. `../lay_T_글자.txt` |
| `room` | `no_room`의 조건(큐에 있는 서로 다른 값이 읽은 글자 수보다 끝없이 늘지 않는다)을 피하는 배치를 찾는다. C++ 파일 하나이다. `g++ -O2 -std=c++17 -o room room.cpp`, `./room HPRBDSOD 60 1` (글자, 초, 난수 씨). 8자에서는 찾지 못했지만 있다. `counter.py`가 그런 `HPRBDSOD` 배치 하나를 정확한 움직임으로 확인한다. `room.cpp`는 `HPRBDSODDO`처럼 10자부터 찾는다. `push.py`는 `타`와 상수 0으로 자유 글자를 하나도 잃지 않고 도는 8자 배치를 확인한다 |
| `check` | 찾은 배치를 `no_rank`, `no_grow`, `no_feed`, `no_made`의 조건에 차례로 넣는다. 환경 변수 `PRE`로 `G_`나 `T_` 파일을 고른다 |

글자는 `H` ㅎ, `P` 맣, `R` 밯, `B` ㅊ, `D` ㅃ, `S` 상, `O` 타, `Q` 마, `X` 빈 글자로 적는다. 실행은 폴더 안에서 한다.

```
dotnet build -c Release -o bin
./bin/game HPRBDSOX 40 3 4          # 찾기: 글자, 초, 난수 씨, 스레드
PRE=T_ ./bin/game HPRBDSOX 30 1 1   # check: 글자, 초, 난수 씨, 스레드
```
