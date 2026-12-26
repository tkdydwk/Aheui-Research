# 아희로 수 정렬하기: 22자 코드와 하한의 형식 증명

한글 난해한 언어 [아희](https://aheui.readthedocs.io)로 백준 2750번 「수 정렬하기」를 푸는 가장 짧은 코드를 연구한 기록입니다.

```
샌투저샤뭉파빠쌴
븅서묳더벌하소
빠쳐샇써사쑿뿌
```

한글 22자와 줄바꿈 2개, 68바이트입니다. 모든 유효한 입력을 정렬한다는 것을 Lean 4로 증명했습니다. 어떻게 찾았는지는 [22자 코드를 찾은 과정](docs/search.md)에 적었습니다.

## 결과

| 주장 | 근거 |
| --- | --- |
| 한글 22자 코드 하나, 23자 코드 두 개, 24자 코드 하나가 모든 유효한 입력을 정렬한다 | Lean 증명 |
| 어떤 풀이든 한글이 6자 이상 필요하다. 밯을 쓰지 않으면 7자, 거기에 망까지 쓰면 8자 이상이다 | Lean 증명 |
| 필요한 명령의 종류는 정확히 6가지다. 밯을 쓰지 않으면 정확히 7가지다 | Lean 증명 |
| 코드 1의 흐름도를 구현하고 한 글자에 한 역할만 맡기면 줄바꿈까지 세어 25자가 최소다 | Lean 증명 |
| 한 글자가 여러 역할을 겸해도 그 흐름도로는 25자보다 짧아지지 않는다 | C++ 전수 계산 |
| 한글 21자 코드는 아직 찾지 못했다 | 실험. 증명이 아니다 |

**22자가 최소라는 증명은 아닙니다.** 증명된 하한 6자와 찾은 코드 22자 사이는 아직 모릅니다. 백준에 제출해 보지도 않았습니다.

## 네 코드

| | 파일 | 길이 | 명세, rpaheui 1.2.5 | 백준의 rpaheui 1.2.2-24 |
| --- | --- | --- | --- | --- |
| 코드 1 | [sort23.aheui](programs/sort23.aheui) | 23자 + 줄바꿈 2 | 옳다 | 틀린다 |
| 코드 2 | [sort23_boj.aheui](programs/sort23_boj.aheui) | 23자 + 줄바꿈 2 | 옳다 | 옳다. 0이 든 큰 입력에서 느리다 |
| 코드 3 | [sort24_boj.aheui](programs/sort24_boj.aheui) | 24자 + 줄바꿈 2 | 옳다 | 옳다. 빠르다 |
| **코드 4** | [sort22.aheui](programs/sort22.aheui) | **22자 + 줄바꿈 2** | 옳다 | 옳다. 빠르다 |

코드 4는 코드 3과 같은 비교를 같은 차례로 합니다. 배치만 더 촘촘합니다.

백준의 판에서 `-O2` 최적화까지 포함한 동작은 증명하지 않았고 실행으로만 확인했습니다.

## 폴더

| 폴더 | 내용 |
| --- | --- |
| [docs](docs) | [22자 코드를 찾은 과정](docs/search.md), 23자 코드까지의 [해설](docs/guide.md)과 [논문](docs/paper.md) |
| [programs](programs) | 모든 프로그램의 C++ 판과 파이썬 판, 아희 코드 네 개 |
| [proofs](proofs) | Lean 증명. [AheuiSort.lean](proofs/AheuiSort.lean) 하나로 합친 것과 나뉜 원본 |
| [search](search) | 전수 탐색 프로그램과 결과, 22자 코드를 찾은 프로그램([pack](search/pack)) |
| [found](found) | 찾은 22자, 23자 코드와 흐름도 목록 |
| [experiments](experiments) | 탐색에 쓴 프로그램과 기록. 다듬지 않은 작업 파일이다 |

## 확인하기

증명 (Lean 4.28.0, 외부 라이브러리 없음, 약 2분, 메모리 약 2GB)

```
lean proofs/AheuiSort.lean
```

프로그램 (C++20 또는 파이썬 3.10 이상)

```
cd programs
python3 check.py
g++ -O2 -std=c++20 -o check check.cpp && ./check 3000
```

전수 탐색 (줄 수 H = 1–8, 글자 수 n = 17부터 25 − H까지, 한 코어로 약 2시간)

```
cd search
g++ -O3 -march=native -std=c++20 -o flow_search flow_search.cpp
./flow_search all 3 22
```

이 연구와 코드, 증명, 문서는 Claude(Anthropic)와 함께 만들었습니다.
