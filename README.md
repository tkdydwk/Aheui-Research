# 아희로 수 정렬하기: 23자 코드와 하한의 형식 증명

한글 난해한 언어 [아희](https://aheui.readthedocs.io)로 백준 2750번 「수 정렬하기」를 푸는 가장 짧은 코드를 연구한 기록입니다.

```
대벌뱡싀빠싼퓨멓
벙뮹텨퍄츄뻐써
샨하조쏳싸섷빠싼
```

한글 23자와 줄바꿈 2개입니다. 모든 유효한 입력을 정렬한다는 것을 Lean 4로 증명했습니다.

## 결과

| 주장 | 근거 |
| --- | --- |
| 한글 23자 코드 두 개와 24자 코드 하나가 모든 유효한 입력을 정렬한다 | Lean 증명 |
| 어떤 풀이든 한글이 6자 이상 필요하다. 밯을 쓰지 않으면 7자, 거기에 망까지 쓰면 8자 이상이다 | Lean 증명 |
| 값을 64비트 정수로 저장하는 아희(백준이 그렇다)에서는 어떤 풀이든 한글이 8자 이상 필요하다. [설명](docs/lower_bound_64bit.md) | Lean 증명 |
| 필요한 명령의 종류는 정확히 6가지다. 밯을 쓰지 않으면 정확히 7가지다 | Lean 증명 |
| 코드 1의 흐름도를 구현하고 한 글자에 한 역할만 맡기면 줄바꿈까지 세어 25자가 최소다 | Lean 증명 |
| 한 글자가 여러 역할을 겸해도 그 흐름도로는 25자보다 짧아지지 않는다 | C++ 전수 계산 |
| 24자(줄바꿈 포함) 코드는 찾지 못했다 | 실험. 증명이 아니다 |

**23자가 최소라는 증명은 아닙니다.** 증명된 하한 6자(64비트에서는 8자)와 찾은 코드 23자 사이는 아직 모릅니다. 백준에 제출해 보지도 않았습니다.

## 세 코드

| | 파일 | 길이 | 명세, rpaheui 1.2.5 | 백준의 rpaheui 1.2.2-24 |
| --- | --- | --- | --- | --- |
| 코드 1 | [sort23.aheui](programs/sort23.aheui) | 23자 + 줄바꿈 2 | 옳다 | 틀린다 |
| 코드 2 | [sort23_boj.aheui](programs/sort23_boj.aheui) | 23자 + 줄바꿈 2 | 옳다 | 옳다. 0이 든 큰 입력에서 느리다 |
| 코드 3 | [sort24_boj.aheui](programs/sort24_boj.aheui) | 24자 + 줄바꿈 2 | 옳다 | 옳다. 빠르다 |

백준의 판에서 `-O2` 최적화까지 포함한 동작은 증명하지 않았고 실행으로만 확인했습니다.

## 폴더

| 폴더 | 내용 |
| --- | --- |
| [docs](docs) | [해설](docs/guide.md)과 [논문](docs/paper.md) |
| [programs](programs) | 모든 프로그램의 C++ 판과 파이썬 판, 아희 코드 세 개 |
| [proofs](proofs) | Lean 증명. [AheuiSort.lean](proofs/AheuiSort.lean) 하나로 합친 것과 나뉜 원본 |
| [search](search) | 전수 탐색 프로그램과 결과 |
| [found](found) | 찾은 25자 코드와 흐름도 목록 |
| [experiments](experiments) | 탐색에 쓴 프로그램과 기록. 다듬지 않은 작업 파일이다 |

## 확인하기

증명 (Lean 4.28.0, 외부 라이브러리 없음, 1분 남짓, 메모리 약 2GB)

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
