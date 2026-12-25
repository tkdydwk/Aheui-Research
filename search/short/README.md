# 짧은 아희 코드 전수 탐색

`docs/lower_bound_64bit.md` 7절의 계산이다. .NET 10 SDK만 있으면 된다.

```
dotnet build -c Release -o bin/out
```

환경 변수 `PASS=0`은 방향이 정해진 모음(ㅏㅓㅗㅜㅑㅕㅛㅠ)만 쓰게 한다. `LBT`는 스레드 수다.

`short`는 `bin/out/short.exe`를 가리킨다.

| 명령 | 하는 일 |
| --- | --- |
| `PASS=0 short part r7 3500 1 1 out 1 0` | 한글 7자, 배치 무관, 방향이 정해진 모음만 |
| `short part 7 3500 1 1 out 1 0` | 한 줄 7글자, 모음 제한 없음 |
| `short more out/7-1-0.hold 2000000000 out/rest.txt` | 위에서 결론이 안 난 후보를 메모리 한계까지 실행 |
| `short check 11 100` | 격자 탐색을 독립 실행기와 비교 |
| `PASS=0 short checkr 1 3000 25` | 배치 무관 탐색을 독립 실행기와 비교 |
| `short plant ../../programs/sort23.aheui 2 60 1` | 23자 코드에서 2칸을 지우고 되찾기 |

`VERIFY=100000`을 주면 가속기가 건너뛴 결과를 한 걸음씩 돌린 결과와 비교한다.

출력 칸은 모양, 조각 수, 조각 번호, 노드, 잎, 틀린 출력, 오류, 무한 반복, 일찍 끝남, 메모리 초과, 1조 걸음 초과, 미결, 정답 후보, 초의 순서다.

| 파일 | 내용 |
| --- | --- |
| `Core.cs` | 명령 번호, 격자 이동, 시험 입력 |
| `Conf.cs` | 실행 상태 |
| `Search.cs` | 탐색기 |
| `Decider.cs` | 끝나지 않음을 보이는 추상 해석 |
| `Accel.cs`, `Affine.cs` | 순환 건너뛰기 |
| `Brute.cs` | 탐색기와 코드를 공유하지 않는 실행기 |
