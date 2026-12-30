# 한글 7자, 모든 모음, 모든 배치. 끝난 조각은 건너뛰므로 멈췄다가 다시 돌려도 된다. 사용: bash full.sh [스레드 수]
set -eo pipefail; cd "$(dirname "$0")"; X=./bin/out/short.exe; O=out/full; export LBT=${1:-6}; mkdir -p $O
for i in $(seq 0 99); do [ -f $O/r7-100-$i.tsv ] || SPLIT=10 $X part r7 3500 1 1 $O 100 $i; done
uniq_(){ LC_ALL=C sort -u; }
[ -f $O/s0.txt ] || { cat $O/*.hold | uniq_ > $O/s0.t; mv $O/s0.t $O/s0.txt; }
stage(){ # 입력 걸음수 출력 묶음크기
  local d=$O/c_$3; mkdir -p $d; [ -f $d/in.done ] || { split -l $4 -d -a 4 $O/$1 $d/in_; touch $d/in.done; }
  for f in $d/in_????; do n=${f##*_}; [ -f $d/out_$n ] || { $X more $f $2 $d/t_$n | tee -a $d/log.txt; mv $d/t_$n $d/out_$n; }; done
  cat $d/out_???? | uniq_ > $O/$3; echo "$3: $(wc -l < $O/$1) -> $(wc -l < $O/$3)"; }
stage s0.txt 3500 s1.txt 8000
stage s1.txt 70000 s2.txt 3000
$X same $O/s2.txt $O/s3.txt 4000 any   # 앞으로의 실행이 같은 후보는 하나만 남긴다
stage s3.txt 300000000 s4.txt 60       # 메모리 한계까지 실행. 메모리를 많이 쓰므로 스레드를 줄이는 편이 좋다
if [ -s $O/s4.txt ]; then $X same $O/s4.txt $O/s5.txt 4000 any; $X grow $O/s5.txt.keys 10000 3 | tee $O/s5.log; fi
echo "정답 후보 $(find $O -name '*.surv' -size +0 | wc -l)개 파일, 마지막까지 남아 grow 로 확인한 것 $(wc -l < $O/s4.txt)개"
