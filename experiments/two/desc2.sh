#!/bin/bash
# continuation: find a two-row program with n cells, then start the next search (n-1) from its graph
cd /home/claude/ex/two
cur=${1:-../c0/u_0.cfg}; n=${2:-32}; T=${3:-900}; seed=${4:-1}
while [ $n -ge 23 ]; do
  rm -f d_${seed}_$n.txt 2>/dev/null
  timeout $((T+60)) ./guided2 $cur $n 2 $T $((seed*100+n)) d_${seed}_$n.txt 0.05 500 > d_${seed}_$n.log 2>&1
  if [ -s d_${seed}_$n.txt ]; then
    python3 ../g2c.py d_${seed}_$n.txt dc_${seed}_${n}_ > /dev/null 2>&1
    f=$(ls dc_${seed}_${n}_* 2>/dev/null | head -1)
    echo "n $n solved -> $f" >> desc_$seed.log
    [ -n "$f" ] && cur=$f
    n=$((n-1))
  else echo "n $n failed" >> desc_$seed.log; seed2=$((seed+10)); seed=$seed2; [ $seed -gt 60 ] && exit; fi
done
