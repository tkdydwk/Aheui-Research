#!/bin/bash
cd /home/claude/ex
while pgrep -x laypool >/dev/null; do sleep 5; done
for i in 1 2 3 4 5 6; do ./gfast s23.txt 500 $((100+i)) $((1+i%3)) g22.txt $( [ $((i%3)) = 0 ] && echo 8,8,8 || ( [ $((i%3)) = 1 ] && echo 9,8,8 || echo 9,9,8 ) ) 100 >> gf.log 2>&1; done
