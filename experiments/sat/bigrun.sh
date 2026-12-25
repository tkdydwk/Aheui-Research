#!/bin/bash
cd /home/claude/sat
g(){ timeout 400 ./beam cn/$1.txt $2 40 $3 $4 $RANDOM $5 $6 2>/dev/null > big/$1_$2_$3_$5_$RANDOM.txt; }
export -f g
for i in 1 2 3; do printf '%s\n' "y1 9,9,8 120000 100 2 1" "y1 9,9,8 80000 80 6 1" "y1 13,13 100000 60 2 1" "y1 9,8,9 100000 60 4 1" "y1 8,9,9 100000 60 4 1" "y0 9,9,8 100000 60 4 1" "y2 9,9,8 120000 60 4 1" "y1 10,8,8 100000 60 4 1" "y1 10,9,7 100000 60 4 1" "y1 7,7,6,6 100000 60 4 1"; done | xargs -P2 -I{} bash -c 'g {}'
