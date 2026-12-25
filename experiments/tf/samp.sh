#!/bin/bash
export WM=-2
for a in "2 23 24" "2 22 24" "3 22 60" "3 21 60" "3 20 60" "4 21 400" "4 20 400" "5 20 2000" "5 19 2000" "6 19 6000" "6 18 6000" "7 18 20000" "7 17 20000" "8 17 40000"; do set -- $a; timeout 100 ./cover7 ../c0/u_0.cfg all $1 $2 7 $3 2>/dev/null || echo "H $1 n $2 timeout"; done
