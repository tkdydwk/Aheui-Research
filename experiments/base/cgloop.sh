#!/bin/bash
# cgloop.sh id secsPer total
cd /home/claude/ex; T0=$(date +%s); k=0
S=(c0/y.cfg c0/z_0.cfg c0/j1.cfg c0/j2.cfg c0/j3.cfg c0/b25_0.cfg c0/n23.cfg)
while [ $(( $(date +%s)-T0 )) -lt $3 ]; do s=${S[$((RANDOM%7))]}; sl=$((1+RANDOM%5)); sd=$((RANDOM*32768+RANDOM)); ./cg $s $2 $sd $sl cgo/$1_$k.txt >> cgo/log_$1.txt 2>/dev/null; k=$((k+1)); done
