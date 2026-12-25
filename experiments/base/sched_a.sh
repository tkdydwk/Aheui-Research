#!/bin/bash
cd /home/claude/ex
# core A: after the tempering run ends, grow a pool from the new family, lay it out, and keep tempering with other seeds
while pgrep -x pt >/dev/null; do sleep 5; done
./pool 23 600 31 p23b.txt c0/pt23.cfg > pool_b.log 2>&1
shuf --random-source=<(yes 1) p23b.txt > p23bs.txt
./laypool p23bs.txt 0 1 1200 h/lpb.txt 30 23:2:0:0 23:3:0:0 > lpb.log 2>&1
./pt 3000 22 cgo/pt3.txt c0/j1.cfg c0/j2.cfg c0/j3.cfg > /dev/null 2> pt3.log
