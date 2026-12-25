#!/bin/bash
cd /home/claude/sat; a=$1; n=$(echo $a | tr '/' '_' | sed 's/.txt//')
timeout 90 ./beam $a 9,9,8 40 100000 14 $RANDOM 4 1 2>/dev/null > fin/$n.s
if [ -s fin/$n.s ]; then awk 'BEGIN{RS="";ORS="\n\n"}NR%7==1' fin/$n.s | head -400 > fin/$n.t; timeout 100 ./gmut fin/$n.t 30 $RANDOM 2 10 2>/dev/null > fin/$n.g; echo "$(grep -c '^$' fin/$n.s) $(grep ^size fin/$n.g | tail -1) $n"; fi
