#!/bin/bash
# shapes whose first line is empty (R[0]=0): run the same search with one more leading empty row
export WM=-2
cd /home/claude/ex/tf
while pgrep -f full_a.sh >/dev/null; do sleep 3; done
for spec in "2 23" "2 22" "2 21" "2 20" "2 19" "2 18" "2 17" "3 22" "3 21" "3 20" "3 19" "3 18" "3 17" "4 21" "4 20" "4 19" "4 18" "4 17" "5 20" "5 19" "5 18" "5 17" "6 19" "6 18" "6 17" "7 18" "7 17" "8 17"; do set -- $spec; ./cover7e ../c0/u_0.cfg all $1 $2 0 1 2>>fc.err; done > full_c.log; echo ALLDONE >> full_c.log
