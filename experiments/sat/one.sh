#!/bin/bash
# one.sh automaton gmutsecs
f=$1; n=$(basename $f .txt); o=dv/$n
[ -s $o.g ] && exit
for r in 12,12,12 11,11,11; do timeout 30 ./beam $f $r 40 6000 4 $RANDOM 6 1 2>/dev/null | awk 'BEGIN{RS="";ORS="\n\n"}NR<=300 && NR%10==1' > $o.s; [ -s $o.s ] && break; done
[ -s $o.s ] && ./gmut $o.s $2 $RANDOM 2 $(($2/3)) > $o.g 2>/dev/null
[ -s $o.g ] && echo "$(grep '^size' $o.g | tail -1) $n"
rm -f $o.s
