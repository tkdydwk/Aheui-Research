#!/bin/bash
# batch.sh autos shapes B secs seed  : prints shape result counts
for r in $2; do for f in $1; do n=$(timeout $(( $4*3 )) ./beam $f.txt $r 40 $3 $4 $5 2 1 2>/dev/null | tee -a sols_$f\_$r.txt | grep -c '^$'); echo "$f $r cells $(( ${r//,/+} )) sols $n"; done; done
