#!/bin/bash
# lay.sh "files" "shapes" B secs seed noise
for r in $2; do for f in $1; do o=lo/$(basename $f .txt)_$r.txt; timeout $(( $4*3+10 )) ./beam $f $r 40 $3 $4 $5 ${6:-2} ${7:-1} 2>/dev/null >> $o; n=$(grep -c '^$' $o); [ $n -gt 0 ] && echo "$f $r cells $(( ${r//,/+} ))+$(( $(echo $r | tr -cd , | wc -c) )) sols $n" && awk 'BEGIN{RS=""}NR==1' $o; done; done; echo done
