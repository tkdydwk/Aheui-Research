#!/bin/bash
# screen.sh dir shape secs B outdir
mkdir -p $5; ls $1/*.txt | xargs -P2 -I{} bash -c 'f={}; o='$5'/$(basename $f .txt)_'$2'.txt; timeout 60 ./beam $f '$2' 40 '$4' '$3' $RANDOM 6 1 2>/dev/null >> $o; [ -s $o ] || rm -f $o'
for f in $5/*_$2.txt; do [ -s $f ] && echo "$(grep -c "^$" $f) $f"; done | sort -rn | head -40
