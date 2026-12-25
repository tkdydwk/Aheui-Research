#!/bin/bash
# sat.sh auto rows timeout [opts]
t=$(mktemp -p /tmp); ./enc $1.txt $2 $t.cnf 2>/dev/null; s=$(date +%s.%N)
timeout $3 kissat/build/kissat -q ${4:---sat} --seed=${5:-0} $t.cnf > $t.sol; e=$(date +%s.%N)
r=$(head -1 $t.sol|cut -c1-20); echo "$1 $2 ${4:---sat} seed=${5:-0} [${r:-timeout}] $(echo "$e-$s"|bc|cut -c1-6)s"
if [ "$r" = "s SATISFIABLE" ]; then ./enc $1.txt $2 - < $t.sol; echo; fi; rm -f $t*
