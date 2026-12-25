#!/bin/bash
export WM=-2
{ for n in 24 23 22 21 20 19 18 17; do ./cover7run ../c0/u_0.cfg all 1 $n 0 1 2>>fb.err; done
for n in 23 22 21 20 19 18 17; do ./cover7run ../c0/u_0.cfg all 2 $n 0 1 2>>fb.err; done
for n in 21 20 19 18 17; do ./cover7run ../c0/u_0.cfg all 4 $n 0 1 2>>fb.err; done
for n in 20 19 18 17; do ./cover7run ../c0/u_0.cfg all 5 $n 0 1 2>>fb.err; done
for n in 19 18 17; do ./cover7run ../c0/u_0.cfg all 6 $n 0 1 2>>fb.err; done
for n in 18 17; do ./cover7run ../c0/u_0.cfg all 7 $n 0 1 2>>fb.err; done
./cover7run ../c0/u_0.cfg all 8 17 0 1 2>>fb.err; echo ALLDONE; } > full_b.log
