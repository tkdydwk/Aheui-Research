#!/bin/bash
export WM=-2
for n in 22 21 20 19 18 17; do ./cover7run ../c0/u_0.cfg all 3 $n 0 1 2>>fa.err; done > full_a.log
