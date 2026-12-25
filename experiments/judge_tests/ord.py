# -*- coding: utf-8 -*-
import sys, io
sys.path.insert(0,'/home/claude/jit/rpaheui')
from aheui import compile as C, const as c
src=io.open(sys.argv[1],encoding='utf-8').read()
k=C.Compiler(); k.compile(src)
def dump(k,t):
    print('== '+t)
    lab={}
    for l,d in k.label_map.items(): lab.setdefault(d,[]).append(l)
    for i,(op,v) in enumerate(k.lines):
        nm=C.OP_NAMES[op]
        s='%3d %s'%(i,nm)
        if op in c.OP_JUMPS: s+=' -> %d'%k.label_map[v]
        elif C.OP_USEVAL[op]: s+=' %d'%v
        print(s)
k.optimize_jump(); r=k.optimize_deadcode2(); k.optimize_adjust(r); dump(k,'before order')
# list candidate moves
lines=k.lines
jm={};jr={}
for dep,(op,v) in enumerate(lines):
    if op==c.OP_JMP:
        d=k.label_map[v]; jm[dep]=d; jr[d]=-1 if d in jr else dep
for i in range(1,len(lines)):
    if i in jr and jr[i]!=-1 and (i-1) in jm:
        ix=i; ok=False
        while ix+1<len(lines):
            ix+=1
            if ix in jm: ok=True;break
            if ix in jr or lines[ix][0] in c.OP_BRANCHES: break
        print('block %d..%d from jmp %d %s'%(i,ix,jr[i],('BAD' if ix<jr[i] else 'fine') if ok else 'not movable'))
