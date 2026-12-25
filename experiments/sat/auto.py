# belief-state automaton for "gnome sort" family of Aheui programs
import sys, itertools
from collections import defaultdict, deque
K=5
def C(k): return (k,)*K
def V(*l): return tuple(l)
Z='Z'
# symbols
S_=V(17,-300,4,999,0)
X_=V(5,-7,0,1000,-1000)
IN_a,IN_b=V(3,0,1000,-5,9),V(-4,-7,0,-1000,0)     # a>b
OUT_a,OUT_b=IN_b,IN_a                              # a<b
N1=C(1); N2=V(2,3,7,40,1000)
# state: (stores tuple(A,S), sel, flag)
W={
 'Start':(((),()),0,0),
 'Rn1':(((N1,),(Z,)),0,0),
 'Rn2':(((N2,),(Z,)),0,0),
 'A0S1':(((),(Z,S_)),0,0),
 'A1S1':(((IN_b,),(Z,S_)),0,0),
 'A1S0':(((IN_b,),()),0,0),
 'A0S0':(((),()),0,0),
 'inS1':(((Z,IN_a,IN_b),(Z,S_)),0,0),
 'inS0':(((Z,IN_a,IN_b),()),0,0),
 'outS1':(((Z,OUT_a,OUT_b),(Z,S_)),0,0),
 'outS0':(((Z,OUT_a,OUT_b),()),0,0),
}
OPS=['방','빠','파','마','바','반','받','다','따','타','나','라','자','차','사','산','싸','싼','망','맣','밝','하','아']
MAXA,MAXS=5,5
def goal(w,st):
    (A,S),sel,f=st
    if w=='Start':
        if f==1 and A==(X_,) and S==() and sel==0: return ('Rn1','Rn2')
        return None
    if w=='Rn2':
        if f==1 and sel==0 and S==(Z,X_) and len(A)==1 and A[0]==tuple(v-1 for v in N2): return ('Rn1','Rn2')
        return None
    if w=='Rn1':
        if f==1 and sel==0 and A==() and S==(Z,X_): return ('A0S1',)
        if f==1 and sel==0 and A==(X_,) and S==(Z,): return ('A1S1','A1S0')
        return None
    if w in('A0S1','A1S1','inS1'):
        if sel==0 and S==(Z,) and A==W[w][0][0]+(S_,):
            return ('A1S1','A1S0') if w=='A0S1' else ('inS1','inS0','outS1','outS0')
        return None
    if w in('outS1','outS0'):
        S0=W[w][0][1]
        if sel==0 and A==(Z,OUT_b) and S==S0+(OUT_a,): return ('A1S1','inS1','outS1')
        if sel==0 and A==(Z,) and S==S0+(OUT_a,OUT_b): return ('A0S1','A1S1','inS1')
        return None
    if w=='inS0':
        if f==2 and sel==0 and A==(Z,IN_a) and S==(): return ('A1S0','inS0')
        return None
    if w=='A1S0':
        if f==2 and sel==0 and A==() and S==(): return ('A0S0',)
        return None
    return None
def step(w,st,op):
    """returns None invalid, or (st', rev) or 'END'"""
    (A,S),sel,f=st
    L=[A,S]; cur=L[sel]
    def out(c=None,sl=None,fl=None,rev=False,LL=None):
        l=LL if LL else [A,S]
        if c is not None: l[sel]=c
        if len(l[0])>MAXA or len(l[1])>MAXS: return None
        return (((l[0],l[1]),sel if sl is None else sl,f if fl is None else fl),rev)
    if op=='아': return out()
    if op=='방':
        if w in('Start','Rn1','Rn2') and f==0: return out(cur+(X_,),fl=1)
        return None
    if op in('바','반','받'): return out(cur+(C({'바':0,'반':2,'받':3}[op]),))
    if op=='밝': return out(cur+(C(9),))   # stands for 밟(9)
    if op=='사': return out(sl=0)
    if op=='산': return out(sl=1)
    if op=='하':
        if w in('A0S0','A1S0') and not any(x==IN_b for x in A+S) and (w=='A0S0' or f>0):
            if len(cur)==0 or all(v%256==0 for v in cur[-1]): return 'END'
        return None
    need={'빠':1,'파':2,'마':1,'다':2,'따':2,'타':2,'나':2,'라':2,'자':2,'차':1,'싸':1,'싼':1,'망':1,'맣':1}[op]
    n=len(cur)
    has=n if (n==0 or cur[0]!=Z) else n-1
    if has<need:
        if n and cur[0]==Z: return None
        return out(rev=True)
    if op=='빠': return out(cur+(cur[-1],))
    if op=='파': return out(cur[:-2]+(cur[-1],cur[-2]))
    if op=='마': return out(cur[:-1])
    if op=='차':
        t=cur[-1]; z=[v==0 for v in t]
        if all(z): return out(cur[:-1],rev=True)
        if any(z): return None
        return out(cur[:-1])
    if op in('싸','싼'):
        t=0 if op=='싸' else 1
        if t==sel: return out()
        l=[A,S]; v=cur[-1]; l[sel]=cur[:-1]; l[t]=l[t]+(v,)
        return out(LL=l)
    if op=='망':
        if w in('inS0','A1S0') and f in(0,2) and cur[-1]==IN_b and f==0: return out(cur[:-1],fl=1)
        return None
    if op=='맣':
        if f==1 and w in('inS0','A1S0') and cur[-1]==C(9): return out(cur[:-1],fl=2)
        return None
    y,x=cur[-1],cur[-2]
    if op in('나','라') and any(v==0 for v in y): return None
    if op=='자':
        r=[a>=b for a,b in zip(x,y)]
        if all(r): v=C(1)
        elif not any(r): v=C(0)
        else: return None
    else:
        fn={'다':lambda a,b:a+b,'따':lambda a,b:a*b,'타':lambda a,b:a-b,'나':lambda a,b:a//b,'라':lambda a,b:a%b}[op]
        v=tuple(fn(a,b) for a,b in zip(x,y))
    return out(cur[:-2]+(v,))
