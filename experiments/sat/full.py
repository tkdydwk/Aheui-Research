import sys,random,itertools,subprocess; sys.path.insert(0,'.')
from c2a import *; import g2a
b=open(sys.argv[1]).read().strip('\n').replace('·',' '); P=g2a.cfg(b); n=0
for vals in ([0,-1,1,256,-256,10,-10],[-1000,1000,3,2,0,-7,5]):
    for m in range(1,8):
        for p in itertools.permutations(vals[:m]):
            ok,k=run(P,list(p),set(),10**6); n+=1
            if not ok: print('FAIL',p); sys.exit(1)
print('perm tests ok',n)
for nm,t in (('rand',random.sample(range(-1000,1001),1000)),('desc',list(range(1000,0,-1))),('asc',list(range(-500,500)))):
    ok,k=run(P,t,set(),10**9); print(nm,ok,k,flush=True)
