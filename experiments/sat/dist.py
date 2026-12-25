from auto import *
import time
def explore(w,Lmax):
    s0=W[w]; d={s0:0}; lay=[s0]; succ={}
    for t in range(Lmax):
        nl=[]
        for s in lay:
            r={}
            for op in OPS:
                if op=='아': continue
                x=step(w,s,op)
                if x is None: continue
                r[op]=x
                if x!='END' and x[0] not in d and goal(w,x[0]) is None:
                    d[x[0]]=t+1; nl.append(x[0])
            succ[s]=r
        lay=nl
    # reverse distances
    rev=defaultdict(list); h={}
    q=deque()
    for s,r in succ.items():
        for op,x in r.items():
            if x=='END' or goal(w,x[0]): 
                if s not in h: h[s]=1; q.append(s)
            else: rev[x[0]].append(s)
    while q:
        s=q.popleft()
        for p in rev[s]:
            if p not in h: h[p]=h[s]+1; q.append(p)
    return d,h,succ
if __name__=='__main__':
    for w in W:
        t=time.time(); d,h,succ=explore(w,8); print(w,len(d),h.get(W[w]),round(time.time()-t,1),flush=True)
