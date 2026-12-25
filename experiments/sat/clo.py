import sys
def load(fn):
    L=open(fn).read().split('\n'); Q=int(L[0]); tr=[None]*Q; nm=[None]*Q
    for l in L[1:Q+1]:
        t=l.split(); i=int(t[0]); nm[i]=t[1]; n=int(t[2]); p=3; r=[]
        for _ in range(n):
            o,rv,m=t[p],int(t[p+1]),int(t[p+2]); r.append((o,rv,[int(x) for x in t[p+3:p+3+m]])); p+=3+m
        tr[i]=r
    return tr,nm
def closure(tr):
    INF=10**6; Q=len(tr); clo=[None]*Q
    for it in range(60):
        ch=False
        for q in range(Q-1,-1,-1):
            best=None
            for o,rv,to in tr[q]:
                s={q}; ready=True
                for z in to:
                    if clo[z] is None: ready=False;break
                    s|=clo[z]
                if ready and (best is None or len(s)<len(best)): best=s
            # allow cycles: treat arrival unresolved as itself
            if best is None:
                for o,rv,to in tr[q]:
                    s={q}; 
                    for z in to: s|= clo[z] if clo[z] is not None else {z}
                    if it>0 and (best is None or len(s)<len(best)): best=s
            if best is not None and (clo[q] is None or len(best)!=len(clo[q])): clo[q]=best; ch=True
        if not ch and it>2: break
    return clo
if __name__=='__main__':
    for f in sys.argv[1:]:
        tr,nm=load(f)
        if len(tr)<10: print(f,'dead'); continue
        c=closure(tr); print(f,len(tr),'closure',len(c[0]) if c[0] else None,flush=True)
