import sys
from clo import load
def prune(fn,out):
    tr,nm=load(fn); Q=len(tr); dead=[False]*Q; ch=True
    while ch:
        ch=False
        for q in range(Q):
            if dead[q]: continue
            tr[q]=[t for t in tr[q] if not any(dead[z] for z in t[2])]
            if not tr[q]: dead[q]=True; ch=True
    if dead[0]: return None
    idx={0:0}; o=[0]
    for q in o:
        for _,_,to in tr[q]:
            for z in to:
                if z not in idx: idx[z]=len(o); o.append(z)
    # min "cost" = size of smallest closed set, by iterated greedy with shared weights
    import random
    def cost(q0,rng):
        # value iteration for per-q cost treating arrivals ({..}) as boundary
        cost={q:10**6 for q in o}
        for it in range(200):
            c=False
            for q in reversed(o):
                b=min(1+sum(0 if nm[z][0]=='{' else cost[z] for z in t[2])+rng.random()*0.01 for t in tr[q])
                if b<cost[q]-0.02: cost[q]=b;c=True
            if not c:break
        # closed set under best choices; arrivals choose
        best=None
        for rep in range(300):
            seen={q0}; st=[q0]
            while st:
                q=st.pop(); opts=[]
                for t in tr[q]:
                    v=1+sum(0 if nm[z][0]=='{' else cost[z] for z in t[2])+sum((0 if z in seen else 2*rng.random()*3) for z in t[2] if nm[z][0]=='{')+rng.random()*.5
                    opts.append((v,t))
                t=min(opts,key=lambda x:x[0])[1]
                for z in t[2]:
                    if z not in seen: seen.add(z); st.append(z)
            if best is None or len(seen)<best: best=len(seen)
        return best
    c=cost(0,random.Random(1))
    with open(out,'w') as f:
        print(len(o),file=f)
        for q in o: print(idx[q],nm[q],len(tr[q]),' '.join(f"{a} {b} {len(to)}"+''.join(f" {idx[z]}" for z in to) for a,b,to in tr[q]),file=f)
    return len(o),c
if __name__=='__main__':
    for f in sys.argv[1:]:
        try: r=prune(f,f.replace('.txt','.p')); 
        except Exception as e: r=repr(e)
        print(f,r,flush=True)
