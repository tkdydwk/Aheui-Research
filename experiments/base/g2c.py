# grid(s) -> CFG with node = (cell, exit ds)
import sys; sys.path.insert(0,'/home/claude/sat')
import g2a
from c2a import NEED
def cfg(txt):
    G=[l.replace('·',' ') for l in txt.split('\n')]; H=len(G); mc=max(map(len,G))
    def nxt(r,c,d,s):
        while True:
            if d==0: c+=s; c=0 if c>mc else c
            elif d==2:
                c-=s
                if c<0:
                    c=mc
                    while c>=len(G[r]): c-=1
            elif d==1:
                r+=s
                if r>H-1:
                    r=0
                    while c>=len(G[r]): r+=1
            else:
                r-=s
                if r<0:
                    r=H-1
                    while c>=len(G[r]): r-=1
            if c<len(G[r]): return r,c
    def norm(r,c,d,s):
        n=0
        while True:
            ch=G[r][c]
            if '가'<=ch<='힣':
                op,V=g2a.opname(ch); m=g2a.VI.get(V)
                if m is None: pass
                elif m[0] in 'RDLU': d='RDLU'.index(m[0]); s=int(m[1])
                elif m=='B': d=(d+2)%4
                elif m=='H' and d%2==1: d=(d+2)%4
                elif m=='V' and d%2==0: d=(d+2)%4
            else: op='아'
            if op!='아' or n>50: return (r,c,d,s),op
            r,c=nxt(r,c,d,s); n+=1
    nodes={}; order=[]; ops=[]
    def get(r,c,d,s):
        k,op=norm(r,c,d,s)
        if k not in nodes: nodes[k]=len(order); order.append(k); ops.append(op)
        return nodes[k]
    get(0,0,1,1); P=[]; i=0
    while i<len(order):
        r,c,d,s=order[i]; op=ops[i]; i+=1
        if op=='하': P.append((op,i-1,i-1)); continue
        f=get(*nxt(r,c,d,s),d,s); e=(d+2)%4; rv=get(*nxt(r,c,e,s),e,s) if NEED[op]>0 else f
        P.append((op,f,rv))
    return P
if __name__=='__main__':
    k=0; seen=set()
    for b in open(sys.argv[1]).read().split('\n\n'):
        b='\n'.join(l for l in b.split('\n') if l and not l.startswith('size'))
        if not b: continue
        P=cfg(b)
        if str(P) in seen: continue
        seen.add(str(P)); open(f'{sys.argv[2]}{k}.cfg','w').write(f"{len(P)}\n"+'\n'.join(f"{a} {x} {y}" for a,x,y in P)+'\n'); print(k,len(P)); k+=1
