# grids -> minimized op-level CFG -> automaton
import sys
from c2a import *
VI={0:'R1',2:'R2',13:'D1',17:'D2',4:'L1',6:'L2',8:'U1',12:'U2',18:'H',20:'V',19:'B'}
CHO='ㄱㄲㄴㄷㄸㄹㅁㅂㅃㅅㅆㅇㅈㅉㅊㅋㅌㅍㅎ'
def opname(ch):
    b=ord(ch)-0xAC00; L,V,T=b//588,b//28%21,b%28
    return chr(0xAC00+L*588+T),V
STD=set(NEED)
def cfg(txt):
    G=[l.replace('·',' ') for l in txt.split('\n')]; H=len(G); mc=max(map(len,G))
    # canonical op map: base char with vowel ㅏ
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
    nodes={}; order=[]
    def get(k):
        if k not in nodes: nodes[k]=len(order); order.append(k)
        return nodes[k]
    get((0,0,1,1)); P=[]; i=0
    while i<len(order):
        r,c,d,s=order[i]; i+=1; ch=G[r][c]
        if '가'<=ch<='힣':
            op,V=opname(ch); m=VI.get(V)
            if m is None: pass
            elif m[0] in 'RDLU' : d='RDLU'.index(m[0]); s=int(m[1])
            elif m=='B': d=(d+2)%4
            elif m=='H' and d%2==1: d=(d+2)%4
            elif m=='V' and d%2==0: d=(d+2)%4
        else: op='아'
        if op=='하': P.append((op,i-1,i-1)); continue
        f=get((*nxt(r,c,d,s),d,s)); e=(d+2)%4; rv=get((*nxt(r,c,e,s),e,s)) if NEED[op]>0 else f
        P.append((op,f,rv))
    return P
def minimize(P):
    # keep only taken edges, skip nops, merge equivalent
    E=set(); random.seed(1); T=[list(p) for n in range(1,6) for p in itertools.permutations([0,-4,3,8,1][:n])]+[random.sample(range(-1000,1001),n) for n in (7,12,25)]
    for t in T:
        ok,_=run(P,t,E,20000+len(t)**2*200)
        if not ok: return None
    def sk(x):
        k=0
        while P[x][0]=='아' and k<100: x=P[x][1];k+=1
        return x
    R=sorted({x for x,_ in E if P[x][0]!='아'}|{i for i,p in enumerate(P) if p[0]=='하'}); 
    g={x:(P[x][0], sk(P[x][1]) if (x,0) in E else -1, sk(P[x][2]) if (x,1) in E else -1) for x in R}
    # merge compatible exact-equivalent nodes (partition refinement)
    cl={x:g[x][0]+str(g[x][1]>=0)+str(g[x][2]>=0) for x in R}
    while True:
        sig={x:(cl[x],cl.get(g[x][1]),cl.get(g[x][2])) for x in R}; ids={}; n2={x:ids.setdefault(sig[x],len(ids)) for x in R}
        if len(set(n2.values()))==len(set(cl.values())): cl=n2; break
        cl=n2
    s=sk(0); ix={cl[s]:0}; o=[s]
    for x in o:
        for y in g[x][1:]:
            if y>=0 and cl[y] not in ix: ix[cl[y]]=len(o); o.append(y)
    return [(g[x][0], ix[cl[g[x][1]]] if g[x][1]>=0 else (ix[cl[g[x][2]]] if g[x][2]>=0 else 0), ix[cl[g[x][2]]] if g[x][2]>=0 else (ix[cl[g[x][1]]] if g[x][1]>=0 else 0)) for x in o]
if __name__=='__main__':
    J=int(sys.argv[2]); k=0; seen=set()
    for fn in sys.argv[1].split(','):
        t=[b for b in open(fn).read().split('\n\n') if b.strip()]
        for b in t:
            L=[l for l in b.split('\n') if l and not l.startswith('size')]
            if not L or not any('가'<=c<='힣' for c in L[0]): continue
            P=cfg('\n'.join(L)); 
            Q=minimize(P)
            if Q is None: print('bad'); continue
            if str(Q) in seen: continue
            seen.add(str(Q)); x=conv(Q,J,f'{sys.argv[3]}{k}.txt'); print(f'{sys.argv[3]}{k}.txt',x); k+=1
