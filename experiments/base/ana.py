import sys; sys.path.insert(0,'/home/claude/sat')
from c2a import *; import g2a
def ana(b):
    G=[l.replace('·',' ') for l in b.split('\n')]; H=len(G); mc=max(map(len,G))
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
    # trace all tests, record (cell, ds_in) -> op, outcomes
    vis={}
    random.seed(1); T=[list(p) for n in range(1,6) for p in itertools.permutations([0,-4,3,8,1][:n])]
    for t in T:
        st=[[],[],[],[],[]]; last=0; sel=0; r=c=0; d,sp=1,1; rd=-1; out=[]
        while True:
            ch=G[r][c]
            key=(r,c,d,sp)
            if '가'<=ch<='힣':
                op,V=g2a.opname(ch); m=g2a.VI.get(V)
                if m is None: pass
                elif m[0] in 'RDLU': d='RDLU'.index(m[0]); sp=int(m[1])
                elif m=='B': d=(d+2)%4
                elif m=='H' and d%2==1: d=(d+2)%4
                elif m=='V' and d%2==0: d=(d+2)%4
            else: op='아'
            s=st[sel]; ok=1
            if op=='하': vis.setdefault(key,[op,set()])[1].add('E'); break
            if len(s)<NEED[op]: ok=0
            else:
                q=sel==3; pop=(lambda: s.pop(0)) if q else (lambda: s.pop())
                def push(i,v):
                    global last
                    st[i].append(v)
                if op=='방': push(sel,len(t) if rd<0 else t[rd]); rd+=1
                elif op=='빠':
                    if q: s.insert(0,s[0])
                    else: push(sel,s[-1] if sel!=4 else lastp)
                elif op=='파':
                    if q: s[0],s[1]=s[1],s[0]
                    else: s[-1],s[-2]=s[-2],s[-1]
                elif op=='마': pop()
                elif op in '바반받밟밤발밦밝밣': push(sel,{'바':0,'반':2,'받':3,'밟':9,'밤':4,'발':5,'밦':6,'밝':7,'밣':8}[op])
                elif op in '다타자따나라':
                    y=pop();x=pop(); s.append({'다':lambda:x+y,'타':lambda:x-y,'자':lambda:int(x>=y),'따':lambda:x*y,'나':lambda:x//y,'라':lambda:x%y}[op]())
                elif op=='차': ok=0 if pop()==0 else 1
                elif op in '사산삳상샇': sel=JO[op]
                elif op in '싸싼싿쌍쌓':
                    v=pop(); st[JO[op]].append(v)
                    if JO[op]==4: lastp=v
                elif op=='망': out.append(pop())
                elif op=='맣': pop()
            vis.setdefault(key,[op,set()])[1].add('F' if ok else 'R')
            if not ok: d=(d+2)%4
            r,c=nxt(r,c,d,sp)
        assert out==sorted(t)
    return vis
if __name__=='__main__':
    for b in open(sys.argv[1]).read().split('\n\n')[:int(sys.argv[2])]:
        if not b.strip(): continue
        b=b.strip('\n'); print(b); v=ana(b)
        cells={}
        for (r,c,d,s),(op,o) in v.items(): cells.setdefault((r,c),[]).append(('→↓←↑'[d]+str(s),op,''.join(sorted(o))))
        print('visits',len(v),'cells',len(cells))
        for k in sorted(cells):
            if len(cells[k])>1: print(k,b.split('\n')[k[0]][k[1]],cells[k])
