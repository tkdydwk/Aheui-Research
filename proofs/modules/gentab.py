# grid + flow chart -> table of control states for Lean
import sys
def load_chart(line):
    a=list(map(int,line.split())); n=a[0]
    return [(a[1+3*i],a[2+3*i],a[3+3*i]) for i in range(n)]
def states(grid,chart):
    G=grid.split('\n'); H=len(G); mc=max(map(len,G))
    DX={0:('R',1),2:('R',2),4:('L',1),6:('L',2),8:('U',1),12:('U',2),13:('D',1),17:('D',2)}
    rev={'R':'L','L':'R','U':'D','D':'U'}
    def adv(r,c,d,s):
        if d=='D':
            r+=s
            if r>H-1:
                r=0
                while c>=len(G[r]): r+=1
        elif d=='R':
            c+=s
            if c>mc: c=0
        elif d=='U':
            r-=s
            if r<0:
                r=H-1
                while c>=len(G[r]): r-=1
        else:
            c-=s
            if c<0:
                c=mc
                while c>=len(G[r]): c-=1
        return r,c
    def turn(ch,d,s):
        v=(ord(ch)-0xAC00)//28%21
        if v in DX: return DX[v]
        if v==18: return (rev[d],s) if d in 'UD' else (d,s)
        if v==20: return (rev[d],s) if d in 'LR' else (d,s)
        if v==19: return rev[d],s
        return d,s
    def nop(r,c):
        if c>=len(G[r]): return True
        ch=G[r][c]
        return not ('가'<=ch<='힣') or (ord(ch)-0xAC00)//588 in (0,1,11,13,15)
    def nxt(k,f):
        r,c,d,s=k
        if c<len(G[r]) and '가'<=G[r][c]<='힣': d,s=turn(G[r][c],d,s)
        if not f: d=rev[d]
        r,c=adv(r,c,d,s); return (r,c,d,s)
    def land(k):
        n=0
        while nop(k[0],k[1]):
            k=nxt(k,True); n+=1; assert n<50
        return k
    st={land((0,0,'D',1)):0}; q=list(st)
    while q:
        k=q.pop(0); p=st[k]; o,f,r=chart[p]
        for flag,t in ((True,f),(False,r)):
            if t<0: continue
            k2=land(nxt(k,flag))
            if k2 in st: assert st[k2]==t,(k2,st[k2],t)
            else: st[k2]=t; q.append(k2)
    return st
if __name__=='__main__':
    grid=open(sys.argv[1]).read().strip('\n'); chart=load_chart(open(sys.argv[2]).read())
    st=states(grid,chart); D={'R':'.right','L':'.left','U':'.up','D':'.down'}
    print(len(st),'states')
    print(',\n   '.join(f'(⟨{r}, {c}, {D[d]}, {s}⟩, m{p})' for (r,c,d,s),p in sorted(st.items(),key=lambda x:x[1])))
