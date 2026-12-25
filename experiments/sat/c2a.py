# cfg text -> automaton with nop slack J ; checks & drops never-taken edges
import sys,random,itertools
NEED={'방':0,'빠':1,'파':2,'마':1,'바':0,'반':0,'받':0,'다':2,'타':2,'자':2,'차':1,'따':2,'나':2,'라':2,'사':0,'산':0,'삳':0,'상':0,'샇':0,'싸':1,'싼':1,'싿':1,'쌍':1,'쌓':1,'망':1,'맣':1,'밟':0,'밤':0,'발':0,'밦':0,'밝':0,'밣':0,'하':0,'아':0}
JO={'사':0,'산':1,'삳':2,'상':3,'샇':4,'싸':0,'싼':1,'싿':2,'쌍':3,'쌓':4}
def run(P,t,edges,limit=10**7):
    st=[[],[],[],[],[]]; last=0; sel=0; pc=0; rd=-1; out=[]; nl=[]; k=0
    while k<limit:
        k+=1; op,f,r=P[pc]; s=st[sel]
        if len(s)<NEED[op]: edges.add((pc,1)); pc=r; continue
        q=sel==3; pop=(lambda: s.pop(0)) if q else (lambda: s.pop())
        def push(i,v):
            nonlocal last
            st[i].append(v)
            if i==4: last=v
        if op=='방': push(sel,len(t) if rd<0 else t[rd]); rd+=1
        elif op=='빠': 
            if q: s.insert(0,s[0])
            else: push(sel,last if sel==4 else s[-1])
        elif op=='파':
            if q: s[0],s[1]=s[1],s[0]
            else: s[-1],s[-2]=s[-2],s[-1]
        elif op=='마': pop()
        elif op in '바반받밟밤발밦밝밣': push(sel,{'바':0,'반':2,'받':3,'밟':9,'밤':4,'발':5,'밦':6,'밝':7,'밣':8}[op])
        elif op in '다타자따나라':
            y=pop();x=pop(); s.append({'다':lambda:x+y,'타':lambda:x-y,'자':lambda:int(x>=y),'따':lambda:x*y,'나':lambda:x//y,'라':lambda:x%y}[op]())
        elif op=='차':
            if pop()==0: edges.add((pc,1)); pc=r; continue
        elif op in '사산삳상샇': sel=JO[op]
        elif op in '싸싼싿쌍쌓': push(JO[op],pop())
        elif op=='망': out.append(pop())
        elif op=='맣':
            if pop()!=10: return False,k
            nl.append(1)
        elif op=='하':
            return out==sorted(t) and len(nl)>=len(t)-1 and (not s or (s[0] if q else s[-1])%256==0), k
        edges.add((pc,0)); pc=f
    return False,k
def load(txt):
    L=[l.split() for l in txt.strip().split('\n')]; n=int(L[0][0]); return [(a,int(b),int(c)) for a,b,c in L[1:n+1]]
def conv(P,J,out):
    E=set(); random.seed(1); T=[list(p) for n in range(1,6) for p in itertools.permutations([0,-4,3,8,1][:n])]+[random.sample(range(-1000,1001),n) for n in (7,12,25,40)]+[list(range(20)),list(range(20,0,-1))]
    mk=0
    for t in T:
        ok,k=run(P,t,E,20000+len(t)**2*200)
        if not ok: return None
        mk=k
    reach=[0]; 
    for x in reach:
        for w in (0,1):
            if (x,w) in E:
                y=P[x][1+w]
                if y not in reach: reach.append(y)
    ix={x:i for i,x in enumerate(reach)}; n=len(reach); o=[]
    for j in range(J+1):
        for x in reach:
            op,f,r=P[x]; a=(x,0) in E; b=(x,1) in E; tr=[]
            if op=='하': tr.append('하 3 0')
            elif a and b: tr.append(f'{op} 3 2 {ix[f]} {ix[r]}')
            elif a: tr.append(f'{op} 1 1 {ix[f]}')
            else: tr.append(f'{op} 2 1 {ix[r]}')
            if j<J: tr.append(f'아 1 1 {ix[x]+(j+1)*n}')
            o.append(f"{ix[x]+j*n} n{x}.{j} {len(tr)} "+' '.join(tr))
    open(out,'w').write(f"{len(o)}\n"+'\n'.join(o)+'\n'); return n,mk
def blocks(fn):
    cur=None
    for l in open(fn):
        l=l.rstrip('\n')
        if l.startswith('best') or l.startswith('pool'): cur=[]; continue
        if l.startswith('reach') and cur is not None: yield int(l.split()[1]),'\n'.join(cur); cur=None; continue
        if cur is not None: cur.append(l)
if __name__=='__main__':
    J=int(sys.argv[2]); mx=int(sys.argv[3]); pre=sys.argv[4]; k=0
    for fn in sys.argv[1].split(','):
        for r,txt in blocks(fn):
            if r<=mx:
                res=conv(load(txt),J,f'{pre}{k}.txt'); print(fn,r,'->',f'{pre}{k}.txt',res); k+=res is not None
