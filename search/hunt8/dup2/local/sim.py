import random,sys
from collections import Counter,deque
random.seed(1)
def parse(l):
    p=l.strip().split(';'); e0=int(p[0]); cs=[list(map(int,x.split(','))) for x in p[1:7]]
    return e0,[dict(dir=c[0],kind=c[1],fl=c[2:4],en=c[4],nx=c[5:]) for c in cs]
def leave(C,b,e,rev):
    """e 로 b 에 들어와 떠나는 자리, 모르면 None"""
    c=C[b]
    if c['kind']==2:
        v=e%10
        if v>=8 or c['dir']<0: return None
        q=c['fl'][v>>2]
        if q<0: return None
        return b*10+(v^(2 if q==1 else 0)^(2 if rev else 0))
    if c['kind']==0 and c['en']!=e: return None
    v=c['dir']
    return b*10+((9 if rev else 8) if v<0 else (v^2 if rev else v))
def run(C,e,q,reads):
    """e: 지금 가고 있는 자리(들어가는 칸은 nx). q: 종류열. """
    q=deque(q);cf=1;rd=0;L=0;last={};pushlast=None;fr=0
    while True:
        b=C[e//10]['nx'][e%10]
        if b<0:return 'escape-nx',rd,fr
        rev=False
        if b==1:
            rd+=1
            if pushlast==1:return 'adj',rd,fr
            q.append(1);pushlast=1
            if rd>=reads:return 'steady',rd,(''.join(map(str,q)),e)
        elif b==2:
            rev=q[0]==0;cf-=1
            if cf==0:
                if q[0]==1:return 'lost',rd,fr
                q.popleft();cf=1;fr+=1;last={}
        elif b==3:
            if cf>=2:
                cf-=2;q.append(0);pushlast=0
                if cf==0:
                    if q[0]==1:return 'lost',rd,fr
                    q.popleft();cf=1;fr+=1;last={}
            else:
                if len(q)<2:return 'short',rd,fr
                x=q.popleft();y=q.popleft()
                if x and y:return 'merge',rd,fr
                z=x|y
                if z and pushlast==1:return 'adj',rd,fr
                q.append(z);pushlast=z;cf=1;fr+=2;last={}
        elif b>=4:cf+=1
        if not q:return 'empty',rd,fr
        x=leave(C,b,e,rev)
        if x is None:return 'escape',rd,fr
        e=x
        if e in last and last[e]<=cf:return 'trap',rd,fr
        last[e]=cf
def gaps(s):
    s=s.strip('0');return Counter(len(g) for g in s.split('1')[1:-1])
tot=Counter();pat=Counter()
for f in ('raw0.txt','raw1.txt'):
    for n,l in enumerate(open(f)):
        e,C=parse(l);res=Counter();ex=None
        # 순환을 닫은 자리: 마지막 명령은 이미 했으므로 e 로 들어간 칸의 명령부터 다시 한다. 시작 대기열은 여러 가지
        for t in range(400):
            m=random.choice([1,2,3,4]);base=random.choice([[1],[2],[3],[1,2],[1,1,2],[1,2,2],[1,3],[2,3]])
            k=random.randint(5,30);per=random.random()<.7
            q=[0]*random.randint(0,2)
            for i in range(k): q+= [1]+[0]*(base[i%len(base)] if per else random.randint(1,m))
            r=run(C,e,q,1500);res[r[0]]+=1
            if r[0]=='steady':
                g=gaps(r[2][0]);key=tuple(sorted(g));pat[key]+=1;ex=(key,q[:12])
        tot[('S' if res['steady'] else 'none')]+=1
        if n<4 or (res['steady'] and n%6==0):print(f[3],n,dict(res),ex)
print(tot);print(pat.most_common(12))
