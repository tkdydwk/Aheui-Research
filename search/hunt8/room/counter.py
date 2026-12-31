# no_room 의 조건(Room)이 깨지는 8자 배치를 정확한 움직임으로 확인한다. 증명이 아니라 반례의 확인이다.
#   1) 상 을 지난 뒤 빈 큐에서 밯 까지 정말 가는가  2) 값 하나씩 다루며 도는 바퀴에서 느는 양의 합이 양수인가  3) 실제로 돌리면 큐가 자라는가
# 실행: python3 counter.py
import random,sys
from collections import deque
# 글자: (op, v) v: 'L1','R2','U1',... 'pass','flip','fV','fH'
def turn(v,d,s):
    if v[0] in 'LRUD' and v[1:].isdigit(): return v[0],int(v[1])
    rev={'L':'R','R':'L','U':'D','D':'U'}
    if v=='flip' or (v=='fV' and d in 'UD') or (v=='fH' and d in 'LR'): return rev[d],s
    return d,s
def adv(g,r,c,d,s):
    mc=max(map(len,g))
    if d=='R': return r,(0 if mc<c+s else c+s)
    if d=='L': return r,(len(g[r])-1 if c<s else c-s)
    if d=='D': return ((next((i for i in range(len(g)) if c<len(g[i])),len(g)) if len(g)<=r+s else r+s),c)
    return ((len(g)-1-next((i for i,l in enumerate(reversed(g)) if c<len(l)),0)) if r<s else r-s,c)
rev={'L':'R','R':'L','U':'D','D':'U'}
def run(g,inp,cap=200000,trace=False):
    """inp: 글자 목록. 값은 (수, 의존집합) 으로 자유 글자를 추적하지 않고 실제 수만 쓴다"""
    r=c=0;d='D';s=1;st=[];q=deque();sel=0;out=[];ip=0;hist=[]
    for t in range(cap):
        ch=g[r][c] if r<len(g) and c<len(g[r]) else None
        f=True
        if ch:
            o,v=ch;d,s=turn(v,d,s)
            S=q if sel else st
            pop=(lambda: S.popleft()) if sel else (lambda: S.pop())
            if trace: hist.append(o)
            if o=='H': return out,t,'halt',len(q),ip
            if o=='S': sel=1
            elif o=='R':
                x=inp[ip] if ip<len(inp) else -1; ip+=ip<len(inp); (q if sel else st).append(x)
            elif o=='X': pass
            elif o=='D':
                if not S: f=False
                elif sel: S.appendleft(S[0])
                else: S.append(S[-1])
            elif o=='O':
                if len(S)<2: f=False
                else: a=pop();b=pop();S.append(b-a)
            else:
                if not S: f=False
                else:
                    a=pop()
                    if o=='P': out.append(a)
                    if o=='B': f=a!=0
        if not f: d=rev[d]
        r,c=adv(g,r,c,d,s)
        if trace and t%(cap//20)==0: print(t,len(q),ip,out,list(q)[:12])
    return out,cap,'cap',len(q),ip
def step(g,k,f):
    r,c,d,s=k;ch=g[r][c] if r<len(g) and c<len(g[r]) else None
    if ch: d,s=turn(ch[1],d,s)
    if not f: d=rev[d]
    r2,c2=adv(g,r,c,d,s);return (r2,c2,d,s)
def op(g,k):
    r,c=k[:2];ch=g[r][c] if r<len(g) and c<len(g[r]) else None
    return ch[0] if ch else '.'
def slots(g,z,cl):
    """z 에서 값 하나(종류 cl)를 다룬다: (느는 양, 읽은 수, 낱말, 다음 자리, 끝난 꼴) 또는 None"""
    k=z;j=0;m=0;R=0;w='';seen=set()
    while True:
        o=op(g,k)
        if (k,j) in seen: return None
        seen.add((k,j))
        if o!='.': w+=o
        if o in 'HP': return None
        if o in '.S': k=step(g,k,True)
        elif o=='R': R+=1;k=step(g,k,True)
        elif o=='D': j+=1;k=step(g,k,True)
        elif o=='O':
            n=step(g,k,True)
            if j>=2: j-=2;m+=1;k=n
            else: return (m-1+j,R,w,n,'o%d'%j)
        else:
            n=step(g,k,cl if o=='B' else True)
            if j: j-=1;k=n
            else: return (m-1,R,w,n,'p')
        if len(w)>300: return None
def analyse(g):
    # 실제 처음: 상 을 지난 뒤 빈 큐에서 밯 까지
    k=(0,0,'D',1);sel=False;read=False;n=0;tr=''
    while n<500:
        o=op(g,k);n+=1
        if o!='.':tr+=o
        if o=='S': sel=True
        if o=='R' and sel: break
        k=step(g,k,o in '.SRH')
    if n>=500: print('막힘',tr[:30]);return
    z0=step(g,k,True);print('시작점에서 빈 큐의 밯 까지:',tr)
    # 큐에 값이 있을 때 갈 수 있는 자리(값 하나를 새로 다루기 시작하는 자리)
    st=[z0];E={}
    while st:
        z=st.pop()
        if z in E: continue
        E[z]=[]
        for cl in (False,True):
            t=slots(g,z,cl)
            if t: E[z].append((cl,)+t);st.append(t[3])
    # 가장 무거운 바퀴 (느는 양 합 > 0)
    N=list(E)
    best=None
    for s0 in N:
        d={s0:(0,[])}
        for it in range(len(N)+2):
            nd={}
            for z,(v,p) in d.items():
                for (cl,m,R,w,y,e) in E[z]:
                    q=(v+m,p+[(int(cl),w,m,R,e)])
                    if y not in nd or nd[y][0]<q[0]: nd[y]=q
            d=nd
            if s0 in d and d[s0][0]>0 and (best is None or len(d[s0][1])<len(best[1])): best=d[s0]
    here=[(z,t) for z in N for t in E[z] if t[5]=='o0']
    print('느는 바퀴 (느는 양의 합, [값의 종류, 낱말, 느는 양, 읽은 수, 끝]):',best)
CODE='뫃\n벟쳐태빼·빼생\n·허'
def parse(t):
    """실제 글자를 (명령, 모음) 으로 바꾼다. · 은 빈칸"""
    V={0:'R1',2:'R2',4:'L1',6:'L2',8:'U1',12:'U2',13:'D1',17:'D2',18:'fV',19:'flip',20:'fH'}
    O={(6,27):'P',(7,27):'R',(14,0):'B',(16,0):'O',(8,0):'D',(9,21):'S',(18,0):'H'}
    g=[]
    for l in t.split('\n'):
        r=[]
        for ch in l:
            if ch=='·': r.append(None);continue
            x=ord(ch)-0xAC00;r.append((O[(x//588,x%28)],V.get(x//28%21,'pass')))
        g.append(r)
    return g
if __name__=='__main__':
    import random
    g=parse(CODE);print(CODE)
    analyse(g)
    random.seed(2)
    xs=[random.randint(200,999) for _ in range(100)]
    inp=[ord(ch) for ch in '100\n'+''.join(f'{x}\n' for x in xs)]
    for cap in (1000,3000,6000,12000):
        o,t,k,n,ip=run(g,inp,cap)
        print(f'{cap}걸음: 큐 {n}, 읽은 글자 {ip}/{len(inp)}, 출력 {o}')
