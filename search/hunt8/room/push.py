# 타 와 상수 0(바)이 있는 8자 배치 가운데, 자유 글자를 하나도 잃지 않고 끝없이 도는 것이 있음을 확인한다.
# 그래서 "글자를 잃으면 틀린다"만으로는 상수가 있는 경우를 끝낼 수 없다. 증명이 아니라 예의 확인이다.
# 값은 (자유 글자 번호, 부호, 상수) 로 들고 다닌다. ㅊ 이 자유 글자를 보면 0 이 아니라고 본다.
# 실행: python3 push.py
from collections import deque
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
def parse(t):
    """실제 글자를 (명령, 모음) 으로 바꾼다. · 은 빈칸"""
    V={0:'R1',2:'R2',4:'L1',6:'L2',8:'U1',12:'U2',13:'D1',17:'D2',18:'fV',19:'flip',20:'fH'}
    O={(6,27):'P',(7,27):'R',(14,0):'B',(16,0):'O',(8,0):'D',(9,21):'S',(18,0):'H',(7,0):'Z'}
    g=[]
    for l in t.split('\n'):
        r=[]
        for ch in l:
            if ch=='·': r.append(None);continue
            x=ord(ch)-0xAC00;r.append((O[(x//588,x%28)],V.get(x//28%21,'pass')))
        g.append(r)
    return g

ROWS=[('싱',3),(' 빠후 투',6),('',1),('',1),('    비',6),('차뭏  빃',6)]
def main():
    text='\n'.join(r.ljust(n).replace(' ','·') for r,n in ROWS);print(text);g=parse(text)
    # 200..999 의 수를 100, 자릿수마다 자유 글자
    inp=[(None,0,ord(c)) for c in '100\n'];nv=0
    for i in range(100):
        for _ in range(3): inp.append((nv,1,0));nv+=1
        inp.append((None,0,10))
    r=c=0;d='D';s=1;st=[];q=deque();sel=0;ip=0;out=0;move=0;t=0;marks=[1000,3000,10000,30000,100000,300000]
    while t<marks[-1]:
        t+=1;ch=g[r][c] if r<len(g) and c<len(g[r]) else None;f=True
        if ch:
            o,v=ch;d,s=turn(v,d,s);S=q if sel else st
            pop=(lambda: S.popleft()) if sel else (lambda: S.pop())
            front=(lambda: S[0]) if sel else (lambda: S[-1])
            if o=='H': print('끝',t);return
            if o=='S': sel=1
            elif o=='R': S.append(inp[ip] if ip<len(inp) else (None,0,-1));ip=min(ip+1,len(inp))
            elif o=='Z': S.append((None,0,0))
            elif not S or (o=='O' and len(S)<2): f=False
            elif o=='D': (S.appendleft if sel else S.append)(front())
            elif o=='O':
                a=pop();b=pop()
                if a==b: x=(None,0,0)
                elif a[0] is not None and b[0] is not None: print('두 글자를 뺐다',t);return
                elif a[0] is None: x=(b[0],b[1],b[2]-a[2])
                else: x=(a[0],-a[1],b[2]-a[2])
                if x[0] is not None: move+=1
                S.append(x)
            else:
                a=pop()
                if o=='B': f=a[0] is not None or a[2]!=0
                if o=='P': out+=1
                if a[0] is not None and a not in S and o=='P': print('글자를 찍었다',t);return
        if not f: d=rev[d]
        r,c=adv(g,r,c,d,s)
        if t in marks:
            live={x[0] for x in q if x[0] is not None};read=sum(1 for x in inp[:ip] if x[0] is not None)
            print(f'{t}걸음: 읽은 글자 {ip}/{len(inp)}, 읽은 자유 글자 {read}, 큐에 남은 자유 글자 {len(live)}, 뒤로 보낸 횟수 {move}, 큐 {len(q)}, 출력 {out}')
main()
