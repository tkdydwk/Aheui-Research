"""정렬 알고리즘을 부품으로 조합해 처음 흐름도를 만든다: 읽기 3가지 x 고르기 3가지 x 줄바꿈 만드는 곳 3가지 x 셋째 저장 공간 3가지
사용: python3 make_designs.py [폴더]. 시험을 통과한 것만 적는다. 이름은 k + 읽기(c 개수를 ㄴ에, h 개수를 같은 스택에, p 개수를 셋째에) + 고르기(m 작은 수를 셋째에, l 큰 수를 셋째에, r 두 번 견주기) + 줄바꿈(a 기본, s ㄴ, p 셋째) + 셋째(d ㄷ, h ㅎ, q ㅇ)
"""
import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'programs'))
OUT=Path(sys.argv[1] if len(sys.argv)>1 else '.')
from flowchart import *
def asm(text):
    """label: ops... ; op!L = on failure go to L ; >L = then go to L"""
    toks=[]; labels={}
    for t in text.split():
        if t.endswith(':'): labels[t[:-1]]=len([x for x in toks if not x.startswith('>')])
        else: toks.append(t)
    out=[]; i=0
    for t in toks:
        if t.startswith('>'): out[-1][1]=t[1:]; continue
        op,_,f=t.partition('!'); out.append([op,None,f or None])
    ch=[]
    for k,(op,y,n) in enumerate(out):
        ch.append((op,-1 if op=='하' else labels[y] if y else k+1, labels[n] if n else -1))
    return ch
T=cases(60)
READ={'c':"산 방 L: 빠 차!M 빠 빠 자 타 방 싸 >L M: 마",'h':"방 L: 빠 차!M 빠 빠 자 타 방 파 >L M: 마",'p':"{sP} 방 L: 빠 차!M 빠 빠 자 타 방 싸 >L M: 마"}
CMP="빠 싼 파 빠 싼 산 자"
SEL={'m':"N: 사 {mP}!PR {sP} K: 파!N %s 차!NN >N NN: {sP} 파 >N PR: {sP} 망!H {nl} Z: 싸!N >Z H: 하"%CMP,
 'l':"N: 사 K: 파!P %s 차!NN 사 파 {mP} >K NN: 사 {mP} >K P: 망!H {nl} Z: 싸!N >Z H: 하"%CMP,
 'r':"N: 사 {mP}!PR X: {sP} Y: 파!N 빠 싼 산 자!X 차!NN >N NN: {sP} 파 >N PR: {sP} 망!H {nl} Z: 싸!N >Z H: 하"}
NL={'a':"사 발 발 다 맣 {sP}",'s':"산 발 발 다 맣 {sP}",'p':"{sP} 발 발 다 맣"}
P3={'d':('삳','싿'),'h':('샇','쌓'),'q':('상','쌍')}
n=0; names=[]
for (r,R),(s,S),(l,N),(p,(sP,mP)) in itertools.product(READ.items(),SEL.items(),NL.items(),P3.items()):
    if p=='h' and ('빠' in S and s!='l'): pass
    t=(R+' '+S.replace('{nl}',N)).replace('{sP}',sP).replace('{mP}',mP)
    try: c=asm(t); ok=solves(c,T)
    except Exception as e: ok=False
    if ok: k=f'k{r}{s}{l}{p}'; names.append(k); open(OUT/f'{k}.chart','w').write("".join(f"{o} {'-' if y<0 else y} {'-' if n<0 else n}\n" for o,y,n in c))
print(len(names),' '.join(names))
