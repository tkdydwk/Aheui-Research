"""사용: python3 shared_letters.py 코드목록.txt     어떤 글자가 두 가지 이상의 역할을 하는지 코드마다 센다"""
import sys, pathlib; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'programs'))
from aheui import *; import random
from collections import Counter
def cells(src):
    """겸용하는 칸: 글자마다 (들어온 방향 -> 나가는 방향)의 가짓수"""
    grid=[[decode(ch) for ch in l] for l in src.rstrip("\n").split("\n")]; seen={}
    rng=random.Random(1); T=[[5],[0],[2,1],[1,2],[3,1,2],[0,-1,1],[4,2,3,1,0]]+[rng.sample(range(-9,10),7) for _ in range(6)]
    for x in T:
        m,r,c,d,s=Machine("".join(f"{v}\n" for v in [len(x),*x]),False),0,0,DOWN,1
        while True:
            cell=grid[r][c] if c<len(grid[r]) else None
            if cell:
                op,vowel,tail=cell; e=turn(vowel,d,s)
                if op not in NOTHING:
                    seen.setdefault((r,c),set()).add(e); d,s=e
                    if op=="ㅎ": break
                    if not m.do(op,tail): d=(-d[0],-d[1])
                else: d,s=e
            r,c=advance(grid,r,c,d,s)
    return {k:len(v) for k,v in seen.items() if len(v)>1}, src.split("\n")
tot=Counter(); progs=0
for p in open(sys.argv[1]).read().strip("\n").split("\n\n"):
    try: S,G=cells(p)
    except Exception as e: continue
    progs+=1; t=[]
    for (r,c),n in S.items():
        o,v,f=decode(G[r][c]); nm=chr(0xAC00+(ord(G[r][c])-0xAC00)//588*588+(f if o in "ㅂㅁㅅㅆ" else 0)); t.append(f"{nm}×{n}")
    tot[" ".join(sorted(t))]+=1
print(progs); 
for k,v in tot.most_common(): print(v,k)
