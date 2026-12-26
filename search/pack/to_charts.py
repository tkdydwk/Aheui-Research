import sys; sys.path.insert(0,str(__import__('pathlib').Path(__file__).resolve().parents[2]/'programs'))
from flowchart import *
T=cases(40); seen=set()
for fn in sys.argv[2:]:
    for p in open(fn).read().split('\n\n'):
        p=p.strip('\n')
        if not p: continue
        try: c=tuple(trim(extract(p),T))
        except Exception as e: continue
        seen.add(c)
with open(sys.argv[1],'w') as f:
    for c in seen: f.write(f"{len(c)} "+" ".join(f"{o} {a} {b}" for o,a,b in c)+"\n")
from collections import Counter; print(len(seen),Counter(len(c) for c in seen))
