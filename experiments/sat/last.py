import sys,os,random,subprocess,time
sys.path.insert(0,'.')
from c2a import *; import g2a
wid=sys.argv[1]; tend=time.time()+float(sys.argv[2]); rnd=random.Random(int(wid)*77+int(time.time())); D=f'bd/L{wid}'; os.makedirs(D,exist_ok=True)
cells=lambda s:sum(map(int,s.split(',')))
def beam(a,s,B,t,n,w=1):
    o=subprocess.run(['./beam',a,s,str(cells(s)),str(B),str(t),str(rnd.randrange(10**6)),str(n),str(w)],capture_output=True,text=True).stdout
    return [z.strip('\n') for z in o.split('\n\n') if z.strip()]
env=dict(os.environ,POOL='23',PSKIP='60')
o=subprocess.run(['./mut','y.cfg','40',str(rnd.randrange(10**6)),'1'],capture_output=True,text=True,env=env).stdout
open(f'{D}/m.txt','w').write(o); L=[load(t) for r,t in blocks(f'{D}/m.txt') if r<=23]; rnd.shuffle(L); print('pool',len(L),flush=True); seen=set(); res=[]
for P in L:
    if time.time()>tend: break
    try: Q=g2a.minimize(P)
    except Exception: continue
    if not Q or str(Q) in seen: continue
    seen.add(str(Q)); a=f'{D}/a{len(seen)}.txt'
    if not conv(Q,0,a): continue
    q=beam(a,'9,9,9',20000,6,4)
    if q:
        print(len(q),a,flush=True)
        for s in ('8,9,8','9,9,8','8,8,8'):
            r=beam(a,s,100000,30,4)
            if r:
                open(f'bd/last_{wid}.txt','a').write('\n\n'.join(r[:200])+'\n\n'); print('HIT',s,len(r),r[0],sep='\n',flush=True)
                open(f'{D}/g.txt','w').write('\n\n'.join(r[:200])+'\n\n')
                g=subprocess.run(['./gmut',f'{D}/g.txt','40',str(rnd.randrange(10**6)),'2','13'],capture_output=True,text=True).stdout.strip().split('\n\n')[-1]; print('GM',g,flush=True); open(f'bd/lastg_{wid}.txt','a').write(g+'\n\n')
print('done',len(seen))
