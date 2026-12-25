import sys,os,random,subprocess,time,glob
sys.path.insert(0,'.')
from c2a import *; import g2a
wid=sys.argv[1]; tend=time.time()+float(sys.argv[2]); rnd=random.Random(int(wid)*7+int(time.time()))
D=f'bd/{wid}'; os.makedirs(D,exist_ok=True)
def cells(s): return sum(map(int,s.split(',')))
def beam(a,s,B,t,n=6,w=1):
    o=subprocess.run(['./beam',a,s,str(cells(s)),str(B),str(t),str(rnd.randrange(10**6)),str(n),str(w)],capture_output=True,text=True).stdout
    return [z.strip('\n') for z in o.split('\n\n') if z.strip()]
arms={} # key -> [P, score]
def add(P):
    k=str(P)
    if k not in arms: arms[k]=[P,0.0,0]
def pool(src,secs,mx,skip):
    open(f'{D}/c.cfg','w').write(f"{len(src)}\n"+'\n'.join(f"{a} {b} {c}" for a,b,c in src)+'\n')
    env=dict(os.environ,POOL=str(mx),PSKIP=str(skip))
    o=subprocess.run(['./mut',f'{D}/c.cfg',str(secs),str(rnd.randrange(10**6)),'1'],capture_output=True,text=True,env=env).stdout
    open(f'{D}/m.txt','w').write(o); return [load(t) for r,t in blocks(f'{D}/m.txt') if r<=mx]
Y=load(open('y.cfg').read()); add(Y); cur=[Y]
best={}
while time.time()<tend:
    src=max(arms.values(),key=lambda a:a[1]+rnd.random()*30)[0]
    c=pool(src,6,len(src),20); rnd.shuffle(c)
    for Q in [src]+c[:10]:
        try: Q=g2a.minimize(Q)
        except Exception: continue
        if not Q: continue
        x=conv(Q,1,f'{D}/a.txt')
        if not x: continue
        add(Q); a=arms[str(Q)]
        q=beam(f'{D}/a.txt','10,10,9',12000,7,rnd.choice([3,6]),1); a[2]+=1; a[1]=max(a[1]*0.9,min(len(q),2000)**0.5)
        if q:
            open(f'bd/s29_{wid}.txt','a').write('\n\n'.join(q[:3])+'\n\n')
            print(time.strftime('%H:%M:%S'),'29c',len(q),'nodes',len(Q),flush=True)
            for s,t in (('9,9,8',40),('14,13',30)):
                r=beam(f'{D}/a.txt',s,40000,t)
                if r:
                    open(f'bd/hit_{wid}.txt','a').write('\n\n'.join(r[:50])+'\n\n'); print('HIT',s,len(r),r[0],sep='\n',flush=True); a[1]+=50
print('done',len(arms))
