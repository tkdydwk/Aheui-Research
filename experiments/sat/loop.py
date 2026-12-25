# evolve: pool of CFGs -> beam layout at target shapes; solutions -> grid mutation -> new CFGs
import os,random,subprocess,sys,glob,time
from c2a import *
import g2a
wid=sys.argv[1]; tend=time.time()+float(sys.argv[2]); random.seed(int(wid)*101+int(time.time())%1000)
D=f'ev{wid}'; os.makedirs(D,exist_ok=True); os.makedirs('best',exist_ok=True)
SH={29:['10,10,9'],28:['10,9,9'],27:['9,9,9','14,13'],26:['9,9,8','13,13'],25:['9,8,8','13,12','9,9,7'],24:['8,8,8','12,12','9,8,7'],23:['8,8,7','12,11'],22:['8,7,7','11,11'],21:['7,7,7','11,10'],20:['7,7,6','10,10']}
def cfgfile(P,fn):
    open(fn,'w').write(f"{len(P)}\n"+'\n'.join(f"{a} {b} {c}" for a,b,c in P)+'\n')
def size(b): return sum(len(l) for l in b.split('\n'))+b.count('\n')
def pool():
    r={}
    for f in glob.glob('best/*.txt'):
        for b in open(f).read().split('\n\n'):
            b=b.strip('\n')
            if b: r[b]=size(b)
    return r
it=0
while time.time()<tend:
    it+=1; po=pool(); mn=min(po.values()); src=[b for b,s in po.items() if s<=mn+1]; b=random.choice(src)
    open(f'{D}/s.txt','w').write(b+'\n\n')
    # grid mutation to diversify / shrink
    out=subprocess.run(['./gmut',f'{D}/s.txt',str(random.choice([4,10,25])),str(random.randrange(10**6)),str(random.choice([0,1,2,3]))],capture_output=True,text=True).stdout
    bl=['\n'.join(x for x in q.split('\n') if x and not x.startswith('size')) for q in out.split('\n\n') if q.strip()]
    g=bl[-1] if bl else b
    if size(g)<=mn and g not in po: open(f'best/w{wid}.txt','a').write(g+'\n\n')
    if size(g)<mn: print('GMUT',size(g),g,sep='\n',flush=True); mn=size(g)
    P=g2a.minimize(g2a.cfg(g))
    if P is None: continue
    # CFG mutation
    cfgfile(P,f'{D}/c.cfg'); env=dict(os.environ,POOL=str(len(P)),PSKIP='40')
    o=subprocess.run(['./mut',f'{D}/c.cfg',str(random.choice([5,15,40])),str(random.randrange(10**6)),str(random.choice([0,1,2]))],capture_output=True,text=True,env=env).stdout
    open(f'{D}/m.txt','w').write(o); c=[load(t) for r,t in blocks(f'{D}/m.txt')]; 
    m=min([len(P)]+[r for r,t in blocks(f'{D}/m.txt')]); c=[load(t) for r,t in blocks(f'{D}/m.txt') if r<=m+1]; random.shuffle(c); c=[P]+c[-8:]
    for k,Q in enumerate(c):
        # drop dead nodes by re-minimizing
        try: Q=minq=g2a.minimize(Q)
        except Exception: continue
        if Q is None: continue
        x=conv(Q,random.choice([0,1,1,2]),f'{D}/a.txt')
        if not x: continue
        for tgt in (mn-1,mn): # total incl newlines
            cs=[s for n in SH for s in SH[n] if n+s.count(',')==tgt]
            if not cs: continue
            s=random.choice(cs); n=eval(s.replace(',','+'))
            o=subprocess.run(['./beam',f'{D}/a.txt',s,str(n),str(random.choice([3000,8000,20000])),'6',str(random.randrange(10**6)),str(random.choice([3,6,10])),'1'],capture_output=True,text=True).stdout
            q=[z.strip('\n') for z in o.split('\n\n') if z.strip()]
            if q:
                open(f'best/w{wid}.txt','a').write('\n\n'.join(random.sample(q,min(5,len(q))))+'\n\n')
                if tgt<mn: print('BEAM',tgt,s,'nodes',len(Q),q[0],sep='\n',flush=True); mn=tgt
                break
print('iters',it,'best',min(pool().values()))
