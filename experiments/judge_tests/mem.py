import subprocess,resource,random,sys
import multiprocessing as mp,time
random.seed(4)
pos=random.sample(range(1,1001),499); neg=random.sample(range(-1000,0),500)
pats={'rand0':None,'randnz':None,'asc':list(range(-500,500)),'desc':list(range(500,-500,-1)),'neg0pos':neg+[0]+pos,'0first':[0]+neg+pos,'0last':neg+pos+[0],'1..1000':list(range(1,1001)),'small':[3,1,2]}
r=random.sample([x for x in range(-1000,1001) if x],1000); pats['randnz']=r; q=r[:]; q[321]=0; pats['rand0']=q
def f(p,v,q):
    inp=(str(len(v))+'\n'+''.join(f'{x}\n' for x in v)).encode(); t=time.time()
    r=subprocess.run(['../rpaheui/rpaheui-c','-O2',p],input=inp,capture_output=True)
    q.put((r.returncode==0 and r.stdout.decode()==''.join(f'{x}\n' for x in sorted(v)),round(time.time()-t,2),resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss//1024))
for p in sys.argv[1:]:
    out=[]
    for k,v in pats.items():
        q=mp.Queue(); m=mp.Process(target=f,args=(p,v,q)); m.start(); g=q.get(); m.join(); out.append(f'{k}:{"ok" if g[0] else "BAD"} {g[1]}s {g[2]}MB')
    print(p,' | '.join(out),flush=True)
