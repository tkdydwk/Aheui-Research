import subprocess,random,os,sys,itertools,time
B='../rpaheui/rpaheui-c'
def run(path,v,opt,tail=True):
    if os.path.exists(path+'c'): os.remove(path+'c')
    s=str(len(v))+'\n'+'\n'.join(map(str,v))+('\n' if tail else '')
    r=subprocess.run([B,'-'+opt,path],input=s.encode(),capture_output=True,timeout=30)
    return r.returncode==0 and r.stdout.decode('utf8','replace')==''.join(f'{x}\n' for x in sorted(v))
random.seed(99); path=sys.argv[1]; n=0; t0=time.time(); worst=0
def chk(v,opt,tail=True):
    global n,worst
    a=time.time(); ok=run(path,v,opt,tail); worst=max(worst,time.time()-a); n+=1
    if not ok: print('FAIL',opt,tail,v[:20]); sys.exit(1)
for k in range(1,6):
    for base in ([-2,-1,0,1,2],[1,2,3,4,5],[0,5,10,-10,256]):
        for p in itertools.permutations(base[:k]): chk(list(p),'O2')
for p in random.sample(list(itertools.permutations([-3,-1,0,2,7,1000])),300): chk(list(p),'O2')
for _ in range(300): chk(random.sample(range(-1000,1001),random.randint(1,40)),'O2',random.random()<.5)
for _ in range(60): chk(random.sample(range(-1000,1001),random.randint(1,200)),random.choice(['O0','O1','O2']))
for _ in range(6): chk(random.sample(range(-1000,1001),1000),'O2')
print(path,'all',n,'runs ok, slowest %.2fs, total %.0fs'%(worst,time.time()-t0))
