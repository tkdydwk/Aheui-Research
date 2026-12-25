import sys,subprocess,os,random,time
random.seed(4)
progs=[p for p in open(sys.argv[1]).read().split('\n\n') if p.strip()]
R0=random.sample(range(-1000,1001),1000)
if 0 not in R0: R0[100]=0
R1=[x if x else 1001 for x in R0]; R1=[x for x in R1 if x!=1001]
pats={'asc0':list(range(-500,500)),'asc':list(range(1,1001)),'desc0':list(range(500,-500,-1)),'desc':list(range(1000,0,-1)),'rand0':R0,'rand':R1}
for p in progs:
    open('z.aheui','w').write(p.replace('·','ㅇ')); res=[]
    for k,v in pats.items():
        if os.path.exists('z.aheuic'): os.remove('z.aheuic')
        t=time.time()
        try: r=subprocess.run(['../rpaheui/rpaheui-c','-O2','z.aheui'],input=(str(len(v))+'\n'+''.join(f'{x}\n' for x in v)).encode(),capture_output=True,timeout=6); ok=r.returncode==0 and r.stdout.decode('utf8','replace')==''.join(f'{x}\n' for x in sorted(v))
        except subprocess.TimeoutExpired: ok=None
        res.append(f'{k}:{time.time()-t:.2f}'+('' if ok else ('TO' if ok is None else 'BAD')))
    print(p.replace('\n',' / '),' '.join(res),flush=True)
