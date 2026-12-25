import sys,subprocess,os,time,random
random.seed(3)
progs=[p for p in open(sys.argv[1]).read().split('\n\n') if p.strip()]
R=random.sample(range(-1000,1001),1000)
pats={'asc':list(range(-500,500)),'desc':list(range(500,-500,-1)),'rand':R,'organ':list(range(0,500))+list(range(-1,-501,-1)),'valley':list(range(500,0,-1))+list(range(-500,0)),'swap':[x for i in range(500) for x in (2*i+1,2*i)]}
mx=int(sys.argv[2]) if len(sys.argv)>2 else 20
for p in progs[:mx]:
    open('q.aheui','w').write(p.replace('·','ㅇ')); res=[]
    for k,v in pats.items():
        if os.path.exists('q.aheuic'): os.remove('q.aheuic')
        t=time.time()
        try: r=subprocess.run(['../rpaheui/rpaheui-c','-O2','q.aheui'],input=(str(len(v))+'\n'+''.join(f'{x}\n' for x in v)).encode(),capture_output=True,timeout=20)
        except subprocess.TimeoutExpired: res.append(f'{k}:TO'); continue
        ok=r.stdout.decode('utf8','replace')==''.join(f'{x}\n' for x in sorted(v)) and r.returncode==0
        res.append(f'{k}:{time.time()-t:.2f}{"" if ok else "BAD"}')
    print(p.replace('\n',' / '),' '.join(res),flush=True)
