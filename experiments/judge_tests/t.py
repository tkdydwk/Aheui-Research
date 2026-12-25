import subprocess,sys,random,time,os
OLD='/home/claude/jit/rpaheui/rpaheui-c'
def run(path,vals,opt,binp=OLD,to=10):
    c=path+'c'
    if os.path.exists(c): os.remove(c)
    inp=(str(len(vals))+'\n'+''.join(f'{v}\n' for v in vals)).encode()
    t=time.time()
    try: p=subprocess.run([binp,'-'+opt,path],input=inp,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=to)
    except subprocess.TimeoutExpired: return None,None,time.time()-t
    return p.stdout.decode('utf-8','replace'),p.returncode,time.time()-t
def check(path,opt,cases,binp=OLD):
    for v in cases:
        o,rc,t=run(path,v,opt,binp)
        exp=''.join(f'{x}\n' for x in sorted(v))
        if o!=exp or rc!=0: return f'FAIL on {v[:8]} N={len(v)} rc={rc} out={(o or "")[:40]!r}'
    return 'ok'
if __name__=='__main__':
    random.seed(1)
    cases=[[5],[0],[-1],[1,0],[0,1],[2,3,1],[5,2,3,4,1],[-1000,1000,0],[7,-9],[10,20,3]]
    for n in range(2,9):
        for _ in range(4): cases.append(random.sample(range(-1000,1001),n))
    for opt in ['O0','O1','O2']:
        print(opt,check(sys.argv[1],opt,cases))
    for name,v in [('rand',random.sample(range(-1000,1001),1000)),('desc',list(range(1000,0,-1))),('asc',list(range(-500,500)))]:
        o,rc,t=run(sys.argv[1],v,'O2',to=30); print(name,'ok' if o==''.join(f'{x}\n' for x in sorted(v)) else 'BAD',rc,f'{t:.2f}s')
