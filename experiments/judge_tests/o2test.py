import sys,subprocess,os,random,time
random.seed(2)
B='../rpaheui/rpaheui-c'
progs=[p for p in open(sys.argv[1]).read().split('\n\n') if p.strip()]
cases=[[5],[0],[1,0],[0,1],[2,3,1],[5,2,3,4,1],[-1000,1000,0]]+[random.sample(range(-1000,1001),n) for n in (4,6,9,14)]
def run(path,v,opt,to=5):
    if os.path.exists(path+'c'): os.remove(path+'c')
    try: r=subprocess.run([B,'-'+opt,path],input=(str(len(v))+'\n'+''.join(f'{x}\n' for x in v)).encode(),capture_output=True,timeout=to)
    except subprocess.TimeoutExpired: return False
    return r.returncode==0 and r.stdout.decode('utf8','replace')==''.join(f'{x}\n' for x in sorted(v))
good=0; stat={}
for p in progs:
    open('o2.aheui','w').write(p.replace('·','ㅇ'))
    res=[all(run('o2.aheui',v,o) for v in cases) for o in ('O0','O1','O2')]
    stat[tuple(res)]=stat.get(tuple(res),0)+1
    if all(res):
        good+=1
        ts=[]
        for v in (list(range(-500,500)),list(range(500,-500,-1)),random.sample(range(-1000,1001),1000)):
            t=time.time(); ok=run('o2.aheui',v,'O2',10); ts.append((round(time.time()-t,2),ok))
        print(p.replace('\n',' / '),ts,flush=True)
print(good,'of',len(progs),'pass; (O0,O1,O2) pattern counts:',stat)
