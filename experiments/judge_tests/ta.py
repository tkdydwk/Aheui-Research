import sys,subprocess,os,time
progs=[p for p in open(sys.argv[1]).read().split('\n\n') if p.strip()]
v=list(range(-500,500)); inp=(str(len(v))+'\n'+''.join(f'{x}\n' for x in v)).encode(); exp=''.join(f'{x}\n' for x in v)
cnt=0
for p in progs:
    open('qa.aheui','w').write(p.replace('·','ㅇ'))
    if os.path.exists('qa.aheuic'): os.remove('qa.aheuic')
    t=time.time()
    try: r=subprocess.run(['../rpaheui/rpaheui-c','-O2','qa.aheui'],input=inp,capture_output=True,timeout=0.6)
    except subprocess.TimeoutExpired: continue
    if r.stdout.decode('utf8','replace')==exp and r.returncode==0: print(p.replace('\n',' / '),f'{time.time()-t:.2f}'); cnt+=1
print(cnt,'of',len(progs),'fast on ascending input')
