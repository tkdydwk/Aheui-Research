import subprocess,random,time,os,sys
random.seed(11); ts=[]
for i in range(24):
    v=random.sample(range(-1000,1001),1000)
    if i%2==0 and 0 not in v: v[random.randrange(1000)]=0
    if i%2==1 and 0 in v: v.remove(0)
    if os.path.exists(sys.argv[1]+'c'): os.remove(sys.argv[1]+'c')
    t=time.time(); r=subprocess.run(['../rpaheui/rpaheui-c','-O2',sys.argv[1]],input=(str(len(v))+'\n'+''.join(f'{x}\n' for x in v)).encode(),capture_output=True); d=time.time()-t
    ok=r.stdout.decode()==''.join(f'{x}\n' for x in sorted(v)); ts.append((round(d,2),0 in v, v.index(0) if 0 in v else -1, ok))
print(ts)
