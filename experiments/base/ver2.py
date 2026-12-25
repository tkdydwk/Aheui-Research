import sys,random,subprocess,itertools,os
def run(code,a):
    fn=f'/tmp/v_{os.getpid()}.aheui'; open(fn,'w').write(code)
    p=subprocess.run(['aheui',fn],input=(f"{len(a)}\n"+"\n".join(map(str,a))+"\n").encode(),capture_output=True,timeout=120); return p.returncode==0 and p.stdout.decode()=="".join(f"{x}\n" for x in sorted(a))
def check(code,big=True):
    T=[list(p) for n in range(1,5) for p in itertools.permutations([-1000,0,10,7][:n])]
    random.seed(7); T+= [random.sample(range(-1000,1001),n) for n in ((9,30,60) if big else (9,))]
    return all(run(code,t) for t in T)
if __name__=='__main__':
    k=0
    for b in open(sys.argv[1]).read().split('\n\n'):
        L=[l for l in b.split('\n') if l and not l.startswith(('cells','size'))]
        if not L: continue
        t='\n'.join(L).replace('·',' '); n=sum(map(len,L)); print(t); print(n,'chars',len(L)-1,'newlines',sum('가'<=c<='힣' for c in t),'hangul',check(t),flush=True); k+=1
        if k>=int(sys.argv[2]): break
