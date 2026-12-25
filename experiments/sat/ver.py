import sys,random,subprocess,itertools
sys.path.insert(0,'/home/claude/rpaheui')
import os
def run(code,inp,timeout=60):
    p=subprocess.run(['aheui','--no-c','-O2',code] if False else ['aheui',code],input=inp.encode(),capture_output=True,timeout=timeout)
    return p.returncode,p.stdout.decode()
def check(txt):
    os.makedirs('/tmp/v',exist_ok=True); fn='/tmp/v/c.aheui'; open(fn,'w').write(txt)
    tests=[[p for p in q] for n in range(1,5) for q in itertools.permutations([-3,0,7,12][:n])]
    random.seed(5)
    for n in (8,15,30): tests.append(random.sample(range(-1000,1001),n))
    for t in tests:
        try: rc,o=run(fn,f"{len(t)}\n"+"\n".join(map(str,t))+"\n")
        except subprocess.TimeoutExpired: return 'TIMEOUT %r'%t
        if o.rstrip('\n')!='\n'.join(map(str,sorted(t))) or len(o)-len(o.rstrip('\n'))>1 or rc!=0: return 'WRONG %r rc=%d %r'%(t,rc,o[:80])
    return 'OK'
if __name__=='__main__':
    for block in sys.stdin.read().strip().split('\n\n'):
        t=block.strip('\n').replace('·',' '); 
        if any('가'<=c<='힣' for c in t): print(t, len([c for c in t if c!='\n' ]),'chars', t.count('\n'),'newlines', len([c for c in t if '가'<=c<='힣']),'hangul', check(t),flush=True)
