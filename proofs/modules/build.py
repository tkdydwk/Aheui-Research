#!/usr/bin/env python3
"""모듈을 import 순서대로 확인한다. 쓰는 법: python3 build.py [-j 동시에돌릴수] [--lean 실행파일] 폴더 [모듈 ...]
표를 만드는 스크립트를 먼저 돌려 폴더에 파일을 만들고, .olean 과 .log 도 폴더에 둔다. 바뀌지 않은 것은 다시 확인하지 않는다.
큰 표는 정의만 있는 파일(`Bits`, `RailFn`, `FlyFn`, `Walk`, `CertFn`, `LayFn`)에만 기댄다. 그래서 증명을 고쳐도 표는 다시 확인하지 않는다.
모듈을 적지 않으면 마지막 정리가 있는 Eight 를 확인한다. 표까지 모두 확인하는 데는 시간이 걸린다 (docs/lower_bound_64bit.md 8절).
메모리는 프로세스 하나에 2-4GB, 큰 것은 8GB 까지 쓴다. 메모리가 모자라 멈춘 것은 -j 1 로 다시 돌리면 된다."""
import argparse, glob, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

ap = argparse.ArgumentParser()
ap.add_argument('-j', type=int, default=2)
ap.add_argument('--lean', default='lean')
ap.add_argument('out')
ap.add_argument('mods', nargs='*', default=['Eight'])
a = ap.parse_args()
here, out = os.path.dirname(os.path.abspath(__file__)), os.path.abspath(a.out)
os.makedirs(out, exist_ok=True)
if set(a.mods) & {'Eight', 'LastTab', 'Seven7', 'Walks', 'Flights'}:
    for g in ('genflights', 'genwalk', 'genrails', 'genwords', 'genwrap', 'genlayouts', 'genlast'):
        subprocess.run([sys.executable, os.path.join(here, g + '.py')] + ([os.path.join(here, 'words')] if g == 'genwords' else []) + [out], check=True, stdout=subprocess.DEVNULL)

files = {os.path.basename(f)[:-5]: f for d in (here, out) for f in glob.glob(d + '/*.lean')}
def deps(n):
    r = []
    for l in open(files[n], encoding='utf8'):
        m = re.match(r'import\s+(.*)', l)
        if m: r += [x for x in m.group(1).split() if x in files]
        elif l.strip(): break
    return r
D, order = {}, []
def visit(n):
    if n in D: return
    D[n] = deps(n)
    for x in D[n]: visit(x)
    order.append(n)
for m in a.mods: visit(m)
olean = lambda n: os.path.join(out, n + '.olean')
mt = lambda p: os.path.getmtime(p) if os.path.exists(p) else 0
stale = set()
for n in order:
    if mt(olean(n)) == 0 or mt(files[n]) > mt(olean(n)) or any(x in stale or mt(olean(x)) > mt(olean(n)) for x in D[n]): stale.add(n)

def run(n):
    t = time.time()
    p = subprocess.run([a.lean, '-o', olean(n), files[n]], env=dict(os.environ, LEAN_PATH=out), cwd=os.path.dirname(files[n]), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    open(os.path.join(out, n + '.log'), 'w', encoding='utf8').write(p.stdout)
    return n, p.returncode, time.time() - t, p.stdout
done, bad, todo, fut = set(order) - stale, set(), [n for n in order if n in stale], {}
print(len(todo), '/', len(order), flush=True)
with ThreadPoolExecutor(a.j) as ex:
    while todo or fut:
        for n in list(todo):
            if any(x in bad for x in D[n]): bad.add(n); todo.remove(n)
            elif all(x in done for x in D[n]) and len(fut) < a.j: todo.remove(n); fut[ex.submit(run, n)] = n
        if not fut: continue
        for f in wait(fut, return_when=FIRST_COMPLETED)[0]:
            n, rc, t, log = f.result(); del fut[f]
            (bad if rc else done).add(n)
            print('실패' if rc else '확인', n, f'{t:.0f}초', flush=True)
            if rc: print(log[:2000], flush=True)
for m in a.mods:
    if m not in bad: print(open(os.path.join(out, m + '.log'), encoding='utf8').read() if os.path.exists(os.path.join(out, m + '.log')) else '')
sys.exit(1 if bad else 0)
