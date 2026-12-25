import sys,itertools
def comps(n,r):
    if r==1: yield (n,); return
    for a in range(1,n-r+2):
        for x in comps(n-a,r-1): yield (a,)+x
n=int(sys.argv[1]); rows=[int(x) for x in sys.argv[2].split(',')]
print(';'.join(','.join(map(str,c)) for r in rows for c in comps(n,r)))
