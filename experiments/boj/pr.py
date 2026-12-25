import sys
ON=['방','빠','파','마','바','반','받','다','타','자','차','따','나','라','사','산','삳','상','샇','싸','싼','싿','쌍','쌓','망','맣','밟','하','아','밤','발','밦','밝','밣']
for l in sys.stdin:
    a=list(map(int,l.split())); n=a[0]
    for i in range(n):
        o,f,r=a[1+3*i:4+3*i]; print(i,ON[o],'->',f if f>=0 else '-','| fail',r if r>=0 else '-')
    print()
