import sys
CH=[('DUP',1,2),('RD',3,-1),('SN',4,-1),('MA',5,6),('CMP',7,8),('BR',9,3),('SA',10,-1),('SUB',0,5),('DUP',11,12),('DUP',13,14),('MH',15,-1),('MN',2,-1),('RD',9,-1),('MN',15,-1),('SA',9,-1),('SWP',8,18),('P5',17,-1),('ADD',19,16),('PRN',17,20),('PRC',21,-1),('HLT',-1,-1),('SH',22,-1),('MA',21,7)]
NEED={'DUP':1,'SUB':2,'CMP':2,'BR':1,'MA':1,'MN':1,'MH':1,'SWP':2,'ADD':2,'PRN':1,'PRC':1}
def run(vals,trace=False):
    st={'A':[],'N':[],'H':[]}; sel='A'; pc=0; inp=[len(vals)]+vals; ip=0; out=[]; selfm={}
    steps=0
    while True:
        op,t,f=CH[pc]; s=st[sel]; steps+=1
        if len(s)<NEED.get(op,0): pc=f; continue
        if op=='DUP': s.append(s[-1])
        elif op=='RD': s.append(inp[ip]); ip+=1
        elif op in('SA','SN','SH'): sel={'SA':'A','SN':'N','SH':'H'}[op]
        elif op in('MA','MN','MH'):
            d={'MA':'A','MN':'N','MH':'H'}[op]
            if d==sel: selfm[pc]=selfm.get(pc,0)+1
            st[d].append(s.pop())
        elif op=='CMP': b=s.pop();a=s.pop();s.append(1 if a>=b else 0)
        elif op=='SUB': b=s.pop();a=s.pop();s.append(a-b)
        elif op=='ADD': b=s.pop();a=s.pop();s.append(a+b)
        elif op=='BR':
            if s.pop()==0: pc=f; continue
        elif op=='SWP': s[-1],s[-2]=s[-2],s[-1]
        elif op=='P5': s.append(5)
        elif op=='PRN': out.append(str(s.pop()))
        elif op=='PRC': out.append(chr(s.pop()))
        elif op=='HLT': return ''.join(out),selfm,steps
        pc=t
print(run([5,2,3,4,1])); print(run([1])); print(run([3,-2]))
