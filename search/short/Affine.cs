using static Ops; using System.Numerics;
// 저장 개수가 그대로인 순환에서 값이 회차 k 의 일차식 a+bk (mod 2^64) 로 변하면, 차가 처음 0 을 만나는 회차를 정확히 구해 그 앞까지 건너뛴다.
public sealed class Affine {
    readonly Search2 S; public Affine(Search2 s){S=s;} public const long TLIM=1_000_000_000_000; const int MAXP=3000,MAXN=200;
    readonly List<(long a,long b)>[] V=Enumerable.Range(0,8).Select(_=>new List<(long,long)>()).ToArray(); (long a,long b) last; int cell,mode,src,sel; ulong kmin; Conf C0;
    static ulong Inv(ulong o){ ulong x=o; for(int i=0;i<6;i++) x*=2-o*x; return x; }
    static ulong FirstZero(long a,long b){ if(b==0) return a==0?0:ulong.MaxValue; int s=BitOperations.TrailingZeroCount((ulong)b); if((a&((1L<<s)-1))!=0) return ulong.MaxValue; ulong m=unchecked((ulong)-a)>>s, k=unchecked(m*Inv((ulong)b>>s)); return s==0?k:k&(ulong.MaxValue>>s); }
    // 한 걸음. false: 이 방법으로 다룰 수 없음
    bool Do(){ ulong dom=S.Dom[cell]; if(S.Src0[cell]<0) return false; var v=V[sel]; int n=v.Count; (long,long) A=default,B=default; if(n>0) A=sel==Q?v[0]:v[n-1]; if(n>1) B=sel==Q?v[1]:v[n-2];
        int act=-1; (long,long) av=default; bool atEof=C0.In>=S.Tests[S.CurTest].In.Length;
        for(ulong t=dom;t!=0;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); int nd=Search2.Need(o); if(S.SkipFresh(o,nd,n)) continue; int x; (long,long) y=default; var (a1,a2)=A; var (b1,b2)=B;
            if(nd>n) x=1; else if(o>=MOV) x=o-MOV==sel&&(sel==Q?n==1:sel!=P||last==A)?0:40+o-MOV; else if(o>=SEL) x=o-SEL==sel?0:20+o-SEL; else if(o>=PUSH){ x=4; y=(o-PUSH,0); }
            else switch(o){ case NOP: x=0; break; case RCHR: if(!atEof) return false; x=4; y=(-1,0); break; case POP: x=8; break; case DUP: x=5; break; case SWAP: x=A==B?0:13; break;
                case BR: { ulong z=FirstZero(a1,a2); if(z==0){ if(a2!=0) return false; x=9; } else { x=8; kmin=Math.Min(kmin,z); } break; }
                case ADD: x=12; y=(b1+a1,b2+a2); break; case SUB: x=12; y=(b1-a1,b2-a2); break; case MUL: if(a2!=0&&b2!=0) return false; x=12; y=(b1*a1,a2!=0?b1*a2:b2*a1); break;
                case DIV: case MOD: case CMP: if(a2!=0||b2!=0||(o!=CMP&&a1==0)) return false; x=12; y=(Search2.Bin(o,b1,a1),0); break; default: return false; }
            if(act<0){act=x;av=y;} else if(act!=x||av!=y) return false; }
        if(act<0) return false; int fail=0; void Pop(){ if(sel==Q) v.RemoveAt(0); else v.RemoveAt(v.Count-1); } void Put(int i,(long,long) z){ V[i].Add(z); if(i==P) last=z; }
        switch(act){ case 0: break; case 1: fail=1; break; case 4: Put(sel,av); break; case 8: Pop(); break; case 9: Pop(); fail=1; break; case 5: if(sel==Q) v.Insert(0,A); else v.Add(sel==P?last:A); break;
            case 13: if(sel==Q)(v[0],v[1])=(v[1],v[0]); else (v[n-1],v[n-2])=(v[n-2],v[n-1]); break; case 12: Pop();Pop();Put(sel,av); break; default: if(act>=40){ Pop(); Put(act-40,A); } else sel=act-20; break; }
        int r=S.Step(ref cell,ref mode,ref src,fail); return r==0; }
    int Size(){ int t=0; foreach(var v in V) t+=v.Count; return t; }
    (int,int,int,long) Key(){ long h=0; foreach(var v in V) h=h*257+v.Count; return (cell,mode,sel,h); }
    List<long> Vals(){ var r=new List<long>(); foreach(var v in V) foreach(var x in v) r.Add(x.a); r.Add(last.a); return r; }
    void SetB(List<long> d){ int p=0; foreach(var v in V) for(int i=0;i<v.Count;i++) v[i]=(v[i].a,d[p++]); last=(last.a,d[p]); }
    // 0 결론 없음, 1 시간 초과(1조 걸음 넘음), 2 c 를 앞으로 옮김, 3 끝나지 않음
    // 값의 자리가 여러 번 돌아야 제자리에 오는 경우가 있어, 모양이 m 번째로 되돌아올 때까지를 한 회차로 본다
    public int Run(Conf c){ for(int m=1;m<=12;m++){ int r=Run(c,m); if(r!=0) return r; } return 0; }
    int Run(Conf c,int m){ C0=c; int tot=0; for(int i=0;i<8;i++) tot+=c.Hi[i]-(i==Q?c.Lo[Q]:0); if(tot>MAXN) return 0; for(int i=0;i<8;i++){ V[i].Clear(); for(int j=i==Q?c.Lo[Q]:0;j<c.Hi[i];j++) V[i].Add((c.S[i][j],0)); }
        last=(c.Last,0); cell=c.Cell;mode=c.Mode;src=c.Src;sel=c.Sel; var k0=Key(); int p=0; var v0=Vals(); do{ if(!Do()||++p>MAXP||Size()>MAXN) return 0; }while(!Key().Equals(k0)||--m>0); 
        // 두 번째 회차에서 차이를 재고, 세 번째 회차를 식으로 돌려 확인한다
        var v1=Vals(); int csrc=src; for(int i=0;i<p;i++) if(!Do()) return 0; if(!Key().Equals(k0)) return 0; var v2=Vals(); var d=v2.Zip(v1,(x,y)=>unchecked(x-y)).ToList();
        var save=V.Select(x=>x.Select(y=>y.a).ToArray()).ToArray(); long sl=last.a; int ssrc=src; SetB(d); kmin=ulong.MaxValue; for(int i=0;i<p;i++) if(!Do()) return 0; if(!Key().Equals(k0)) return 0;
        int q=0; for(int i=0;i<8;i++) for(int j=0;j<V[i].Count;j++,q++) if(V[i][j].b!=d[q]||V[i][j].a!=unchecked(v2[q]+d[q])) return 0; if(last.b!=d[q]||last.a!=unchecked(v2[q]+d[q])) return 0;
        if(kmin==ulong.MaxValue) return 3; if(kmin>(ulong)(TLIM/p)) return 1; long K=(long)kmin; c.Big+=(K+2)*p; if(c.Big>TLIM) return 1; if(K<2) return 0;
        for(int i=0;i<8;i++){ for(int j=0;j<save[i].Length;j++){ c.S[i][j]=0; } } q=0; for(int i=0;i<8;i++){ c.Lo[i]=0; c.Hi[i]=save[i].Length; for(int j=0;j<save[i].Length;j++,q++) c.S[i][j]=unchecked(save[i][j]+d[q]*K); } c.Last=unchecked(sl+d[q]*K); c.Src=ssrc; return 2; }
}
