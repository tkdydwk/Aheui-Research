using static Ops; using System.Numerics;
// 입력이 끝난 뒤 큐만 쓰는 실행을, 큐를 (단어, 반복 수)로 압축해서 정확히 흉내 낸다. 같은 단어를 같은 방식으로 먹는 순환은 한 번에 건너뛴다.
public sealed class Accel {
    readonly Search2 S; public Accel(Search2 s){S=s;}
    public const long LIM=1L<<24; // 값이 이보다 많으면 메모리 초과 (8바이트씩 128MB)
    sealed class Seg { public long[] W; public long N; }
    readonly List<Seg> q=new(); int qh; readonly List<long> F=new(), R=new(); long total; readonly Dictionary<(int,int,long,long,long,int),(long,int)> marks=new(); Seg markSeg;
    static bool Eq(long[] a,long[] b)=> a.AsSpan().SequenceEqual(b);
    static long[] Root(long[] w,out int rep){ int L=w.Length; for(int p=1;p<=L/2;p++){ if(L%p!=0) continue; bool ok=true; for(int i=p;ok&&i<L;i++) ok=w[i]==w[i-p]; if(ok){ rep=L/p; return w[..p]; } } rep=1; return w; }
    void PushSeg(long[] w,long n){ if(n==0||w.Length==0) return; w=Root(w,out int r); n*=r; if(q.Count>qh&&q[^1]!=markSeg&&Eq(q[^1].W,w)) q[^1].N+=n; else q.Add(new Seg{W=w,N=n}); }
    // 날 원소들을 반복 구간으로 묶는다
    void Compress(ReadOnlySpan<long> a){ int i=0,lit=0; while(i<a.Length){ int bp=0,bl=0; for(int p=1;p<=12&&i+2*p<=a.Length;p++){ int j=i+p; while(j<a.Length&&a[j]==a[j-p]) j++; int reps=(j-i)/p; if(reps>=3&&reps*p>bl){ bl=reps*p; bp=p; } if(bl>=64) break; }
            if(bl>=6){ if(i>lit) PushSeg(a[lit..i].ToArray(),1); PushSeg(a.Slice(i,bp).ToArray(),bl/bp); i+=bl; lit=i; } else i++; }
        if(lit<a.Length) PushSeg(a[lit..].ToArray(),1); }
    void Flush(){ if(R.Count==0) return; Compress(System.Runtime.InteropServices.CollectionsMarshal.AsSpan(R)); R.Clear(); }
    // 0: 결론 없음(c 그대로), 1: 메모리 초과, 2: c 를 갈림길 바로 앞까지 옮김, 3: 끝나지 않음
    public int Run(Conf c,int budget){
        if(c.Sel!=Q||c.In<S.Tests[S.CurTest].In.Length) return 0; q.Clear(); qh=0; F.Clear(); R.Clear(); marks.Clear(); markSeg=null; total=c.Hi[Q]-c.Lo[Q]; Compress(c.S[Q].AsSpan(c.Lo[Q],(int)total));
        int cell=c.Cell,mode=c.Mode,src=c.Src; bool moved=false; int done=0;
        while(true){
            if(++done>budget) return 0; if(total>LIM) return 1;
            ulong dom=S.Dom[cell]; if(S.Src0[cell]<0) return 0; int need=0; for(ulong t=dom;t!=0;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); need=Math.Max(need,Search2.Need(o)); }
            if(total<need) goto Decide; // 원소가 모자라는 경우는 보통 실행기에 맡긴다
            while(F.Count<need){
                if(qh==q.Count){ Flush(); marks.Clear(); markSeg=null; }
                var g=q[qh]; if(g!=markSeg){ marks.Clear(); markSeg=g; Flush(); }
                if(g.N>=3&&F.Count<=3){ var key=(cell,mode,F.Count>0?F[^1]:0,F.Count>1?F[^2]:0,F.Count>2?F[^3]:0,F.Count);
                    if(marks.TryGetValue(key,out var m)){ long j=m.Item1-g.N; int ul=R.Count-m.Item2; if(j==0) return 3; // 아무것도 먹지 않고 같은 상태로 돌아왔다
                        long k=(g.N-1)/j; if(k>=1){ var u=R.GetRange(m.Item2,ul).ToArray(); Flush(); PushSeg(u,k); g.N-=k*j; total+=k*(ul-j*g.W.Length); marks.Clear(); if(total>LIM) return 1; } }
                    else marks[key]=(g.N,R.Count); }
                F.InsertRange(0,g.W.Reverse()); if(--g.N==0){ qh++; marks.Clear(); markSeg=null; if(qh>4096){ q.RemoveRange(0,qh); qh=0; } } }
            // 가능한 명령이 모두 같은 일을 하는지
            long a=need>0?F[^1]:0,b=need>1?F[^2]:0; int act=-1; long av=0; bool same=true; int hn=(int)Math.Min(total,1<<30);
            for(ulong t=dom;t!=0&&same;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); int nd=Search2.Need(o); if(S.SkipFresh(o,nd,hn)) continue;
                int x; long v=0; if(o>=MOV) x=o==MOV+Q?(total==1?0:14):40+(o-MOV); else if(o>=SEL){ if(o!=SEL+Q) goto Decide; x=0; } else if(o>=PUSH){ x=4; v=o-PUSH; }
                else switch(o){ case NOP: x=0; break; case RCHR: x=4; v=-1; break; case POP: x=8; break; case BR: x=a!=0?8:9; break; case DUP: x=5; break; case SWAP: x=a==b?0:13; break;
                    case HALT: case RNUM: case PNUM: case PCHR: goto Decide; default: if((o==DIV||o==MOD)&&a==0) goto Decide; x=12; v=Search2.Bin(o,b,a); break; }
                if(act<0){act=x;av=v;} else if(act!=x||av!=v) same=false; }
            if(!same) goto Decide; int fail=0;
            switch(act){ case 0: break; case 4: R.Add(av); total++; break; case 8: case 9: F.RemoveAt(F.Count-1); total--; fail=act==9?1:0; break; case 5: F.Add(a); total++; break; case 13: (F[^1],F[^2])=(F[^2],F[^1]); break;
                case 12: F.RemoveRange(F.Count-2,2); R.Add(av); total--; break; case 14: F.RemoveAt(F.Count-1); R.Add(a); break; default: F.RemoveAt(F.Count-1); total--; moved=true; break; }
            int r=S.Step(ref cell,ref mode,ref src,fail); if(r==1) return 3; if(r==2) return 0;
        }
        Decide: if(moved||total>LIM/4) return 0;
        // 갈림길: 압축을 풀어 c 에 돌려준다
        Flush(); var A=c.S[Q].Length>=total+16?c.S[Q]:new long[total*2+16]; int p=0; for(int i=F.Count-1;i>=0;i--) A[p++]=F[i]; for(int i=qh;i<q.Count;i++) for(long n=0;n<q[i].N;n++) foreach(long v in q[i].W) A[p++]=v;
        c.S[Q]=A; c.Lo[Q]=0; c.Hi[Q]=p; c.Cell=cell; c.Mode=mode; c.Src=src; return 2; }
}
