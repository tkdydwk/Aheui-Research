using static Ops; using System.Numerics;
// 추상 해석: 지금 상태에서 갈 수 있는 추상 상태를 모두 모은다. 아직 안 정해진 칸, 동작이 갈리는 칸, ㅎ, 옳은 출력에 닿지 않으면 이 코드는 끝나지 못한다.
// 저장 공간 = 앞쪽 몇 개(정확한 값 또는 T) + 나머지(값의 집합 M, 개수의 아래쪽 한계 c)
public sealed class Decider {
    readonly Search2 S; public Decider(Search2 s){S=s;}
    const long T=long.MinValue+12345; const int CMAX=5; static readonly bool Dbg=false;
    sealed class Ab { public long[] Pre; public long[] M; public int C, Ph, En; }  // M 정렬된 집합
    sealed class St { public int Cell,Mode,Sel,In,Out; public long Last; public Ab[] A=new Ab[8]; }
    int K, Cap; readonly Queue<St> todo=new(); readonly HashSet<(ulong,ulong)> seen=new(); bool giveUp; readonly Dictionary<(int,int),bool> dummy=new();
    static (ulong,ulong) Key(St s){ ulong x=0x9E3779B97F4A7C15UL,y=0xC2B2AE3D27D4EB4FUL; void H(long v){ x=(x^(ulong)v)*0xff51afd7ed558ccdUL; x^=x>>32; y=(y+(ulong)v)*0x9FB21C651E98DF25UL; y^=y>>29; }
        H(s.Cell|s.Mode+1<<8|s.Sel<<16); H((long)s.In<<32|(uint)s.Out); H(s.Last); for(int i=0;i<8;i++){ var a=s.A[i]; if(a.Pre.Length==0&&a.M.Length==0) continue; H(1000+i); H(a.Pre.Length); foreach(var v in a.Pre) H(v); H(a.C); H(a.Ph*64+a.En); H(a.M.Length); foreach(var v in a.M) H(v); } return (x,y); }
    static readonly Ab Empty=new Ab{Pre=Array.Empty<long>(),M=Array.Empty<long>()};
    bool narrow; long W(long v)=> v==T||(narrow&&(v>255||v<-64))?T:v;
    static long[] AddM(long[] m,long v){ if(m.Length>0&&m[0]==T) return m; if(v==T||m.Length>=8&&Array.IndexOf(m,v)<0) return new[]{T}; int i=Array.BinarySearch(m,v); if(i>=0) return m; i=~i; var r=new long[m.Length+1]; Array.Copy(m,r,i); r[i]=v; Array.Copy(m,i,r,i+1,m.Length-i); return r; }
    bool per;
    static int Mod(int a,int k){ a%=k; return a<0?a+k:a; }
    Ab PerBack(Ab a,long v){ if(a.M.Length==0){ if(a.Pre.Length<K){ var p=new long[a.Pre.Length+1]; a.Pre.CopyTo(p,0); p[^1]=v; return new Ab{Pre=p,M=a.M}; } giveUp=true; return a; }
        if(a.M[a.En]!=v){ giveUp=true; return a; } return new Ab{Pre=a.Pre,M=a.M,C=Math.Min(PC,a.C+1),Ph=a.Ph,En=(a.En+1)%a.M.Length}; }
    Ab PerFront(Ab a,long v){ var p=new long[a.Pre.Length+1]; a.Pre.CopyTo(p,1); p[0]=v; if(p.Length<=K) return new Ab{Pre=p,M=a.M,C=a.C,Ph=a.Ph,En=a.En}; if(a.M.Length==0){giveUp=true;return a;} int q=Mod(a.Ph-1,a.M.Length); if(a.M[q]!=p[^1]){giveUp=true;return a;}
        return new Ab{Pre=p[..^1],M=a.M,C=Math.Min(PC,a.C+1),Ph=q,En=a.En}; }
    const int PC=40;
    // 주기형에서 C 는 '실제 개수 ≥ C' 이고 실제 개수 ≡ En-Ph (mod |w|)
    IEnumerable<(Ab,bool)> PerExpose(Ab a,int n){ while(true){ if(a.Pre.Length>=n){ yield return (a,true); yield break; } if(a.M.Length==0){ yield return (a,false); yield break; }
        if(a.C==0&&a.Ph==a.En) yield return (new Ab{Pre=a.Pre,M=Array.Empty<long>()},false);
        var p=new long[a.Pre.Length+1]; a.Pre.CopyTo(p,0); p[^1]=a.M[a.Ph]; a=new Ab{Pre=p,M=a.M,C=Math.Max(0,a.C-1),Ph=(a.Ph+1)%a.M.Length,En=a.En}; } }
    Ab PerFrom(Conf c,int i,int k){ int lo=i==Q?c.Lo[Q]:0,n=c.Hi[i]-lo; if(n==0) return Empty; long At(int j)=> i==Q?c.S[i][lo+j]:c.S[i][c.Hi[i]-1-j]; int p=Math.Min(n,k); var pre=new long[p]; for(int j=0;j<p;j++) pre[j]=At(j); int m=n-p; if(m==0) return new Ab{Pre=pre,M=Empty.M};
        for(int w=1;w<=12;w++){ bool ok=true; for(int j=0;ok&&j+w<m;j++) ok=At(p+j)==At(p+j+w); if(!ok) continue; if(m<w) break; var M=new long[w]; for(int j=0;j<w;j++) M[j]=At(p+j); return new Ab{Pre=pre,M=M,C=Math.Min(PC,m),Ph=0,En=m%w}; }
        giveUp=true; return Empty; }
    Ab PushBack(Ab a,long v){ if(per) return PerBack(a,v); // 큐의 뒤
        if(a.M.Length==0&&a.Pre.Length<K){ var p=new long[a.Pre.Length+1]; a.Pre.CopyTo(p,0); p[^1]=v; return new Ab{Pre=p,M=a.M,C=0}; } return new Ab{Pre=a.Pre,M=AddM(a.M,v),C=Math.Min(CMAX,a.C+1)}; }
    Ab PushFront(Ab a,long v){ if(per) return PerFront(a,v); var p=new long[a.Pre.Length+1]; a.Pre.CopyTo(p,1); p[0]=v; if(p.Length<=K) return new Ab{Pre=p,M=a.M,C=a.C}; long z=p[^1]; return new Ab{Pre=p[..^1],M=AddM(a.M,z),C=Math.Min(CMAX,a.C+1)}; }
    Ab PushTo(int i,Ab a,long v)=> i==Q?PushBack(a,v):PushFront(a,v);
    // 앞쪽에 원소 n 개를 정확히 드러낸다. 결과: (앞, n개 있음?)
    IEnumerable<(Ab,bool)> Expose(Ab a,int n){ if(per){ foreach(var x in PerExpose(a,n)) yield return x; yield break; } if(a.Pre.Length>=n){ yield return (a,true); yield break; } if(a.M.Length==0){ yield return (a,false); yield break; }
        if(a.C==0) yield return (new Ab{Pre=a.Pre,M=Array.Empty<long>(),C=0},false);
        foreach(long v in a.M){ var p=new long[a.Pre.Length+1]; a.Pre.CopyTo(p,0); p[^1]=v; foreach(var x in Expose(new Ab{Pre=p,M=a.M,C=Math.Max(0,a.C-1)},n)) yield return x; } }
    void Add(St s){ if(seen.Count>Cap){giveUp=true;return;} if(seen.Add(Key(s))) todo.Enqueue(s); }
    static St Copy(St s){ var r=new St{Cell=s.Cell,Mode=s.Mode,Sel=s.Sel,In=s.In,Out=s.Out,Last=s.Last}; s.A.CopyTo(r.A,0); return r; }
    static Ab Drop(Ab a,int n)=> new Ab{Pre=a.Pre[n..],M=a.M,C=a.C,Ph=a.Ph,En=a.En};
    // 나간다: 다음 칸이 정해져 있어야 한다
    void Leave(St s,int fail){ int cell=s.Cell,mode=s.Mode,src=0; int r=S.Step(ref cell,ref mode,ref src,fail); if(r==1) return; if(r==2){giveUp=true;return;} s.Cell=cell; s.Mode=mode; Add(s); }
    static int Need(int o)=> o>=MOV?1: o>=PUSH?0: o>=ADD&&o<=CMP||o==SWAP?2: o>=BR&&o<=PCHR||o==DUP?1:0;
    Ab From(Conf c,int i,int k){ int lo=i==Q?c.Lo[Q]:0,n=c.Hi[i]-lo; if(n==0) return Empty; int p=Math.Min(n,k); var pre=new long[p]; for(int j=0;j<p;j++) pre[j]=W(i==Q?c.S[i][lo+j]:c.S[i][c.Hi[i]-1-j]);
        var hs=new long[0]; for(int j=p;j<n;j++) hs=AddM(hs,W(i==Q?c.S[i][lo+j]:c.S[i][c.Hi[i]-1-j])); return new Ab{Pre=pre,M=hs,C=Math.Min(CMAX,n-p)}; }
    public static readonly long[] VT=new long[16],VN=new long[16],VS=new long[16];
    bool R(int id,Conf c,int k,int cap,bool nar,bool pr=false){ long t=System.Diagnostics.Stopwatch.GetTimestamp(); bool r=Run(c,k,cap,nar,pr); Interlocked.Add(ref VT[id],System.Diagnostics.Stopwatch.GetTimestamp()-t); Interlocked.Increment(ref VN[id]); if(r) Interlocked.Increment(ref VS[id]); return r; }
    public bool NeverHalts(Conf c,int level){
        if(level<=1) return R(0,c,2,60,false)||R(1,c,2,200,false,true)||R(2,c,2,100,true); if(level==2) return R(3,c,3,400,false)||R(6,c,4,1200,true); return false; }
    bool Run(Conf c,int k,int cap,bool nar,bool pr=false){
        per=pr; K=k; Cap=cap; narrow=nar; todo.Clear(); seen.Clear(); giveUp=false; var test=S.Tests[S.CurTest];
        var s0=new St{Cell=c.Cell,Mode=c.Mode,Sel=c.Sel,In=c.In,Out=c.Out,Last=W(c.Last)}; for(int i=0;i<8;i++) s0.A[i]=per?PerFrom(c,i,K):From(c,i,K); if(giveUp) return false; Add(s0);
        while(todo.Count>0&&!giveUp){ var s=todo.Dequeue(); ulong dom0=S.Dom[s.Cell]; bool single=(dom0&(dom0-1))==0; int sel=s.Sel;
          for(ulong left=dom0;left!=0&&!giveUp;left&=left-1){ int o=BitOperations.TrailingZeroCount(left); // 남은 명령을 모두 따라간다
            if(!single&&o>=SEL&&(o&7)<MAXST&&(o&7)>S.NStack&&(o<MOV||s.A[sel].Pre.Length>0||s.A[sel].M.Length>0)){ if(o<MOV||s.A[sel].Pre.Length>0) continue; }
            if(o==HALT) return false;

            if(o==NOP){ Leave(Copy(s),0); continue; }
            if(o>=SEL&&o<MOV){ var n=Copy(s); n.Sel=o-SEL; Leave(n,0); continue; }
            if(o>=PUSH&&o<SEL||o==RCHR||o==RNUM){ var n=Copy(s); long v; if(o>=PUSH) v=o-PUSH; else if(o==RCHR){ if(n.In<test.In.Length) v=W(test.In[n.In++]); else v=-1; } else { var I=test.In; int p=n.In; bool neg=p<I.Length&&I[p]=='-'; if(neg)p++; int q=p; long x=0; while(p<I.Length&&I[p]>='0'&&I[p]<='9') x=x*10+I[p++]-'0'; if(p==q) continue; if(p<I.Length&&(I[p]==' '||I[p]=='\t'||I[p]=='\n')) p++; n.In=p; v=W(neg?-x:x); }
                n.A[sel]=PushTo(sel,n.A[sel],v); if(sel==P) n.Last=v; Leave(n,0); continue; }
            int need=Need(o);
            foreach(var (a,ok) in Expose(s.A[sel],need)){ if(giveUp) break; var n=Copy(s); n.A[sel]=a; if(!ok){ Leave(n,1); continue; }
                long t1=a.Pre[0];
                switch(o){
                    case BR: n.A[sel]=Drop(a,1); if(t1==T){ var n2=Copy(n); Leave(n,0); Leave(n2,1); } else Leave(n,t1==0?1:0); break;
                    case POP: n.A[sel]=Drop(a,1); Leave(n,0); break;
                    case PCHR: case PNUM: if(n.In<S.MinIn[S.CurTest]) break; if(t1==T) return false; { string z=o==PNUM?t1.ToString():((char)Math.Max(0,t1)).ToString(); if(t1<0&&o==PCHR) break; var O=test.Out; bool m=n.Out+z.Length<=O.Length; for(int i=0;m&&i<z.Length;i++) m=O[n.Out+i]==z[i]; if(!m) break; n.Out+=z.Length; n.A[sel]=Drop(a,1); Leave(n,0); } break;
                    case DUP: { long v=sel==P?n.Last:t1; n.A[sel]=PushFront(a,v); Leave(n,0); } break;
                    case SWAP: { var p=(long[])a.Pre.Clone(); (p[0],p[1])=(p[1],p[0]); n.A[sel]=new Ab{Pre=p,M=a.M,C=a.C,Ph=a.Ph,En=a.En}; Leave(n,0); } break;
                    default:
                        if(o>=MOV){ int i=o-MOV; n.A[sel]=Drop(a,1); n.A[i]=PushTo(i,n.A[i],t1); if(i==P) n.Last=t1; Leave(n,0); break; }
                        long t2=a.Pre[1]; if((o==DIV||o==MOD)&&t1==0) break; long r=t1==T||t2==T?T:W(Search2.Bin(o,t2,t1)); var rest=Drop(a,2);
                        if(o==CMP&&r==T){ var n2=Copy(n); n2.A[sel]=PushTo(sel,rest,0); Leave(n2,0); r=1; }
                        n.A[sel]=PushTo(sel,rest,r); Leave(n,0); break; } }
          } }
        return !giveUp; }
}
