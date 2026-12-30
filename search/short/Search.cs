using static Ops; using System.Numerics;
// 명령과 모음을 모두 '아직 가능한 집합'으로 들고 다니다가, 동작이 갈릴 때만 나눈다.
public sealed class Search2 {
    public readonly Shape G; public readonly Test[] Tests; public readonly int Budget; public readonly bool SelLemma, KindLemma; public readonly int[] MinIn;
    public Stats St=new(); public Action<Search2,string,Conf> OnSurv, OnHold; public Func<bool> Claim; public int SplitDepth=-1; public bool Primary=true;
    public ulong[] Dom; public int[] Mask, Stat, Src0, Kt; public int Undef, NStack=1, CurTest; public static long DbgN=long.Parse(Environment.GetEnvironmentVariable("DBGN")??"0"); public long GrmT,GrmN,AccT, AbsOk, AbsFail, DecT; public Decider Dec;
    readonly List<Conf> pool=new(), cps=new(); bool enter=true; readonly ulong full;
    public Search2(Shape g,Test[] t,int budget,bool sel,bool kind,int[] opset=null,int[] minIn=null){ G=g;Tests=t;Budget=budget;SelLemma=sel;KindLemma=kind;MinIn=minIn??new int[t.Length];
        full=0; if(opset!=null) foreach(int o in opset) full|=1UL<<o; else { for(int o=0;o<=SWAP;o++) full|=1UL<<o; for(int k=0;k<10;k++) if(k!=1) full|=1UL<<(PUSH+k); for(int i=0;i<16;i++) full|=1UL<<(SEL+i); }
        free=opset!=null; int n=g.N; Dom=new ulong[n];Array.Fill(Dom,full);Mask=new int[n];Array.Fill(Mask,255);Stat=new int[n];Src0=new int[n];Array.Fill(Src0,-1);Kt=new int[n];Undef=n; Dec=new Decider(this); Acc=new Accel(this); Aff=new Affine(this); Grm=new Grams(this); Res=new Resid(this); Lin=new LinLoop(this); Ssm=new StackSum(this); Tf=new int[2*n]; Tp=new int[8*n]; SrcM=new int[n]; Ge=new Geo(n); Array.Fill(Tf,-2); Array.Fill(Tp,-2); }
    readonly int[] sk=new int[48], so=new int[48]; readonly long[] sv=new long[48]; readonly bool free; public bool Relax; public int[] Tf, Tp; Accel Acc; Affine Aff; Grams Grm; Resid Res; LinLoop Lin; StackSum Ssm; public bool More; public int AccBudget=30000; // opset 이 주어지면 스택 번호를 정규화하지 않는다
    Conf Get(List<Conf> l,int d){ while(l.Count<=d) l.Add(new Conf()); return l[d]; }
    // ---- 필수 명령: 어느 시나리오로도 남은 칸으로 채울 수 없으면 가지를 친다 ----
    const ulong bH=1UL<<HALT,bC=1UL<<PCHR,bB=1UL<<BR,bD=1UL<<DUP,bRC=1UL<<RCHR,bRN=1UL<<RNUM,bAr=(1UL<<ADD)|(1UL<<MUL)|(1UL<<SUB)|(1UL<<DIV)|(1UL<<MOD)|(1UL<<CMP),bPs=0x3FFUL<<PUSH,bSel=0xFFUL<<SEL,bSQ=1UL<<(SEL+Q);
    readonly ulong[] cs=new ulong[32], gs=new ulong[24]; readonly int[] mt=new int[32];
    bool Aug(int g,int nc,ref uint seen){ for(int j=0;j<nc;j++) if((cs[j]&gs[g])!=0&&(seen>>j&1)==0){ seen|=1u<<j; if(mt[j]<0||Aug(mt[j],nc,ref seen)){ mt[j]=g; return true; } } return false; }
    int Missing(int ng,int nc){ for(int j=0;j<nc;j++) mt[j]=-1; int m=0; for(int g=0;g<ng;g++){ uint seen=0; if(Aug(g,nc,ref seen)) m++; } return ng-m; }
    // ㅆ으로 i(≠0) 에 보내는 글자가 있는데 ㅅ으로 i 를 고르는 글자가 없으면 그 글자를 '마'로 바꿔도 똑같이 움직인다.
    // 그래서 그런 글자가 있으면 ㅅ i 도 필요하다고 놓아도 된다. (필수 명령 정리를 쓸 때만)
    bool KindsOk(){ if(!KindLemma||Undef>=8) return true; int nc=0; ulong single=0; bool rc=false; uint need=0,have=0;
        for(int i=0;i<Dom.Length;i++){ if(Src0[i]<0) continue; ulong x=Dom[i]; if((x&(x-1))==0){ if((single&x)!=0) continue; single|=x; if(x==bRC) rc=true; int o=BitOperations.TrailingZeroCount(x); if(o>MOV) need|=1u<<(o-MOV); else if(o>=SEL&&o<MOV) have|=1u<<(o-SEL); } cs[nc++]=x; }
        gs[0]=bH;gs[1]=bC;gs[2]=bB;gs[3]=bD;
        for(int v=0;v<2;v++){ int g=4; if(v==0){ gs[g++]=bRC; gs[g++]=bAr; } else { if(rc) break; gs[g++]=bRN; gs[g++]=bAr; gs[g++]=bAr|bPs; }
            int g0=g; for(int i=1;i<8;i++) if((need>>i&1)!=0&&g<14) gs[g++]=1UL<<(SEL+i);
            if(!SelLemma){ if(Missing(g,nc)<=Undef) return true; continue; }
            // 정리 S: (1) ㅅ 큐, (2) 서로 다른 ㅅ 둘, (3) ㅅ i 와 ㅆ i (i 는 0 도 큐도 아님) 중 하나는 있어야 한다
            if((need>>Q&1)!=0||need!=0){ if(Missing(g,nc)<=Undef) return true; continue; }
            gs[g]=bSQ; if(Missing(g+1,nc)<=Undef) return true;
            gs[g]=bSel; gs[g+1]=bSel; if(Missing(g+2,nc)<=Undef) return true;
            gs[g]=bSel&~(1UL<<SEL)&~bSQ; gs[g+1]=(bSel&~(1UL<<SEL)&~bSQ)<<8; if(Missing(g+2,nc)<=Undef) return true; }
        return false; }
    // ---- 방향 (Search 와 같은 방식) ----
    int SrcOf(int c,int mode,int fail){ if(mode>=0) return mode^fail; int m=Mask[c]; if((m&(m-1))==0) return BitOperations.TrailingZeroCount(m)^fail; return 8+2*c+fail; }
    int Labs(int s){ if(s<8) return 1<<s; int m=Mask[(s-8)>>1]; return ((s-8)&1)==0?m:((m&0x55)<<1)|((m&0xAA)>>1); }
    public static int F(int k,int x){ bool vert=(x&2)!=0; return k==0?x: k==2?x^1: k==1?(vert?x^1:x):(vert?x:x^1); }
    void Fix(int s,int lab){ if(s>=8){ int f=(s-8)&1; Mask[(s-8)>>1]=1<<(lab^f);} }
    public void Run(){ CurTest=0; if(G.Start<0) return; var c=Get(pool,0); StartTest(c); enter=true; Go(0); }
    void StartTest(Conf c){ c.Reset(); c.Cell=G.Start; c.Src=Shape.StartLab; if(Relax){ c.Cell=0; c.Src=3; } }
    void Child(int d,Conf c,bool ent){ var n=Get(pool,d+1); n.CopyFrom(c); if(d+1==SplitDepth&&Claim!=null&&!Claim()) return; enter=ent; Go(d+1); }
    // ---- 배치 무관 탐색: 글자마다 들어온 출구의 목록(SrcM)만 기억하고, 방향 이름은 꼭 필요할 때 정한다 ----
    // 출구 번호: 0-7 은 이름이 정해진 방향, 8+2c+f 는 글자 c 의 (성공/실패) 출구
    public int[] SrcM; public bool HU; public Geo Ge; public static bool UseGeo=Environment.GetEnvironmentVariable("GEO")!="0"; public static int Pass=int.Parse(Environment.GetEnvironmentVariable("PASS")??"99"); bool MorePass(){ int k=0; foreach(int x in Stat) if(x==2) k++; return k<Pass; }
    int Conc(int s){ if(s<8) return s; int m=Mask[(s-8)>>1]; return (m&(m-1))==0?BitOperations.TrailingZeroCount(m)^((s-8)&1):-1; }
    int Emit(int cell,int fail){ int m=Mask[cell]; return (m&(m-1))==0?BitOperations.TrailingZeroCount(m)^fail:8+2*cell+fail; }
    // 가로 방향은 처음 쓸 때 오른쪽이라고 놓아도 된다 (좌우 대칭)
    bool SetL(int s,int x){ int g=Conc(s); if(g>=0) return g==x; if((x&2)==0&&!HU){ if((x&1)!=0) return false; HU=true; } Mask[(s-8)>>1]=1<<(x^((s-8)&1)); return true; }
    bool Listed(int t,int s){ int m=SrcM[t]; if((m>>s&1)!=0) return true; int g=Conc(s); if(g<0) return false; for(int z=m;z!=0;z&=z-1) if(Conc(BitOperations.TrailingZeroCount(z))==g) return true; return false; }
    int PassMode(int t,int s){ int g=Conc(s); if(g<0) return -1; int o=-1; for(int k=0;k<4;k++) if((Kt[t]>>k&1)!=0){ int f=F(k,g); if(o<0) o=f; else if(o!=f) return -1; } return o; }
    bool GeoOk(){ if(!UseGeo) return true; Ge.Clear(); for(int a=0;a<G.N;a++){ if(Src0[a]<0) continue; if(Stat[a]==2){ for(int y=0;y<8;y++) if(Tp[8*a+y]>=0) Ge.Add(a,y,Tp[8*a+y]); } else { int m=Mask[a]; if((m&(m-1))==0){ int y=BitOperations.TrailingZeroCount(m); if(Tf[2*a]>=0) Ge.Add(a,y,Tf[2*a]); if(Tf[2*a+1]>=0) Ge.Add(a,y^1,Tf[2*a+1]); } } } return Ge.Ok(); }
    void EnterNew(int d,Conf c,int t){ int src=c.Src, lst=SrcM[t]; c.Mode=-1; SrcM[t]=lst|1<<src; Child(d,c,false); SrcM[t]=lst; if(!MorePass()) return;
        // 되튕기거나 통과시키는 모음: 지금까지의 출구는 모두 같은 이름 x0, 이번 것은 다른 이름 x1
        Span<int> m0=stackalloc int[G.N]; Span<int> m1=stackalloc int[G.N]; Mask.CopyTo(m0); bool h0=HU; Stat[t]=2;
        for(int x0=0;x0<8;x0++) for(int f0=0;f0<2;f0++){ m0.CopyTo(Mask); HU=h0; int y0=x0^f0; if((Mask[t]>>y0&1)==0) continue; if((y0&2)==0&&!HU){ if((y0&1)!=0) continue; HU=true; } Mask[t]=1<<y0;
            bool ok=true; for(int z=lst;ok&&z!=0;z&=z-1) ok=SetL(BitOperations.TrailingZeroCount(z),x0); if(!ok) continue; Mask.CopyTo(m1); bool h1=HU; for(int z=0;z<8;z++) Tp[8*t+z]=-2; Tp[8*t+y0]=Tf[2*t]; Tp[8*t+(y0^1)]=Tf[2*t+1]; if(!GeoOk()) continue;
            for(int x1=0;x1<8;x1++){ if(x1==x0) continue; m1.CopyTo(Mask); HU=h1; if(!SetL(src,x1)) continue; if(!GeoOk()) continue; Span<int> mm=stackalloc int[1]; 
                for(int f1=0;f1<2;f1++){ int kt=0; for(int k=0;k<4;k++) if(F(k,x0)==y0&&F(k,x1)==(x1^f1)) kt|=1<<k; if(kt==0) continue; Kt[t]=kt; c.Mode=x1^f1; Child(d,c,false); } } }
        m0.CopyTo(Mask); HU=h0; Stat[t]=0; }
    void EnterPass(int d,Conf c,int t){ int src=c.Src,kt=Kt[t]; bool conc=Conc(src)>=0; Span<int> m0=stackalloc int[G.N]; Mask.CopyTo(m0); bool h0=HU;
        for(int x=0;x<8;x++){ m0.CopyTo(Mask); HU=h0; if(!SetL(src,x)) continue; if(!conc&&!GeoOk()) continue; for(int f=0;f<2;f++){ int k2=0; for(int k=0;k<4;k++) if((kt>>k&1)!=0&&F(k,x)==(x^f)) k2|=1<<k; if(k2==0) continue; Kt[t]=k2; c.Mode=x^f; Child(d,c,false); } }
        Kt[t]=kt; m0.CopyTo(Mask); HU=h0; }
    public bool SkipFresh(int o,int nd,int hn)=> !free&&Fresh(o)&&(nd==0||nd<=hn);
    // 다음 칸. -1: 밖으로 못 나감(영원히 제자리), -2: 아직 안 정해짐
    public int Nx(int cell,int mode,int fail){ if(mode>=0) return G.Next[cell,mode^fail];
        int mask=Mask[cell],tgt=-2; for(int y=0;y<8;y++) if((mask>>y&1)!=0){ int t=G.Next[cell,y^fail]; if(tgt==-2) tgt=t; else if(t!=tgt) return -2; } return tgt; }
    // 정해진 것만으로 한 걸음: 0 옮김, 1 끝나지 않음, 2 갈림길
    public int Step(ref int cell,ref int mode,ref int src,int fail){ int t; if(Relax){ t=mode>=0?Tp[8*cell+(mode^fail)]:Tf[2*cell+fail]; if(t<0) return 2; int s1=mode>=0?mode^fail:Emit(cell,fail); int m1; if(Src0[t]<0) return 2; if(Stat[t]==0){ if(!Listed(t,s1)) return 2; m1=-1; } else { m1=PassMode(t,s1); if(m1<0) return 2; } cell=t; mode=m1; src=s1; return 0; } t=Nx(cell,mode,fail); if(t==-1) return 1; if(t<0) return 2; int ns=mode>=0?mode^fail:SrcOf(cell,-1,fail); if(Src0[t]<0) return 2; int nm;
        if(Stat[t]==1) nm=-1; else if(Stat[t]==0){ int s0=Src0[t]; int L0=Labs(s0); if(s0!=ns&&!(L0==Labs(ns)&&(L0&(L0-1))==0)) return 2; nm=-1; }
        else { int L=Labs(ns); if((L&(L-1))!=0) return 2; int x=BitOperations.TrailingZeroCount(L); nm=-1; for(int k=0;k<4;k++) if((Kt[t]>>k&1)!=0){ int f=F(k,x); if(nm<0) nm=f; else if(nm!=f) return 2; } }
        cell=t; mode=nm; src=ns; return 0; }
    // ---- 동작 분류 ----  need: 필요한 원소 수
    public static int Need(int o)=> o>=MOV?1: o>=PUSH?0: o>=ADD&&o<=CMP||o==SWAP?2: o>=BR&&o<=PCHR||o==DUP?1:0;
    const int DEAD=15;
    (int,long) Sig(Conf c,int o){ int s=c.Sel; int lo=s==Q?c.Lo[Q]:0; int n=c.Hi[s]-lo; if(Need(o)>n) return (1,0);
        var A=c.S[s]; long a=n>0?(s==Q?A[lo]:A[c.Hi[s]-1]):0, b=n>1?(s==Q?A[lo+1]:A[c.Hi[s]-2]):0;
        if(o>=MOV){ int i=o-MOV; if(i==s){ if(s==Q){ if(n==1) return (0,0);} else if(s!=P||c.Last==a) return (0,0); } return (14,i); }
        if(o>=SEL) return o-SEL==s?(0,0):(2,o-SEL); if(o>=PUSH) return (4,o-PUSH);
        switch(o){ case NOP: return (0,0); case HALT: return (3,0); case RNUM: return (6,0); case RCHR: return (7,0); case POP: return (8,0); case BR: return a!=0?(8,0):(9,0);
            case DUP: return s==Q?(5,0):(4,s==P?c.Last:a); case SWAP: return a==b?(0,0):(13,0);
            case PNUM: return Match(c,a,true)?(10,0):(DEAD,0); case PCHR: return Match(c,a,false)?(11,0):(DEAD,0);
            default: if((o==DIV||o==MOD)&&a==0) return (DEAD,0); return (12,Bin(o,b,a)); } }
    bool Match(Conf c,long v,bool num){ if(c.In<MinIn[CurTest]) return false; var O=Tests[CurTest].Out; if(!num) return c.Out<O.Length&&v==O[c.Out]; Span<char> b=stackalloc char[24]; v.TryFormat(b,out int n); if(c.Out+n>O.Length) return false; for(int i=0;i<n;i++) if(O[c.Out+i]!=b[i]) return false; return true; }
    void Go(int d){
        bool own=Primary||d>=SplitDepth; if(own){ St.Nodes++; if(DbgN>0&&St.Nodes%DbgN==0) Console.WriteLine($"d{d} n{St.Nodes} hold{St.Hold} acc{AccT/10000000.0:F1}s dec{DecT/10000000.0:F1}s step{pool[d].Steps} t{CurTest} {Save()}"); }
        var c=pool[d]; var cp=Get(cps,d); bool haveCp=false; int cpAt=c.Steps, cpNext=c.Steps+8; Span<int> mn=stackalloc int[8]; bool qRead=false; int failMask=0; bool needEnter=enter; int absAt=Math.Max(c.Steps+60,100), absK=1; int grmAt=Math.Max(c.Steps+500,1000); int affAt=Math.Max(c.Steps+150,600), affN=0; int accAt=Math.Max(c.Steps+200,700), accN=0;
        while(true){
            int cell=c.Cell; bool first=false;
            if(needEnter&&Relax){
                if(Src0[cell]<0){ Src0[cell]=0; SrcM[cell]=1<<c.Src; Undef--; first=true; c.Mode=-1; }
                else if(Stat[cell]==0){ if(Listed(cell,c.Src)) c.Mode=-1; else { EnterNew(d,c,cell); return; } }
                else { int m=PassMode(cell,c.Src); if(m>=0) c.Mode=m; else { EnterPass(d,c,cell); return; } } }
            else if(needEnter){
                int st=Stat[cell]; if(Src0[cell]<0){ Src0[cell]=c.Src; Undef--; first=true; st=1; }
                if(st==1) c.Mode=-1;
                else if(st==0){
                    int s0=Src0[cell]; int L0=Labs(s0),L1=Labs(c.Src);
                    if(s0==c.Src || (L0==L1 && (L0&(L0-1))==0)) c.Mode=-1;
                    else {
                        Stat[cell]=1; c.Mode=-1; Child(d,c,false);
                        for(int x0=0;x0<8;x0++){ if((Labs(s0)>>x0&1)==0) continue;
                            int m0=s0>=8?Mask[(s0-8)>>1]:0; Fix(s0,x0);
                            for(int x1=0;x1<8;x1++){ if((Labs(c.Src)>>x1&1)==0) continue;
                                int src=c.Src; int m1=src>=8?Mask[(src-8)>>1]:0; Fix(src,x1); int mc=Mask[cell];
                                for(int f0=0;f0<2;f0++){ int y0=x0^f0; if((mc>>y0&1)==0) continue;
                                    for(int f1=0;f1<2;f1++){ int y1=x1^f1; int kt=0; for(int k=0;k<4;k++) if(F(k,x0)==y0&&F(k,x1)==y1) kt|=1<<k; if(kt==0) continue;
                                        Stat[cell]=2;Kt[cell]=kt;Mask[cell]=1<<y0; c.Mode=y1; Child(d,c,false); Mask[cell]=mc; } }
                                Stat[cell]=0; if(src>=8) Mask[(src-8)>>1]=m1; }
                            if(s0>=8) Mask[(s0-8)>>1]=m0; }
                        Stat[cell]=0; return; }
                } else {
                    int L=Labs(c.Src), src=c.Src, kt=Kt[cell]; int opts=0,yo=0;
                    for(int x=0;x<8;x++) if((L>>x&1)!=0) for(int f=0;f<2;f++){ for(int k=0;k<4;k++) if((kt>>k&1)!=0&&F(k,x)==(x^f)){opts++;yo=x^f;break;} }
                    if(opts==1) c.Mode=yo;
                    else {
                        for(int x=0;x<8;x++) if((L>>x&1)!=0){ int m=src>=8?Mask[(src-8)>>1]:0; Fix(src,x);
                            for(int f=0;f<2;f++){ int k2=0; for(int k=0;k<4;k++) if((kt>>k&1)!=0&&F(k,x)==(x^f)) k2|=1<<k; if(k2==0) continue;
                                Kt[cell]=k2; c.Mode=x^f; Child(d,c,false); Kt[cell]=kt; }
                            if(src>=8) Mask[(src-8)>>1]=m; }
                        return; }
                }
            }
            needEnter=true;
            if(haveCp && c.Cell==cp.Cell && c.Mode==cp.Mode && c.Sel==cp.Sel && c.In==cp.In && c.Out==cp.Out && c.Last==cp.Last && Repeats(c,cp,mn,qRead,failMask)){ if(own){St.Loop++; St.Leaves++;} return; }
            if(c.Steps>=cpNext){ cp.CopyFrom(c); haveCp=true; for(int i=0;i<8;i++) mn[i]=c.Hi[i]; qRead=false; failMask=0; cpNext=(int)Math.Min(int.MaxValue,c.Steps+2L*Math.Max(8,cpNext-cpAt)); cpAt=c.Steps; }
            // 이 칸의 명령 집합을 동작으로 나눈다
            ulong dom=Dom[cell]; int rep; int s=c.Sel; int touch;
            if((dom&(dom-1))==0){ rep=BitOperations.TrailingZeroCount(dom); touch=Need(rep); }
            else {
                int no=0; touch=0; bool one=true; int hn=c.Hi[s]-(s==Q?c.Lo[Q]:0);
                for(ulong t=dom;t!=0;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); int nd=Need(o); if(!free&&Fresh(o)&&(nd==0||nd<=hn)) continue; // 새 번호는 하나만 대표로
                    var k=Sig(c,o); sk[no]=k.Item1; sv[no]=k.Item2; so[no]=o; if(no>0&&(sk[no]!=sk[0]||sv[no]!=sv[0])) one=false; no++; touch=Math.Max(touch,nd); }
                rep=so[0];
                if(one&&!first){ if(sk[0]==DEAD){ if(own){St.Wrong++;St.Leaves++;} return; } }
                else {
                    int nc=0; Span<ulong> cl=stackalloc ulong[48]; Span<int> ck=stackalloc int[48]; Span<long> cv=stackalloc long[48];
                    for(int i=0;i<no;i++){ int j=0; while(j<nc&&(ck[j]!=sk[i]||cv[j]!=sv[i])) j++; if(j==nc){ ck[nc]=sk[i]; cv[nc]=sv[i]; cl[nc++]=0; } cl[j]|=1UL<<so[i]; }
                    for(int j=0;j<nc;j++){ ulong cls=cl[j];
                        if(ck[j]==DEAD){ if(own){St.Wrong++;St.Leaves++;} continue; }
                        if(ck[j]==3){ int L=Tests[CurTest].Out.Length; if(c.Out!=L&&c.Out!=L-1) { if(own){St.Halted++;St.Leaves++;} continue; } }
                        int ns=NStack; if((cls&(cls-1))==0){ int o=BitOperations.TrailingZeroCount(cls); int i=(o&7); if(o>=SEL&&i<MAXST&&i==NStack) NStack++; }
                        Dom[cell]=cls; if(KindsOk()) Child(d,c,false); Dom[cell]=dom; NStack=ns; }
                    if(first){ Src0[cell]=-1; SrcM[cell]=0; Undef++; }
                    return; }
            }
            if(c.Steps>=absAt){ absAt=c.Steps>=100_000_000?int.MaxValue:c.Steps*4; long t0=System.Diagnostics.Stopwatch.GetTimestamp(); bool nh=Dec.NeverHalts(c,absK); DecT+=System.Diagnostics.Stopwatch.GetTimestamp()-t0; if(nh){ AbsOk++; if(own){St.Loop++;St.Leaves++;} return; } AbsFail++; absK++; }
            if(c.Steps>=grmAt){ var vc=Verify>0?Clone(c):null; long tg=System.Diagnostics.Stopwatch.GetTimestamp(); int z=Grm.Run(c,More&&grmAt>2000); GrmT+=System.Diagnostics.Stopwatch.GetTimestamp()-tg; GrmN++; if(vc!=null) Check(vc,c,z,3); if(z!=0){ if(own){ if(z==1) St.Mem++; else St.Loop++; St.Leaves++; } return; } grmAt=grmAt>int.MaxValue/8?int.MaxValue:grmAt*8; }
            if(c.Steps>=affAt&&More){ var vr=Verify>0?Clone(c):null; bool nv=Res.Never(c); if(nv){ if(vr!=null) Check(vr,c,3,1); if(own){St.Loop++;St.Leaves++;} return; } int zs=Ssm.Run(c); if(zs!=0){ if(vr!=null) Check(vr,c,zs,1); if(own){ if(zs==1) St.Slow++; else St.Loop++; St.Leaves++; } return; } if(Lin.Slow(c)){ if(vr!=null) Check(vr,c,1,1); if(own){St.Slow++;St.Leaves++;} return; } }
            if(c.Steps>=affAt){ var vc=Verify>0?Clone(c):null; int z=Aff.Run(c); if(vc!=null) Check(vc,c,z,1); if(z==1||z==3){ if(own){ if(z==1) St.Slow++; else St.Loop++; St.Leaves++; } return; } if(z==2&&++affN<2000){ affAt=c.Steps+20; haveCp=false; cpAt=c.Steps; cpNext=c.Steps+8; needEnter=false; continue; } affAt=c.Steps<20000?c.Steps*2:int.MaxValue; }
            if(c.Steps>=accAt){ var vc=Verify>0?Clone(c):null; long ta=System.Diagnostics.Stopwatch.GetTimestamp(); int z=Acc.Run(c,AccBudget); AccT+=System.Diagnostics.Stopwatch.GetTimestamp()-ta; if(vc!=null) Check(vc,c,z,2); if(z==1||z==3){ if(own){ if(z==1) St.Mem++; else St.Loop++; St.Leaves++; } return; } accAt=z==2&&++accN<50?c.Steps+500:int.MaxValue; if(z==2){ haveCp=false; cpAt=c.Steps; cpNext=c.Steps+8; needEnter=false; continue; } }
            if(OnEof!=null&&(c.Sel==Q||AnySel)&&c.In>=Tests[CurTest].In.Length){ var h=OnEof; OnEof=null; h(this,c); }
            int r=Exec(c,rep,mn,ref qRead,ref failMask);
            if(touch>0){ if(s==Q) qRead=true; else { int h=c.Hi[s]; } }
            if(touch>Need(rep)&&r!=1&&s!=Q){ int hb=c.Hi[s]-Delta(rep,r); if(hb-touch<mn[s]) mn[s]=Math.Max(0,hb-touch); }
            if((++c.Steps&0xFFFF)==0){ long tot=0; for(int i=0;i<8;i++) tot+=c.Hi[i]-c.Lo[i]; if(tot>Accel.LIM){ if(own){St.Mem++;St.Leaves++;} return; } }
            if(c.Steps>Budget){ if(!own) return; St.Hold++; St.Leaves++; OnHold?.Invoke(this,Tests[CurTest].Name,c); return; }
            if(r==2){ int L=Tests[CurTest].Out.Length; if(c.Out!=L&&c.Out!=L-1){ if(own){St.Halted++;St.Leaves++;} return; }
                if(CurTest+1==Tests.Length){ if(!own) return; St.Leaves++; St.Surv++; OnSurv?.Invoke(this,"",c); return; }
                CurTest++; var n=Get(pool,d+1); StartTest(n); enter=true; Go(d+1); CurTest--; return; }
            if(r==3){ if(own){St.Stuck++; St.Leaves++;} return; }
            if(r==4){ if(own){St.Wrong++; St.Leaves++;} return; }
            int fail=r;
            if(Relax){ int sl=c.Mode>=0?8*cell+(c.Mode^fail):2*cell+fail; var TT=c.Mode>=0?Tp:Tf; int t=TT[sl]; c.Src=c.Mode>=0?c.Mode^fail:Emit(cell,fail); if(t>=0){ c.Cell=t; continue; }
                int nv=G.N-Undef; for(int z=0;z<nv+(Undef>0?1:0);z++){ TT[sl]=z; if(c.Src<8&&!GeoOk()) continue; c.Cell=z; Child(d,c,true); } TT[sl]=-2; return; } // 이 출구가 어느 글자로 가는지 고른다
            if(c.Mode>=0){ int y=c.Mode^fail; int t=G.Next[cell,y]; if(t<0){if(own){St.Loop++;St.Leaves++;}return;} c.Src=y; c.Cell=t; continue; }
            int mask=Mask[cell]; int tgt=-2; bool multi=false;
            for(int y=0;y<8;y++) if((mask>>y&1)!=0){ int t=G.Next[cell,y^fail]; if(tgt==-2) tgt=t; else if(t!=tgt){multi=true;break;} }
            if(!multi){ if(tgt<0){if(own){St.Loop++;St.Leaves++;}return;} c.Src=SrcOf(cell,-1,fail); c.Cell=tgt; continue; }
            int done=0;
            for(int y=0;y<8;y++) if((mask>>y&1)!=0&&(done>>y&1)==0){ int t=G.Next[cell,y^fail]; int sub=0; for(int z=y;z<8;z++) if((mask>>z&1)!=0&&G.Next[cell,z^fail]==t) sub|=1<<z; done|=sub; if(t<0) continue;
                Mask[cell]=sub; c.Src=SrcOf(cell,-1,fail); c.Cell=t; Child(d,c,true); }
            Mask[cell]=mask; return;
        }
    }
    bool Fresh(int o)=> o>=SEL&&(o&7)<MAXST&&(o&7)>NStack;   // 아직 쓰면 안 되는 번호 (정규화)
    // ---- 가속기 검사: 한 걸음씩 돌린 결과와 비교 ----
    public static int Verify=int.Parse(Environment.GetEnvironmentVariable("VERIFY")??"0"); public static long VOk,VLong,VBad; public static long[] VK=new long[12];
    static Conf Clone(Conf c){ var n=new Conf(); n.CopyFrom(c); return n; }
    static bool SameSt(Conf x,Conf y){ if(x.Cell!=y.Cell||x.Mode!=y.Mode||x.Sel!=y.Sel||x.Last!=y.Last||x.In!=y.In||x.Out!=y.Out) return false; for(int i=0;i<8;i++){ int lx=i==Q?x.Lo[i]:0,ly=i==Q?y.Lo[i]:0; if(x.Hi[i]-lx!=y.Hi[i]-ly) return false; if(!x.S[i].AsSpan(lx,x.Hi[i]-lx).SequenceEqual(y.S[i].AsSpan(ly,y.Hi[i]-ly))) return false; } return true; }
    void Check(Conf v,Conf c,int z,int who){ if(z==0) return; Interlocked.Increment(ref VK[z+(who-1)*4]); Span<int> mn=stackalloc int[8]; bool q=false; int fm=0; int cell=v.Cell,mode=v.Mode,src=v.Src;
        for(int n=0;n<Verify;n++){ v.Cell=cell; v.Mode=mode; if(z==2&&SameSt(v,c)){ Interlocked.Increment(ref VOk); return; }
            long tot=0; if((n&1023)==0){ for(int i=0;i<8;i++) tot+=v.Hi[i]-v.Lo[i]; if(tot>4_000_000) break; }
            // 가능한 명령이 모두 같은 일을 해야 한다
            ulong dom=Dom[cell]; int rep=-1; (int,long) k0=default; bool bad=Src0[cell]<0; int hn=v.Hi[v.Sel]-(v.Sel==Q?v.Lo[Q]:0); for(ulong t=dom;t!=0&&!bad;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); if(SkipFresh(o,Need(o),hn)) continue; var k=Sig(v,o); if(rep<0){rep=o;k0=k;} else if(k!=k0) bad=true; }
            if(!bad&&(k0.Item1==DEAD||k0.Item1==3)) bad=true; int r=0; if(!bad){ r=Exec(v,rep,mn,ref q,ref fm); if(r>1) bad=true; }
            int st=bad?2:Step(ref cell,ref mode,ref src,r); if(st==1&&z==3){ Interlocked.Increment(ref VOk); return; }
            if(bad||st!=0){ Interlocked.Increment(ref VBad); lock(VK) Console.WriteLine($"가속기 불일치 who{who} z{z} {n}걸음째 cell{cell} {Dump()}"); return; } }
        Interlocked.Increment(ref VLong); }
    static int Delta(int o,int r)=> o>=MOV?-1: o>=SEL?0: o>=PUSH?1: o>=ADD&&o<=CMP?-1: o==BR||o==POP||o==PNUM||o==PCHR?-1: o==DUP||o==RNUM||o==RCHR?1:0;
    bool Repeats(Conf c,Conf cp,Span<int> mn,bool qRead,int failMask){
        for(int i=0;i<8;i++){
            if(i==Q){ int n=c.Hi[Q]-c.Lo[Q],m=cp.Hi[Q]-cp.Lo[Q]; if(!qRead&&(failMask>>Q&1)==0) continue; if(n!=m) return false; for(int j=0;j<n;j++) if(c.S[Q][c.Lo[Q]+j]!=cp.S[Q][cp.Lo[Q]+j]) return false; continue; }
            int h=c.Hi[i],h0=cp.Hi[i],lo=mn[i]; if((failMask>>i&1)!=0){ lo=0; if(h!=h0) return false; }
            if(h<h0) return false; for(int j=lo;j<h0;j++) if(cp.S[i][j]!=c.S[i][h-h0+j]) return false; }
        return true; }
    static long FDiv(long b,long a){ if(a==-1) return unchecked(-b); long q=b/a; if((b%a!=0)&&((b<0)!=(a<0))) q--; return q; }
    static long FMod(long b,long a){ if(a==-1) return 0; long m=b%a; if(m!=0&&((m<0)!=(a<0))) m+=a; return m; }
    public static long Bin(int o,long b,long a)=> unchecked(o switch{ ADD=>b+a, MUL=>b*a, SUB=>b-a, DIV=>FDiv(b,a), MOD=>FMod(b,a), _=> a<=b?1:0 });
    static void Push(Conf c,int i,long v){ c.Room(i); c.S[i][c.Hi[i]++]=v; if(i==P) c.Last=v; }
    int Exec(Conf c,int o,Span<int> mn,ref bool qr,ref int fm){
        int s=c.Sel; if(o==DUP) c.Room(s); var A=c.S[s]; int h=c.Hi[s];
        if(o>=PUSH){ if(o<SEL){ Push(c,s,o-PUSH); return 0; } if(o<MOV){ c.Sel=o-SEL; return 0; }
            if(s==Q){ qr=true; if(h==c.Lo[Q]){fm|=1<<Q;return 1;} Push(c,o-MOV,A[c.Lo[Q]++]); return 0; }
            if(h==0){fm|=1<<s;return 1;} c.Hi[s]=h-1; if(h-1<mn[s])mn[s]=h-1; Push(c,o-MOV,A[h-1]); return 0; }
        switch(o){ case NOP: return 0; case HALT: return 2;
            case RNUM:{ var I=Tests[CurTest].In; int p=c.In; bool neg=p<I.Length&&I[p]=='-'; if(neg)p++; int q=p; long v=0; while(p<I.Length&&I[p]>='0'&&I[p]<='9') v=v*10+I[p++]-'0'; if(p==q) return 3; if(p<I.Length&&(I[p]==' '||I[p]=='\t'||I[p]=='\n')) p++; c.In=p; Push(c,s,neg?-v:v); return 0; }
            case RCHR:{ var I=Tests[CurTest].In; Push(c,s,c.In<I.Length?I[c.In++]:-1); return 0; } }
        int need=Need(o); int lo=s==Q?c.Lo[Q]:0; if(h-lo<need){ fm|=1<<s; if(s==Q)qr=true; return 1; }
        if(s==Q) qr=true; else if(h-need<mn[s]) mn[s]=h-need;
        long a=s==Q?A[lo]:A[h-1];
        switch(o){ case BR: case POP: case PNUM: case PCHR: if((o==PNUM||o==PCHR)&&!Match(c,a,o==PNUM)) return 4; if(s==Q)c.Lo[Q]++; else c.Hi[s]=h-1; if(o==BR) return a==0?1:0; if(o==PCHR) c.Out++; else if(o==PNUM){ Span<char> b=stackalloc char[24]; a.TryFormat(b,out int n); c.Out+=n; } return 0;
            case DUP: if(s!=Q){ A[h]=s==P?c.Last:a; c.Hi[s]=h+1; } else if(lo>0){ A[lo-1]=a; c.Lo[Q]--; } else { Array.Copy(A,0,A,1,h); A[0]=a; c.Hi[Q]++; } return 0;
            case SWAP: if(s==Q)(A[lo],A[lo+1])=(A[lo+1],A[lo]); else (A[h-1],A[h-2])=(A[h-2],A[h-1]); return 0;
            default: { if((o==DIV||o==MOD)&&a==0) return 3; if(s==Q){ long b=A[lo+1]; c.Lo[Q]+=2; Push(c,Q,Bin(o,b,a)); } else { A[h-2]=Bin(o,A[h-2],a); c.Hi[s]=h-1; } return 0; } }
    }
    public string Dump(){ var sb=new System.Text.StringBuilder(); sb.Append(G).Append(" | "); for(int i=0;i<G.N;i++){ if(Src0[i]<0){ sb.Append("? "); continue; } ulong x=Dom[i]; sb.Append(BitOperations.PopCount(x)>4?"("+BitOperations.PopCount(x)+")":string.Join("/",Enumerable.Range(0,48).Where(o=>(x>>o&1)!=0).Select(Name))).Append(Stat[i]==2?"~k"+Kt[i]:":"+Convert.ToString(Mask[i],16)).Append(' ');} return sb.ToString(); }
    // 이어서 돌릴 수 있는 상태 저장/복원 (모양;명령집합;모음집합;종류;처음들어온방향;Kt;스택번호수)
    public Action<Search2,Conf> OnEof; public bool AnySel;
    // 이 뒤의 움직임을 결정하는 것만 적는다: 명령과 이동의 그래프(아무 일도 안 하는 칸은 건너뜀)와 큐의 내용. 같으면 앞으로의 실행이 같다.
    public string Future(Conf c){ var id=new Dictionary<(int,int),int>(); var q=new Queue<(int,int)>(); var sb=new System.Text.StringBuilder(); int Id((int,int) x){ if(!id.TryGetValue(x,out int i)){ id[x]=i=id.Count; q.Enqueue(x); } return i; }
        ulong Eff(ulong d){ return d; } (int,int)? Skip(int cell,int mode){ for(int n=0;n<60;n++){ ulong d=Eff(Dom[cell]); bool nop=(d&~(1UL<<NOP|1UL<<(SEL+c.Sel)))==0; if(!nop) return (cell,mode); int src=0; if(Step(ref cell,ref mode,ref src,0)!=0) return null; } return null; }
        var st=Skip(c.Cell,c.Mode); if(st==null) return "?"+Save(); Id(st.Value); while(q.Count>0){ var (cell,mode)=q.Dequeue(); ulong d=Dom[cell]; sb.Append(d.ToString("x")); for(int f=0;f<2;f++){ if(f==1&&(d&~(1UL<<RCHR|1UL<<HALT))==0) continue; int a=cell,b=mode,src=0; var nx=Step(ref a,ref b,ref src,f)!=0?null:Skip(a,b); sb.Append(nx==null?",?":","+Id(nx.Value)); } sb.Append('/'); }
        sb.Append('|').Append(c.Sel); if(c.Sel!=Q) for(int k=0;k<8;k++){ sb.Append(';'); for(int i=k==Q?c.Lo[Q]:0;i<c.Hi[k];i++) sb.Append(c.S[k][i]).Append(' '); } else for(int i=c.Lo[Q];i<c.Hi[Q];i++) sb.Append(c.S[Q][i]).Append(' '); return sb.ToString(); }
    public string Save()=> $"{G};{string.Join(",",Dom.Select(x=>x.ToString("x")))};{string.Join(",",Mask)};{string.Join(",",Stat)};{string.Join(",",Src0)};{string.Join(",",Kt.Select((x,i)=>Stat[i]==2?x:0))};{NStack}"+(Relax?$";{string.Join(",",Tf)};{string.Join(",",Tp)};{string.Join(",",SrcM)};{(HU?1:0)}":"");
    public void Load(string z){ var p=z.Split(';'); Dom=p[1].Split(',').Select(x=>Convert.ToUInt64(x,16)).ToArray(); int[] I(string x)=>x.Split(',').Select(int.Parse).ToArray(); I(p[2]).CopyTo(Mask,0); I(p[3]).CopyTo(Stat,0); I(p[4]).CopyTo(Src0,0); I(p[5]).CopyTo(Kt,0); NStack=int.Parse(p[6]); if(p.Length>7){ Relax=true; I(p[7]).CopyTo(Tf,0); I(p[8]).CopyTo(Tp,0); I(p[9]).CopyTo(SrcM,0); HU=p[10]=="1"; } Undef=Src0.Count(x=>x<0); }
}
