using static Ops; using System.Numerics;
// 입력이 끝난 뒤 큐만 쓰며 불어나는 실행이 갈림길에 닿지 않음을 보인다.
// 큐에 이어서 나타나는 값 k 개(k-그램)의 집합을 모아 닫힐 때까지 넓히고, 모든 순환에서 큐가 줄지 않는지 따로 확인한다.
// 값의 기호: |v|<=E 는 정확한 값, 그 밖은 두 종류. 부호 방식: 음수/양수(넘침이 없을 때만 옳다). 홀짝 방식: 홀수/짝수(넘쳐도 옳다).
public sealed class Grams {
    readonly Search2 S; public Grams(Search2 s){S=s;}
    int E,k; bool sign; int lowS,highS; const int MAXST=1500;
    // 기호: v+E (0..2E), 2E+1 = 음수 또는 홀수, 2E+2 = 양수 또는 짝수
    int Sym(long v)=> v>=-E&&v<=E?(int)(v+E): sign?(v<0?lowS:highS):((v&1)!=0?lowS:highS);
    readonly struct St{ public readonly int Cell,Mode; public readonly ulong Win,Ctx,Back; public readonly int WL; public St(int c,int m,ulong w,int wl,ulong x,ulong b){Cell=c;Mode=m;Win=w;WL=wl;Ctx=x;Back=b;} }
    readonly HashSet<ulong> gr=new(); readonly Dictionary<ulong,List<int>> next=new(); readonly Dictionary<St,int> id=new(); readonly List<St> sts=new(); readonly List<(int a,int b,int net,int cons)> ed=new(); bool giveUp,big,far; /* far: 양수 기호는 0 에서 멀리 떨어진 값만 뜻한다. 한 회차에 E 까지만 가까워지므로 회차 수로 확인한다 */ string why; static readonly bool D=Environment.GetEnvironmentVariable("GD")=="1"; // big: 정확하지 않은 값 둘을 섞었거나 2배 했음 (아니면 값의 크기는 한 걸음에 E 까지만 커진다)
    ulong km; // k-1 개 기호 가리개
    void AddGram(ulong ctx,int s){ ulong g=ctx<<5|(uint)s; if(gr.Add(g)){ if(!next.TryGetValue(ctx,out var l)) next[ctx]=l=new(); l.Add(s); if(wait.TryGetValue(ctx,out var ws)) for(int j=0;j<ws.Count&&!giveUp;j++) Take(ws[j],s); } }
    readonly Dictionary<ulong,List<int>> wait=new(); // 이 문맥 다음 값을 기다리는 상태
    void Take(int i,int c){ var s=sts[i]; int b=Node(new St(s.Cell,s.Mode,s.Win|(ulong)c<<5*s.WL,s.WL+1,(s.Ctx<<5|(uint)c)&km,s.Back)); if(!giveUp) ed.Add((i,b,0,1)); }
    int Node(St s){ if(id.TryGetValue(s,out int i)) return i; i=sts.Count; if(i>=MAXST){giveUp=true;if(D)why="상태많음";return 0;} id[s]=i; sts.Add(s); return i; }
    readonly List<int> outs=new();
    void Range(long lo,long hi,bool ninf,bool pinf){ // [lo,hi] 에 들어가는 기호들
        if(ninf||lo<-E) outs.Add(lowS); if(pinf||hi>E) outs.Add(highS); long a=ninf?-E:Math.Max(lo,-E),b=pinf?E:Math.Min(hi,E); for(long v=a;v<=b;v++) outs.Add((int)(v+E)); }
    void Par(int p){ outs.Add(p!=0?lowS:highS); for(int v=-E;v<=E;v++) if((v&1)==p) outs.Add(v+E); }
    void Bin(int o,int b,int a){ Bin0(o,b,a); if(!far||giveUp) return; bool okP=(a==highS||b==highS)&&(o==ADD||o==SUB&&b==highS||o==MUL&&(a==E+1||b==E+1)); if(!okP&&outs.Contains(highS)){ giveUp=true; if(D) why="가까운 양수"; } }
    void Bin0(int o,int b,int a){ outs.Clear(); bool eb=b<lowS,ea=a<lowS; long vb=b-E,va=a-E; if(ea&&eb){ if((o==DIV||o==MOD)&&va==0) return; outs.Add(Sym(Search2.Bin(o,vb,va))); return; }
        if(o==CMP){ outs.Add(E); if(E>=1) outs.Add(E+1); else giveUp=true; return; }
        if(sign){ long lb=eb?vb:b==highS?E+1:0,hb=eb?vb:b==lowS?-E-1:0,la=ea?va:a==highS?E+1:0,ha=ea?va:a==lowS?-E-1:0; bool nb=b==lowS,pb=b==highS,na=a==lowS,pa=a==highS;
            if(far&&(pb||pa)&&(o==ADD||o==SUB)){ if(pb&&pa||o==ADD&&(nb||na)){giveUp=true;return;} if(!ea&&!eb) big=true; outs.Add(o==SUB&&pa?lowS:highS); return; }
            if((o==ADD||o==SUB)&&!ea&&!eb) big=true; if(o==ADD) Range(lb+la,hb+ha,nb||na,pb||pa); else if(o==SUB) Range(lb-ha,hb-la,nb||pa,pb||na);
            else if(o==MUL){ long c=ea?va:eb?vb:99; int z=ea?b:a; if(c<-2||c>2){giveUp=true;return;} if(c==0) outs.Add(E); else if(c>0) outs.Add(z); else outs.Add(z==lowS?highS:lowS); if(c==-1||c==1||c==0) return; big=true; } else { Range(0,0,true,true); }
        } else { int pb=eb?(int)(vb&1):b==lowS?1:0,pa=ea?(int)(va&1):a==lowS?1:0; if(o==ADD||o==SUB) Par(pa^pb); else if(o==MUL){ if(ea&&va==0||eb&&vb==0) outs.Add(E); else Par(pa&pb); } else { Par(0); Par(1); } } }
    // 1: 값 2^24 개를 넘기 전에는 아무 일도 없음, 3: 영영 끝나지 않음, 0: 모름
    public int Run(Conf c,bool more=false){ if(c.Sel!=Q||c.In<S.Tests[S.CurTest].In.Length) return 0; int n0=c.Hi[Q]-c.Lo[Q]; if(n0<60) return 0;
        for(int kk=2;kk<=(more?5:4);kk++) foreach(int e in more?new[]{1,2,4}:new[]{1,2}){ if(kk==5&&e>1) continue; foreach(int md in new[]{0,1,2}){ bool sg=md>0; far=md==2; why=""; bool r=One(c,kk,e,sg); if(D) Console.WriteLine($"   k{kk} E{e} {(far?"먼값":sg?"부호":"홀짝")} {r} 상태{sts.Count} 그램{gr.Count} 포기{giveUp}:{why} big{big} 순환안전{(giveUp?false:Dist(0,1,out _))}"); if(r) return sg?1:3; } } return 0; }
    bool One(Conf c,int kk,int e,bool sg){ k=kk;E=e;sign=sg;lowS=2*E+1;highS=2*E+2; km=(1UL<<5*(k-1))-1; gr.Clear();next.Clear();giveUp=false;big=false; var A=c.S[Q]; int lo=c.Lo[Q],n0=c.Hi[Q]-lo; long mx=9,pmin=long.MaxValue; ulong w=0,ctx0=0;
        for(int i=0;i<n0;i++){ long v=A[lo+i]; if(v==long.MinValue) return false; mx=Math.Max(mx,Math.Abs(v)); int s=Sym(v); if(s==highS) pmin=Math.Min(pmin,v); if(i>=k-1) AddGram(w,s); w=(w<<5|(uint)s)&km; if(i==k-2) ctx0=w; }
        ulong win=0; for(int i=k-2;i>=0;i--) win=win<<5|(uint)Sym(A[lo+i]); // 창: 낮은 자리가 맨 앞
        var s0=new St(c.Cell,c.Mode,win,k-1,ctx0,w); 
        wait.Clear(); id.Clear();sts.Clear();ed.Clear(); Node(s0); for(int i=0;i<sts.Count&&!giveUp;i++) Expand(i); if(giveUp) return false;
        if(!sg) return Dist(0,1,out long D0)&&n0-D0>=k+6;
        if(far&&pmin==long.MaxValue) return false;
        if(!far&&!big&&mx<1L<<61&&Dist(0,1,out long D1)&&n0-D1>=k+6) return true; // 1조 걸음 동안 넘치지 않는다
        if(!Dist(1,20,out _)) return false;
        foreach(int q in new[]{1,2,3,4,5,6,8,10,14,20}){ if(!Dist(1,q,out long D)) continue; D=(D+q-1)/q; double n=n0-D,cns=0; if(n<k+6) return false; int gen=0; while(n0-D+cns/q<Accel.LIM+10){ cns+=n0-D+cns/q; if(++gen>2000) break; } if(far&&(double)(gen+2)*E>=pmin-E-1) return false; if(!big) return gen<2000&&mx<1L<<60; return gen<=60&&(double)(mx+9)*Math.Pow(2,gen+1)<4e18; }
        return false; }
    // 무게 q*net - p*cons 의 최단 거리. 음수 순환이 있으면 false. D = 가장 많이 내려간 값
    long[] dist=new long[MAXST+1]; 
    bool Dist(int p,int q,out long D){ int n=sts.Count; Array.Clear(dist,0,n); D=0; for(int r=0;r<=n;r++){ bool ch=false; foreach(var (a,b,net,cons) in ed){ long d=dist[a]+(long)q*net-(long)p*cons; if(d<dist[b]){dist[b]=d;ch=true;} } if(!ch){ for(int i=0;i<n;i++) D=Math.Max(D,-dist[i]); D+=4L*q; return true; } if(r>120) return false; } return false; }
    void Go(int from,int cell,int mode,int fail,ulong win,int wl,ulong ctx,ulong back,int net,int cons){ int src=0; int r=S.Step(ref cell,ref mode,ref src,fail); if(r==1) return; if(r==2){giveUp=true;if(D)why=$"갈림 cell{cell} f{fail} win{win&31}";return;} if(wl>10){giveUp=true;return;} int b=Node(new St(cell,mode,win,wl,ctx,back)); if(!giveUp){ if(ed.Count>12000) giveUp=true; ed.Add((from,b,net,cons)); } }
    void Expand(int i){ var s=sts[i]; ulong dom=S.Dom[s.Cell]; if(S.Src0[s.Cell]<0){giveUp=true;return;} int need=0; for(ulong t=dom;t!=0;t&=t-1) need=Math.Max(need,Search2.Need(BitOperations.TrailingZeroCount(t)));
        if(s.WL<need){ if(!wait.TryGetValue(s.Ctx,out var ws)) wait[s.Ctx]=ws=new(); ws.Add(i); if(next.TryGetValue(s.Ctx,out var l)) for(int j=0;j<l.Count&&!giveUp;j++) Take(i,l[j]); return; }
        int a=(int)(s.Win&31),b2=(int)(s.Win>>5&31);
        for(ulong t=dom;t!=0&&!giveUp;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); if(S.SkipFresh(o,Search2.Need(o),1<<20)) continue; ulong w1=s.Win>>5,w2=s.Win>>10;
            void Push(int v,ulong win,int wl,int net){ AddGram(s.Back,v); Go(i,s.Cell,s.Mode,0,win,wl,s.Ctx,(s.Back<<5|(uint)v)&km,net,0); }
            if(o>=MOV){ if(o==MOV+Q) Push(a,w1,s.WL-1,0); else Go(i,s.Cell,s.Mode,0,w1,s.WL-1,s.Ctx,s.Back,-1,0); continue; }
            if(o>=SEL){ if(o!=SEL+Q){giveUp=true;return;} Go(i,s.Cell,s.Mode,0,s.Win,s.WL,s.Ctx,s.Back,0,0); continue; }
            if(o>=PUSH){ if(far&&o-PUSH>E){giveUp=true;return;} Push(Sym(o-PUSH),s.Win,s.WL,1); continue; }
            switch(o){ case NOP: Go(i,s.Cell,s.Mode,0,s.Win,s.WL,s.Ctx,s.Back,0,0); break; case HALT: giveUp=true; return; case RNUM: break; // 입력이 끝났으니 오류
                case RCHR: Push(Sym(-1),s.Win,s.WL,1); break; case POP: Go(i,s.Cell,s.Mode,0,w1,s.WL-1,s.Ctx,s.Back,-1,0); break;
                case BR: Go(i,s.Cell,s.Mode,a==E?1:0,w1,s.WL-1,s.Ctx,s.Back,-1,0); break;
                case PNUM: case PCHR: if(a<lowS&&a-E<10&&!(o==PNUM&&a-E>=0)&&!(o==PNUM)) break; giveUp=true; return; // 작은 값은 옳은 출력 글자가 될 수 없다
                case DUP: if(s.WL>=11){giveUp=true;return;} Go(i,s.Cell,s.Mode,0,s.Win<<5|(uint)a,s.WL+1,s.Ctx,s.Back,1,0); break;
                case SWAP: Go(i,s.Cell,s.Mode,0,w2<<10|(ulong)a<<5|(uint)b2,s.WL,s.Ctx,s.Back,0,0); break;
                default: Bin(o,b2,a); if(giveUp) return; foreach(int v in outs.ToArray()) Push(v,w2,s.WL-2,-1); break; } } }
}
