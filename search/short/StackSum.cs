using static Ops; using System.Numerics;
// 입력이 끝난 뒤 스택 하나만 쓰는 실행. (제어 상태, 맨 위 값) 에서 시작해 그 아래 원소가 필요해질 때까지의 결과와 걸음 수를 외워 둔다.
public sealed class StackSum { readonly Search2 S; public StackSum(Search2 s){S=s;}
    const long INF=1L<<60; enum K{Need,Event,Never,Fail} // Need: 아래 원소가 필요함, Event: 갈림길, Never: 끝나지 않음, Fail: 다룰 수 없음
    readonly record struct R(K Kind,int Cell,int Mode,bool Has,long V,long Steps);
    readonly Dictionary<(int,int,long),R> memo=new(); readonly HashSet<(int,int,long)> busy=new(); int sel,depth,work;
    static long Add(long a,long b)=> Math.Min(INF,a+b);
    // 명령 하나. L 에 원소가 모자라면 0, 실행했으면 1, 갈림길 2, 못 다룸 3. bottom: L 이 스택 전체
    int Do(ref int cell,ref int mode,List<long> L,bool bottom){ ulong d=S.Dom[cell]; int nn=L.Count; int act=-1; long val=0; if(S.Src0[cell]<0) return 2; long a=nn>0?L[nn-1]:0,b=nn>1?L[nn-2]:0;
        if(!bottom) for(ulong t=d;t!=0;t&=t-1) if(Search2.Need(BitOperations.TrailingZeroCount(t))>nn) return 0;
        for(ulong t=d;t!=0;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); if(S.SkipFresh(o,Search2.Need(o),bottom?nn:1<<20)) continue; int x; long y=0; if(Search2.Need(o)>nn) x=1; else if(o>=MOV) return 2; else if(o>=SEL){ if(o!=SEL+sel) return 2; x=0; } else if(o>=PUSH){ x=4; y=o-PUSH; }
            else switch(o){ case NOP: x=0; break; case RCHR: x=4; y=-1; break; case POP: x=8; break; case BR: x=a!=0?8:9; break; case DUP: x=5; break; case SWAP: x=13; break; case HALT: case RNUM: case PNUM: case PCHR: return 2; default: if((o==DIV||o==MOD)&&a==0) return 2; x=12; y=Search2.Bin(o,b,a); break; }
            if(act<0){act=x;val=y;} else if(act!=x||val!=y) return 2; }
        if(act<0) return 3; int f=0; void Pop()=>L.RemoveAt(L.Count-1);
        switch(act){ case 1: f=1; break; case 4: L.Add(val); break; case 8: Pop(); break; case 9: Pop(); f=1; break; case 5: L.Add(a); break; case 13: Pop();Pop();L.Add(a);L.Add(b); break; case 12: Pop();Pop();L.Add(val); break; }
        int src=0; return S.Step(ref cell,ref mode,ref src,f)==0?1:2; }
    R Sum(int cell,int mode,long x){ var key=(cell,mode,x); if(memo.TryGetValue(key,out var r)) return r; if(busy.Contains(key)) return new R(K.Never,0,0,false,0,0); if(++work>400000||depth>20000) return new R(K.Fail,0,0,false,0,0);
        busy.Add(key); depth++; r=Body(cell,mode,x); depth--; busy.Remove(key); if(r.Kind!=K.Fail) memo[key]=r; return r; }
    R Body(int cell,int mode,long x){ var L=new List<long>{x}; long st=0; for(int n=0;n<100000;n++){
            if(L.Count>=2){ var r=Sum(cell,mode,L[^1]); st=Add(st,r.Steps); if(r.Kind!=K.Need) return r with{Steps=st}; L.RemoveAt(L.Count-1); if(r.Has) L.Add(r.V); cell=r.Cell; mode=r.Mode; }
            int z=Do(ref cell,ref mode,L,false); if(z==0) return L.Count>1?new R(K.Fail,0,0,false,0,st):new R(K.Need,cell,mode,L.Count==1,L.Count==1?L[0]:0,st); if(z==2) return new R(K.Event,0,0,false,0,st); if(z==3) return new R(K.Fail,0,0,false,0,st); st=Add(st,1); if(L.Count>8) return new R(K.Fail,0,0,false,0,st); }
        return new R(K.Fail,0,0,false,0,st); }
    // 1: 1조 걸음 안에 갈림길에 닿지 않음, 3: 끝나지 않음, 0: 모름
    public int Run(Conf c){ sel=c.Sel; if(sel==Q||sel==P||c.In<S.Tests[S.CurTest].In.Length) return 0; memo.Clear();busy.Clear();depth=0;work=0; var L=new List<long>(); for(int i=0;i<c.Hi[sel];i++) L.Add(c.S[sel][i]); int cell=c.Cell,mode=c.Mode; long st=0;
        for(int n=0;n<20000;n++){ if(st>Affine.TLIM) return 1; if(L.Count>=1){ var r=Sum(cell,mode,L[^1]); st=Add(st,r.Steps); if(st>Affine.TLIM&&r.Kind!=K.Fail) return 1; if(r.Kind==K.Never) return 3; if(r.Kind!=K.Need) return 0; L.RemoveAt(L.Count-1); if(r.Has) L.Add(r.V); cell=r.Cell; mode=r.Mode; }
            int z=Do(ref cell,ref mode,L,true); if(z!=1) return 0; st=Add(st,1); }
        return 0; } }
