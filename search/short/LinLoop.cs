using static Ops; using System.Numerics;
// 저장 개수가 그대로인 순환에서 한 회차가 값들의 일차 변환(mod 2^64)일 때, 차가 0 을 만나는 가장 이른 회차를 찾는다.
// k 회차의 검사값이 2^j 로 나누어떨어지는 k 를 j=1,2,... 로 한 자리씩 좁힌다. 1조 걸음 안에 없으면 true.
public sealed class LinLoop { readonly Search2 S; public LinLoop(Search2 s){S=s;} int n; public string Why;
    ulong[] C(ulong c){ var r=new ulong[n+1]; r[n]=c; return r; } bool IsC(ulong[] a){ for(int i=0;i<n;i++) if(a[i]!=0) return false; return true; }
    static ulong[] Lin(ulong[] a,ulong x,ulong[] b,ulong y){ var r=new ulong[a.Length]; for(int i=0;i<r.Length;i++) r[i]=unchecked(a[i]*x+b[i]*y); return r; }
    ulong[,] Mul(ulong[,] a,ulong[,] b){ int d=n+1; var r=new ulong[d,d]; for(int i=0;i<d;i++) for(int k=0;k<d;k++) if(a[i,k]!=0) for(int j=0;j<d;j++) unchecked{ r[i,j]+=a[i,k]*b[k,j]; } return r; }
    ulong[] App(ulong[,] a,ulong[] v){ int d=n+1; var r=new ulong[d]; for(int i=0;i<d;i++) for(int j=0;j<d;j++) unchecked{ r[i]+=a[i,j]*v[j]; } return r; }
    static ulong Dot(ulong[] a,ulong[] v){ ulong s=0; for(int i=0;i<v.Length;i++) unchecked{ s+=a[i]*v[i]; } return s; }
    // 시작점에 따라 변환이 뒤집을 수 없게 되기도 하므로, 몇 걸음씩 더 나아간 자리에서도 해 본다
    public bool Slow(Conf c){ for(int off=0;off<40;off++) if(From(c,off)) return true; return false; }
    bool From(Conf c,int off){ bool eof=c.In>=S.Tests[S.CurTest].In.Length; int sel=c.Sel; if(sel==P) return false; var init=new List<ulong>(); for(int i=sel==Q?c.Lo[Q]:0;i<c.Hi[sel];i++) init.Add((ulong)c.S[sel][i]); int cell=c.Cell,mode=c.Mode,src=c.Src,p=0; var v=new List<ulong[]>(); var tests=new List<ulong[]>();
        n=0; foreach(var x in init) v.Add(C(x)); for(int i=0;i<off;i++) if(v.Count>40||!One()) return false; init=v.Select(x=>x[0]).ToList(); int c0=cell,m0=mode;
        n=init.Count; if(n==0||n>8) return false; var con=new bool[n]; Again:
        v.Clear(); tests.Clear(); cell=c0; mode=m0; p=0; for(int i=0;i<n;i++){ var e=new ulong[n+1]; if(con[i]) e[n]=init[i]; else e[i]=1; v.Add(e); }
        do{ if(++p>400||!One()) return false; }while(cell!=c0||mode!=m0||v.Count!=n);
        // 회차마다 같은 상수로 돌아오는 자리는 상수로 두고 다시 푼다. 그 자리의 행은 단위 벡터로 둔다
        bool nw=false; for(int i=0;i<n;i++) if(IsC(v[i])){ if(v[i][n]!=init[i]){ if(con[i]) return false; continue; } if(!con[i]){ con[i]=true; nw=true; } } else if(con[i]) return false; if(nw) goto Again;
        for(int i=0;i<n;i++) if(con[i]){ v[i]=new ulong[n+1]; v[i][i]=1; }
        if(tests.Count==0) return true; int D=n+1; var M=new ulong[D,D]; for(int i=0;i<n;i++) for(int j=0;j<D;j++) M[i,j]=v[i][j]; M[n,n]=1; var v0=new ulong[D]; for(int i=0;i<n;i++) v0[i]=init[i]; v0[n]=1;
        long KM=Affine.TLIM/p+1; var pw=new ulong[44][,]; pw[0]=M; for(int i=1;i<44;i++) pw[i]=Mul(pw[i-1],pw[i-1]); ulong[] At(long k){ var r=v0; for(int i=0;i<44;i++) if((k>>i&1)!=0) r=App(pw[i],r); return r; }
        bool Id(ulong[,] X,ulong mask){ for(int i=0;i<D;i++) for(int j=0;j<D;j++) if((X[i,j]&mask)!=(i==j?1UL:0)) return false; return true; }
        long P0=1; var T=M; while(!Id(T,1)){ if(++P0>5000) return false; T=Mul(T,M); } // T = M^P0 = 단위 (mod 2)
        foreach(var l in tests){ var X=T; long per=P0; var cand=new List<long>(); for(long k=0;k<per;k++) if((Dot(l,At(k))&1)==0) cand.Add(k);
            for(int j=2;j<=64&&cand.Count>0;j++){ ulong mask=j==64?ulong.MaxValue:(1UL<<j)-1; if(!Id(X,mask)){ int m=cand.Count; for(int i=0;i<m;i++) if(cand[i]+per<KM) cand.Add(cand[i]+per); X=Mul(X,X); if(per<=KM) per*=2; if(!Id(X,mask)) return false; }
                cand=cand.Where(k=>(Dot(l,At(k))&mask)==0).ToList(); if(cand.Count>20000) return false; }
            if(cand.Count>0) return false; } // 1조 걸음 안에 실제로 0 이 된다
        return true;
        bool One(){ ulong d=S.Dom[cell]; int nn=v.Count; if(S.Src0[cell]<0||nn>40) return false; int act=-1; ulong[] val=null; var a=nn>0?(sel==Q?v[0]:v[nn-1]):null; var b=nn>1?(sel==Q?v[1]:v[nn-2]):null;
            for(ulong t=d;t!=0;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); if(S.SkipFresh(o,Search2.Need(o),nn)) continue; int x; ulong[] y=null; if(Search2.Need(o)>nn) x=1; else if(o>=MOV) return false; else if(o>=SEL){ if(o!=SEL+sel) return false; x=0; } else if(o>=PUSH){ x=4; y=C((ulong)(o-PUSH)); }
                else switch(o){ case NOP: x=0; break; case RCHR: if(!eof) return false; x=4; y=C(ulong.MaxValue); break; case POP: x=8; break; case BR: if(IsC(a)) x=a[n]==0?9:8; else { x=8; tests.Add(a); } break; case DUP: x=5; break; case SWAP: x=13; break;
                    case ADD: x=12; y=Lin(b,1,a,1); break; case SUB: x=12; y=Lin(b,1,a,ulong.MaxValue); break; case MUL: x=12; if(IsC(a)) y=Lin(b,a[n],b,0); else if(IsC(b)) y=Lin(a,b[n],a,0); else return false; break; default: return false; }
                if(act<0){act=x;val=y;} else if(act!=x||(val==null)!=(y==null)||(y!=null&&!y.AsSpan().SequenceEqual(val))) return false; }
            if(act<0) return false; int f=0; void Pop(){ if(sel==Q) v.RemoveAt(0); else v.RemoveAt(v.Count-1); }
            switch(act){ case 1: f=1; break; case 4: v.Add(val); break; case 8: Pop(); break; case 9: Pop(); f=1; break; case 5: if(sel==Q) v.Insert(0,a); else v.Add(a); break; case 13: Pop();Pop(); if(sel==Q){ v.Insert(0,a); v.Insert(0,b); } else { v.Add(a); v.Add(b); } break; case 12: Pop();Pop();v.Add(val); break; }
            if(S.Step(ref cell,ref mode,ref src,f)!=0) return false; return true; } } }
