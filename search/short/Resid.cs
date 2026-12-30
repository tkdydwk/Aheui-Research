using static Ops; using System.Numerics;
// 모든 값을 2^m 으로 나눈 나머지만으로 흉내 낸다. 덧셈·뺄셈·곱셈은 2^64 에서 넘쳐도 나머지가 맞는다.
// 나머지가 0 이 아니면 값도 0 이 아니다. 갈림이 불확실해지기 전에 같은 상태가 되풀이되면 영영 끝나지 않는다.
public sealed class Resid { readonly Search2 S; public Resid(Search2 s){S=s;}
    public bool Never(Conf c){ int tot=0; for(int i=0;i<8;i++) tot+=c.Hi[i]-(i==Q?c.Lo[Q]:0); if(tot>40) return false; for(int m=1;m<=8;m++) if(One(c,(1L<<m)-1)) return true; return false; }
    bool One(Conf c,long K){ bool eof=c.In>=S.Tests[S.CurTest].In.Length; int sel=c.Sel; var v=new List<long>(); for(int i=sel==Q?c.Lo[Q]:0;i<c.Hi[sel];i++) v.Add(c.S[sel][i]&K); if(sel==P) return false; int cell=c.Cell,mode=c.Mode,src=c.Src; string key=null; long next=64;
        for(int n=0;n<6000;n++){ string k=null; string Key()=> cell+","+mode+":"+string.Join(" ",v); if(n==next||n==0){ key=Key(); next=Math.Max(64,next*2); } else if((k=Key())==key) return true;
            ulong d=S.Dom[cell]; int nn=v.Count; if(S.Src0[cell]<0||nn>60) return false; int act=-1; long val=0; long a=nn>0?(sel==Q?v[0]:v[nn-1]):0,b=nn>1?(sel==Q?v[1]:v[nn-2]):0;
            for(ulong t=d;t!=0;t&=t-1){ int o=BitOperations.TrailingZeroCount(t); if(S.SkipFresh(o,Search2.Need(o),nn)) continue; int x; long y=0; if(Search2.Need(o)>nn) x=1; else if(o>=MOV) return false; else if(o>=SEL){ if(o!=SEL+sel) return false; x=0; } else if(o>=PUSH){ x=4; y=(o-PUSH)&K; }
                else switch(o){ case NOP: x=0; break; case RCHR: if(!eof) return false; x=4; y=K; break; case POP: x=8; break; case BR: if(a==0) return false; x=8; break; case DUP: x=5; break; case SWAP: x=13; break; case ADD: x=12; y=(b+a)&K; break; case SUB: x=12; y=(b-a)&K; break; case MUL: x=12; y=(b*a)&K; break; default: return false; }
                if(act<0){act=x;val=y;} else if(act!=x||val!=y) return false; }
            if(act<0) return false; int f=0; void Pop(){ if(sel==Q) v.RemoveAt(0); else v.RemoveAt(v.Count-1); }
            switch(act){ case 1: f=1; break; case 4: v.Add(val); break; case 8: Pop(); break; case 5: if(sel==Q) v.Insert(0,a); else v.Add(a); break; case 13: Pop();Pop(); if(sel==Q){ v.Insert(0,a); v.Insert(0,b); } else { v.Add(a); v.Add(b); } break; case 12: Pop();Pop();v.Add(val); break; }
            if(S.Step(ref cell,ref mode,ref src,f)!=0) return false; }
        return false; } }
