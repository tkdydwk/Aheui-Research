using static Ops;
// 탐색기와 코드를 공유하지 않는 실행기 (Lean 정의를 글자 그대로 옮김). 모음: 0-7 방향, 8 유지 9 ㅡ 10 ㅢ 11 ㅣ
public static class Brute {
    [ThreadStatic] public static string Got; [ThreadStatic] public static int SeenCells; [ThreadStatic] public static List<(int,int)> Path; // 지나간 (글자, 실패 여부)
    public static bool? Run(int[] len,int[] op,int[] vow,Test t,int budget){ Got=null; int seen=0;
        int H=len.Length, mc=len.Max(); var baseIx=new int[H]; for(int i=1;i<H;i++) baseIx[i]=baseIx[i-1]+len[i-1];
        var sto=new List<long>[8]; for(int i=0;i<8;i++) sto[i]=new(); // 머리 = 0번
        long last=0; int sel=0,ip=0; var o2=new System.Text.StringBuilder(); string want=t.Out==null?null:new string(t.Out); int r=0,c=0; string d="down"; int s=1;
        void Ins(int i,long v){ if(i==Q) sto[i].Add(v); else sto[i].Insert(0,v); }
        void PushM(int i,long v){ Ins(i,v); if(i==P) last=v; }
        for(int step=0;step<budget;step++){
            bool cellOk=r<H&&c<len[r]; bool fwd=true; int o=cellOk?op[baseIx[r]+c]:NOP; var S=sto[sel]; if(cellOk) seen|=1<<(baseIx[r]+c);
            if(o==HALT){ if(cellOk&&Path!=null) Path.Add((baseIx[r]+c,0)); var z=o2.ToString(); Got=z; SeenCells=System.Numerics.BitOperations.PopCount((uint)seen); if(want==null) return true; return z==want||(want.Length==z.Length+1&&want.StartsWith(z)); }
            if(o>=ADD&&o<=CMP){ if(S.Count<2) fwd=false; else { long a=S[0],b=S[1],v; if((o==DIV||o==MOD)&&a==0) return false; 
                System.Numerics.BigInteger A=a,B=b; System.Numerics.BigInteger q=0; if(a!=0){ q=System.Numerics.BigInteger.Divide(B,A); if(q*A!=B&&(B.Sign*A.Sign<0)) q-=1; }
                var x=o==ADD?B+A:o==MUL?B*A:o==SUB?B-A:o==DIV?q:o==MOD?B-q*A:(a<=b?1:0); v=(long)(ulong)(x&ulong.MaxValue); S.RemoveRange(0,2); Ins(sel,v);} }
            else if(o==BR){ if(S.Count==0) fwd=false; else { fwd=S[0]!=0; S.RemoveAt(0);} }
            else if(o==POP){ if(S.Count==0) fwd=false; else S.RemoveAt(0); }
            else if(o==PNUM){ if(S.Count==0) fwd=false; else { o2.Append(S[0].ToString()); S.RemoveAt(0);} }
            else if(o==PCHR){ if(S.Count==0) fwd=false; else { long a=S[0]; o2.Append(a>=0&&a<0xD800?((char)a).ToString():"\uFFFD"); S.RemoveAt(0);} }
            else if(o==RNUM){ string I=new string(t.In).Substring(ip); int k=0; bool neg=I.StartsWith("-"); if(neg) k=1; int k0=k; while(k<I.Length&&char.IsAsciiDigit(I[k])) k++; if(k==k0) return false; long v=long.Parse(I.Substring(k0,k-k0)); if(k<I.Length&&" \t\n".Contains(I[k])) k++; ip+=k; PushM(sel,neg?-v:v); }
            else if(o==RCHR){ PushM(sel,ip<t.In.Length?t.In[ip++]:-1); }
            else if(o==DUP){ if(S.Count==0) fwd=false; else S.Insert(0,sel==P?last:S[0]); }
            else if(o==SWAP){ if(S.Count<2) fwd=false; else (S[0],S[1])=(S[1],S[0]); }
            else if(o>=MOV){ if(S.Count==0) fwd=false; else { long a=S[0]; S.RemoveAt(0); PushM(o-MOV,a);} }
            else if(o>=SEL) sel=o-SEL; else if(o>=PUSH) PushM(sel,o-PUSH);
            if(want==null){ if(o2.Length>6) return false; } else if(!want.StartsWith(o2.ToString())) return false;
            if(cellOk){ int v=vow[baseIx[r]+c]; string[] nm={"right","left","up","down"};
                if(v<8){ d=nm[v&3]; s=v>=4?2:1; } else if(v==9){ d=d=="up"?"down":d=="down"?"up":d; } else if(v==10) d=Rev(d); else if(v==11) d=d=="left"?"right":d=="right"?"left":d; }
            if(cellOk&&Path!=null) Path.Add((baseIx[r]+c,fwd?0:1)); if(!fwd) d=Rev(d);
            if(d=="right") c=mc<c+s?0:c+s;
            else if(d=="left") c=c<s?Math.Max(0,(r<H?len[r]:0)-1):c-s;
            else if(d=="down"){ if(H<=r+s){ int i=0; while(i<H&&c>=len[i]) i++; r=i; } else r+=s; }
            else { if(r<s){ int i=H-1; while(i>=0&&c>=len[i]) i--; r=Math.Max(0,i); } else r-=s; }
        }
        return null;
    }
    static string Rev(string d)=> d=="up"?"down":d=="down"?"up":d=="left"?"right":"left";
}
