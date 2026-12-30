using System.Numerics;
// 실제 격자가 반드시 지키는 조건. 방향 이름 x: 0 오른쪽, 1 왼쪽, 2 위, 3 아래, +4 두 칸. x^1 은 반대.
public sealed class Geo {
    readonly int n; readonly Dictionary<(ulong,ulong),bool> memo=new(); readonly int[] pr,pc,loc,mem; readonly int[] fa,fx,fb; int nf;
    public Geo(int n){ this.n=n; pr=new int[n];pc=new int[n];loc=new int[n];mem=new int[n];fa=new int[8*n+8];fx=new int[8*n+8];fb=new int[8*n+8]; }
    public void Clear()=>nf=0; public void Add(int a,int x,int b){ fa[nf]=a;fx[nf]=x;fb[nf++]=b; }
    static int Find(int[] p,int a){ while(p[a]!=a) a=p[a]; return a; }
    public bool Ok(){ for(int i=0;i<n;i++) pr[i]=pc[i]=i;
        for(int i=0;i<nf;i++){ var p=(fx[i]&2)==0?pr:pc; int a=Find(p,fa[i]),b=Find(p,fb[i]); if(a!=b) p[Math.Max(a,b)]=Math.Min(a,b); }
        for(int i=0;i<n;i++){ pr[i]=pr[pr[i]==i?i:Find(pr,i)]; pc[i]=pc[pc[i]==i?i:Find(pc,i)]; pr[i]=Find(pr,i); pc[i]=Find(pc,i); }
        for(int i=0;i<n;i++) for(int j=0;j<i;j++) if(pr[i]==pr[j]&&pc[i]==pc[j]) return false; // 같은 가로줄이면서 같은 세로줄인 서로 다른 글자
        return Lines(pr,0)&&Lines(pc,2); }
    bool Lines(int[] p,int ax){ for(int r=0;r<n;r++){ if(p[r]!=r) continue; int k=0; for(int i=r;i<n;i++) if(p[i]==r) loc[i]=k++; ulong lo=(ulong)k,hi=0; int cnt=0;
            for(int i=0;i<nf;i++){ if((fx[i]&2)!=ax||p[fa[i]]!=r) continue; int bit=loc[fa[i]]*12+((fx[i]&1)+((fx[i]&4)>>1))*3; ulong v=(ulong)loc[fb[i]]+0; // 3비트 값 0..6, 있음 표시는 따로
                int at=bit; ulong z=v+1; if(at<48){ ulong cur=lo>>(at+4)&7; if(cur!=0&&cur!=z) return false; lo|=z<<(at+4); } else { at-=48; ulong cur=hi>>at&7; if(cur!=0&&cur!=z) return false; hi|=z<<at; } cnt++; }
            if(cnt<2) { if(cnt==1&&k==1) { } if(cnt==0) continue; }
            if(!memo.TryGetValue((lo,hi),out bool ok)) memo[(lo,hi)]=ok=Feas(k,lo,hi); if(!ok) return false; }
        return true; }
    static int Get(ulong lo,ulong hi,int a,int y){ int at=a*12+y*3; return (int)((at<48?lo>>(at+4):hi>>(at-48))&7)-1; } // y: 0 앞1 1 뒤1 2 앞2 3 뒤2
    // 한 줄에 글자 k 개를 놓는 순서와 홀짝, 되감은 뒤 시작 칸의 홀짝을 모두 해 본다
    public static bool Feas(int k,ulong lo,ulong hi){ var o=new int[k]; var used=0; bool two=false; for(int a=0;a<k;a++) if(Get(lo,hi,a,2)>=0||Get(lo,hi,a,3)>=0) two=true;
        bool Leaf(){ for(int i=0;i<k;i++){ int f=Get(lo,hi,o[i],0),b=Get(lo,hi,o[i],1); if(f>=0&&o[(i+1)%k]!=f) return false; if(b>=0&&o[(i+k-1)%k]!=b) return false; }
            if(!two) return true;
            for(int par=0;par<1<<k;par++) for(int pf=0;pf<2;pf++) for(int pl=0;pl<2;pl++){ bool ok=true;
                for(int i=0;ok&&i<k;i++){ int f=Get(lo,hi,o[i],2),b=Get(lo,hi,o[i],3); int me=par>>i&1;
                    if(f>=0){ int j=i+1; while(j<k&&(par>>j&1)!=me) j++; if(j==k){ j=0; while(j<k&&(par>>j&1)!=pf) j++; } if(j==k||o[j]!=f) ok=false; }
                    if(ok&&b>=0){ int j=i-1; while(j>=0&&(par>>j&1)!=me) j--; if(j<0){ j=k-1; while(j>=0&&(par>>j&1)!=pl) j--; } if(j<0||o[j]!=b) ok=false; } }
                if(ok) return true; }
            return false; }
        bool Rec(int i){ if(i==k) return Leaf(); for(int a=0;a<k;a++){ if((used>>a&1)!=0) continue; if(i>0){ int f=Get(lo,hi,o[i-1],0),b=Get(lo,hi,a,1); if(f>=0&&f!=a||b>=0&&b!=o[i-1]) continue; } o[i]=a; used|=1<<a; if(Rec(i+1)) return true; used&=~(1<<a); } return false; }
        return Rec(0); }
}
