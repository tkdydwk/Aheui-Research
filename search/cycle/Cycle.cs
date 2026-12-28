using System.Numerics;
// 큐 단계에서 `ㅊ` 이 늘 0 이 아닌 값을 볼 때의 순환을 모두 센다.
// 글자: B=ㅊ R=밯 A=다 D=ㅃ S=상. 가로줄과 세로줄의 가능한 구조를 비트집합으로 들고 가며 거른다(느슨한 조건).
static class Cycle {
  const string CE="BRADS"; const int N=5;
  static List<int[]> succ=new(); // 한 구조: [cell*4 + (dir01)*1 + (spd-1)*2] -> target, dir01: 0 앞(→/↓) 1 뒤
  static int W; static ulong[][] bs; // bs[cell*4+k][t]
  static void Build(){
    var perm=new List<List<List<int>>>();
    void Rec(int i,List<List<int>> ls){ if(i==N){ perm.Add(ls.Select(l=>l.ToList()).ToList()); return; }
      for(int k=0;k<ls.Count;k++) for(int p=0;p<=ls[k].Count;p++){ ls[k].Insert(p,i); Rec(i+1,ls); ls[k].RemoveAt(p);} ls.Add(new(){i}); Rec(i+1,ls); ls.RemoveAt(ls.Count-1); }
    Rec(0,new());
    var seen=new HashSet<string>();
    foreach(var ls in perm) for(int par=0;par<1<<N;par++) for(int e=0;e<1<<(2*ls.Count);e++){
      // 줄마다: 앞으로 두 칸 넘어갈 때 도착하는 홀짝(가로는 0, 세로는 자유), 뒤로 넘어갈 때 홀짝
      var a=new int[N*4]; Array.Fill(a,-1);
      for(int k=0;k<ls.Count;k++){ var l=ls[k]; int m=l.Count; int pf=e>>(2*k)&1, pb=e>>(2*k+1)&1;
        for(int j=0;j<m;j++){ int c=l[j]; a[c*4]=l[(j+1)%m]; a[c*4+1]=l[(j+m-1)%m]; int pc=par>>c&1; int t=-1;
          for(int q=j+1;q<m;q++) if((par>>l[q]&1)==pc){t=l[q];break;} if(t<0) for(int q=0;q<m;q++) if((par>>l[q]&1)==pf){t=l[q];break;} a[c*4+2]=t; t=-1;
          for(int q=j-1;q>=0;q--) if((par>>l[q]&1)==pc){t=l[q];break;} if(t<0) for(int q=m-1;q>=0;q--) if((par>>l[q]&1)==pb){t=l[q];break;} a[c*4+3]=t; } }
      if(seen.Add(string.Join(",",a))) succ.Add(a); }
    W=(succ.Count+63)/64; bs=new ulong[N*4*N][]; for(int i=0;i<bs.Length;i++) bs[i]=new ulong[W];
    for(int i=0;i<succ.Count;i++) for(int k=0;k<N*4;k++) if(succ[i][k]>=0) bs[k*N+succ[i][k]][i>>6]|=1UL<<(i&63);
  }
  static (int,int) Turn(int v,int d,int s){ // d: 0→ 1↓ 2← 3↑
    if(v<8) return (v%4,1+v/4); if(v==8) return ((d&1)==0?d:d^2,s); if(v==9) return (d^2,s); return ((d&1)==0?d^2:d,s); }
  static int[] vow={-1,-1,-1,-1,-1}; static int[,] nx=new int[N,8]; static ulong[][] hs=new ulong[80][]; static char[] path=new char[80]; static bool[] on=new bool[N*8];
  static Dictionary<string,HashSet<string>> res=new(); static long nodes; static int s0,d0; static int[] cnt=new int[N]; static Dictionary<string,int> cntall=new();
  static ulong[][] pool=new ulong[400][];
  static long budgetEnd;
  static void Walk(int dep,int c,int d,int s,int hi,int vi){ // hi,vi: pool 번호
    nodes++; if(Environment.TickCount64>budgetEnd) return;
    if(dep>0&&c==0&&d==d0&&s==s0){ int b=cnt[0],r=cnt[1],a=cnt[2],D=cnt[3];
      if(b>0&&r>0&&a>0&&r+D-a-b>=1&&D<=2*a+b-1){ var w=new string(path,0,dep); var w2=w.Replace("S",""); string m=w2; for(int i=1;i<w2.Length;i++){ var q=w2[i..]+w2[..i]; if(string.CompareOrdinal(q,m)<0) m=q; }
        if(!res.TryGetValue(m,out var h)) res[m]=h=new(); h.Add(string.Join(",",vow)+":"+w); } return; }
    int key=c*8+d+4*(s-1); if(on[key]) return; on[key]=true; path[dep]=CE[c]; cnt[c]++;
    int v0=vow[c]; for(int v=v0>=0?v0:0; v<(v0>=0?v0+1:11); v++){ vow[c]=v; var (d2,s2)=Turn(v,d,s); int o=d2+4*(s2-1);
      int t0=nx[c,o]; bool vert=(d2&1)==1; int src=vert?vi:hi; int k=c*4+(d2>>1)+2*(s2-1);
      for(int t=t0>=0?t0:0;t<(t0>=0?t0+1:N);t++){ int nh=hi,nv=vi; if(t0<0){ int ni=2*dep+2+(0); var P0=pool[ni]??=new ulong[W]; var S=pool[src]; var Q=bs[k*N+t]; ulong any=0; for(int z=0;z<W;z++) any|=P0[z]=S[z]&Q[z]; if(any==0) continue; if(vert) nv=ni; else nh=ni; nx[c,o]=t; }
        Walk(dep+1,t,d2,s2,nh,nv); if(t0<0) nx[c,o]=-1; } }
    vow[c]=v0; cnt[c]--; on[key]=false; }
  public static void List(int sec,int speed,string file){ Build(); Console.WriteLine($"줄 구조 {succ.Count}"); budgetEnd=Environment.TickCount64+sec*1000L;
    for(int i=0;i<N;i++) for(int j=0;j<8;j++) nx[i,j]=-1; pool[0]=new ulong[W]; for(int i=0;i<succ.Count;i++) pool[0][i>>6]|=1UL<<(i&63);
    // 가로에서 앞으로 넘어갈 때 홀짝은 늘 짝이지만 여기서는 자유로 둔다(느슨)
    foreach(int s in new[]{speed}){ s0=s; d0=0; Walk(0,0,0,s,0,0); Console.WriteLine($"s={s} nodes {nodes} 낱말 {res.Count} 끊김 {Environment.TickCount64>budgetEnd}"); }
    File.WriteAllLines(file,res.OrderBy(k=>k.Key.Length).ThenBy(k=>k.Key,StringComparer.Ordinal).Select(kv=>$"{kv.Key} {kv.Value.Count}")); }
}
