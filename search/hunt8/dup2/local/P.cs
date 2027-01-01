using System.Diagnostics;
// 0 S 1 R 2 C 3 T 4 D 5 E. 방향은 필요할 때만 정한다.
// 나가는 자리: 방향을 모르는 글자 a 는 (a, 부호), 아는 글자는 (a, 방향 d*2+s). 번호 e = a*10 + (0..7 방향 | 8 앞 9 뒤)
unsafe struct G {
  public fixed sbyte dir[6];  // 처음 나간 방향 d*2+s, -1 모름
  public fixed sbyte en[6];   // 처음 들어온 자리의 번호, -1 아직 안 들름, -2 모르는 곳에서 옴
  public fixed sbyte kind[6]; // 0 모름 1 정해짐 2 미끄러짐
  public fixed sbyte fl[12]; public fixed sbyte nx[60]; public fixed byte row[6]; public fixed byte col[6]; public fixed byte last[60];
  public int z,r0; public fixed short hz[40]; public fixed byte hr[40],hp[40]; public int zp; public int axes,lp,cf,fr,nk,pass,lets,reads,nh; public fixed short hist[40]; public fixed byte hl[40]; public fixed byte word[200]; public int wl; }
unsafe class W { public long leaves,nodes,surv,deep,empt,loops,infeas; public long[] byrd=new long[40]; public static int RMAX=14; public int nc; public List<string> ex=new();
  Dictionary<(ulong,ulong),bool> memo=new(); G mark; int mk=-1; long ids; public static double LIM=1e9; public static Stopwatch SW=Stopwatch.StartNew(); public bool cut;
  bool LineOk(ref G g,int i0,bool rowm){ Span<int> mem=stackalloc int[6]; Span<int> inv=stackalloc int[6]; int k=0; for(int i=0;i<6;i++){inv[i]=-1; if(rowm?g.row[i]==g.row[i0]:g.col[i]==g.col[i0]){inv[i]=k;mem[k++]=i;}}
    Span<int> c=stackalloc int[24]; int ax=rowm?0:4; ulong lo=(ulong)k,hi=0; for(int i=0;i<k;i++)for(int e=0;e<4;e++){int b=g.nx[mem[i]*10+ax+e];int v=b<0?-1:inv[b];c[i*4+e]=v;ulong x=(ulong)(v+1);int p=i*4+e;if(p<14)lo=lo*8+x;else hi=hi*8+x;}
    if(memo.TryGetValue((lo,hi),out bool res))return res; Span<int> ord=stackalloc int[6]; res=Perm(c,k,0,0,ord); memo[(lo,hi)]=res; return res; }
  static bool Perm(Span<int> c,int k,int n,int used,Span<int> ord){ if(n==k){ for(int i=0;i<k;i++){int x=ord[i]; if(c[x*4]>=0&&c[x*4]!=ord[(i+1)%k])return false; if(c[x*4+2]>=0&&c[x*4+2]!=ord[(i+k-1)%k])return false;}
      for(int m=0;m<(2<<k);m++){int w=m>>k&1;bool ok=true;for(int i=0;i<k&&ok;i++){int x=ord[i],t=c[x*4+1];if(t>=0){int j;for(j=i+1;j<k;j++)if((m>>j&1)==(m>>i&1))break;if(j==k){for(j=0;j<k;j++)if((m>>j&1)==0)break;}ok=j<k&&ord[j]==t;}t=c[x*4+3];if(ok&&t>=0){int j;for(j=i-1;j>=0;j--)if((m>>j&1)==(m>>i&1))break;if(j<0){for(j=k-1;j>=0;j--)if((m>>j&1)==w)break;}ok=j>=0&&ord[j]==t;}}if(ok)return true;} return false; }
    for(int x=0;x<k;x++)if((used>>x&1)==0){if(n>0){int y=ord[n-1];if(c[y*4]>=0&&c[y*4]!=x)continue;if(c[x*4+2]>=0&&c[x*4+2]!=y)continue;}ord[n]=x;if(Perm(c,k,n+1,used|1<<x,ord))return true;}return false;}
  bool Link(ref G g,int a,int v,int b){ int old=g.nx[a*10+v]; if(old>=0) return old==b; bool rowm=v<4; if(a!=b){ fixed(byte* r=g.row) fixed(byte* cc=g.col){ byte* m=rowm?r:cc; byte* o=rowm?cc:r; if(m[a]!=m[b]){byte x=m[a],y=m[b];for(int i=0;i<6;i++)if(m[i]==y)m[i]=x;} for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(m[i]==m[j]&&o[i]==o[j])return false; } }
    g.nx[a*10+v]=(sbyte)b; if((v&1)==0){ int z=b*10+(v^2); if(g.nx[z]>=0&&g.nx[z]!=a)return false; g.nx[z]=(sbyte)a; } return LineOk(ref g,a,rowm); }
  public int maxr,maxcf,maxw; public long bclos,aclos,bopen; public Dictionary<string,int> lay=new();
  // 지금 나가는 자리 e 에서 갈 수 있는 곳이 모두 알려져 있고 그 안에서 닫혀 있는가. tb: 타 가 되돌리는 것도 본다
  static bool Closed(ref G g,int e0,bool tb){ Span<bool> seen=stackalloc bool[60]; Span<int> st=stackalloc int[64]; int n=0; st[n++]=e0;seen[e0]=true;
    while(n>0){ int e=st[--n]; int b=g.nx[e]; if(b<0)return false; for(int f=0;f<2;f++){ if(f==1&&!(b==2||(b==3&&tb)))continue; int x;
        if(g.kind[b]==2){ int v=e%10; if(v>=8)return false; int q=g.fl[b*2+(v>>2)]; if(q<0||g.dir[b]<0)return false; x=b*10+(v^(q==1?2:0)^(f==1?2:0)); }
        else { if(g.kind[b]==0&&g.en[b]!=e)return false; x=Exit(ref g,b,f==1); }
        if(!seen[x]){seen[x]=true;st[n++]=x;} } } return true; }
  void Leaf(ref G g){leaves++;byrd[Math.Min(g.pass,39)]++;}
  static string W1(ref G g){var sb=new System.Text.StringBuilder();for(int i=0;i<g.wl;i++)sb.Append("SRCTDD"[g.word[i]]);return sb.ToString();}
  // fr 맨 앞 종류, nk 그다음 (-1 모름 0 영 1 글자). 결과 0 실패 1 앞 2 뒤 9 fr 를 알아야 함 8 nk 를 알아야 함
  int Op(ref G g,int a){ bool fw=true,fresh=false; if(g.wl<199)g.word[g.wl++]=(byte)a;
    if(a>=2&&g.fr<0){g.wl--;return 9;} bool zf=g.fr==0; switch(a){ case 0:break; case 1:g.reads++;if(g.lp==1)return 0;g.lp=1;break;
      case 2: if(g.fr<0){g.wl--;return 9;} fw=g.fr==1; if(zf)g.z--; if(--g.cf==0){ if(g.fr==1)return 0; fresh=true; g.fr=g.nk; g.nk=-1; } break;
      case 3: if(g.cf>=3){g.cf-=2;g.lp=0;g.zp++;g.z+=zf?-1:1;} else if(g.cf==2){ if(g.fr<0){g.wl--;return 9;} if(g.fr==1)return 0; g.lp=0; g.zp++; g.z--; fresh=true; g.fr=g.nk; g.nk=-1; }
              else { if(g.fr<0){g.wl--;return 9;} if(g.fr==0&&g.nk<0&&LAZY==0){g.wl--;return 8;} g.z--; if(!(g.fr==1||g.nk==1))g.zp++; if(g.fr==1||g.nk==1){g.lets++;if(g.lp==1)return 0;g.lp=1;}else g.lp=0; fresh=true; g.fr=-1; g.nk=-1; } break;
      default: g.cf++; maxcf=Math.Max(maxcf,g.cf); if(zf)g.z++; if(g.cf>200)return 4; break; }
    if(g.fr==1)g.nk=0; // 붙은 두 글자는 안 됨
    if(fresh){ g.cf=1; g.pass++; maxr=Math.Max(maxr,g.reads-g.r0); g.r0=g.reads; maxw=Math.Max(maxw,g.wl); for(int i=0;i<60;i++)g.last[i]=0; }
    return (fresh?16:0)|(fw?1:2); }
  public static int LAZY=0; public long zloop,cyc,ca,cb,cb0,cab,cabr; public Dictionary<string,long> words=new();
  static int Exit(ref G g,int a,bool rev){ int v=g.dir[a]; return v<0? a*10+(rev?9:8): a*10+(rev?v^2:v); }
  // 글자 a 의 방향을 정한다. 이어지는 일은 k.
  delegate void Cont(G g);
  void Resolve(G g,int a,Cont k){ if(g.dir[a]>=0){k(g);return;} nodes++; int lim=g.axes==0?2:g.axes==1?6:8; for(int v=0;v<lim;v++){ G h=g; h.dir[a]=(sbyte)v; h.axes=Math.Max(g.axes,v>=4?2:1);
      // en 에 적힌 자리도 바꾼다
      for(int i=0;i<6;i++){ if(h.en[i]==a*10+8)h.en[i]=(sbyte)(a*10+v); else if(h.en[i]==a*10+9)h.en[i]=(sbyte)(a*10+(v^2)); }
      h.last[a*10+v]=g.last[a*10+8]; h.last[a*10+(v^2)]=g.last[a*10+9]; int n1=g.nx[a*10+8],n2=g.nx[a*10+9]; h.nx[a*10+8]=h.nx[a*10+9]=-1; if(n1>=0&&!Link(ref h,a,v,n1)){infeas++;continue;} if(n2>=0&&!Link(ref h,a,v^2,n2)){infeas++;continue;} k(h);} }
  void Leave(G g,int e){ nodes++; if(cut)return; if((nodes&4095)==0&&SW.Elapsed.TotalSeconds>LIM){cut=true;return;}
      if(g.last[e]>0&&g.last[e]<=g.cf){Leaf(ref g);return;} g.last[e]=(byte)Math.Min(g.cf,250);
      int b=g.nx[e]; if(b>=0){Enter(g,b,e);return;}
      int a=e/10,v=e%10; for(b=0;b<6;b++){ if(b==5&&g.en[4]==-1)continue; G h=g; if(v<8){ if(!Link(ref h,a,v,b)){infeas++;continue;} } else h.nx[e]=(sbyte)b; Enter(h,b,e);} }
  void Enter(G g,int b,int e){ nodes++; int o=Op(ref g,b); if(o==0){Leaf(ref g);return;} if(o==9){ for(int k=0;k<2;k++){G h=g;h.fr=k;if(k==1)h.nk=0;Enter(h,b,e);} return;} if(o==8){ for(int k=0;k<2;k++){G h=g;h.nk=k;Enter(h,b,e);} return;} if(o==4){deep++;return;} bool fresh=(o&16)!=0; o&=15; bool rev=o==2;
    if(fresh){ // 같은 자리에서 새 맨 앞을 본 적이 있는가 (칸과 방향은 아래에서 정해지므로 들어온 자리와 명령으로)
      short key=(short)((b*60+e)*6+(g.fr+1)*2+g.lp); for(int i=0;i<g.nh;i++)if(g.hist[i]==key){ if(g.hl[i]==g.lets){zloop++;leaves++;return;} int dz=g.z-g.hz[i],dr=g.reads-g.hr[i],dl=g.lets-g.hl[i],dp=g.zp-g.hp[i]; bool B=dz>=dr&&(dr>0||dz>0), A=dp>=dl+dr; cyc++; bool cl=Closed(ref g,e,false); if(cl)aclos++; if(B){if(cl)bclos++;else{bopen++; raw.Add(Raw(ref g,e)); string L=Show(ref g); L=L.Substring(L.IndexOf("S")); if(!L.StartsWith("S"))L="S-"+L; lay.TryGetValue(L,out int q0); lay[L]=q0+1; if(ex.Count<200000)ex.Add(Show(ref g)+$" | z{dz} r{dr} l{dl} p{dp} "+W1(ref g));}} if(B)cb++; if(A)ca++; if(dz>=dr)cb0++; if(A&&B){cab++; if(dr>0)cabr++; } leaves++; return; } if(g.nh>=39){deep++;return;} g.hist[g.nh]=key; g.hz[g.nh]=(short)g.z; g.hr[g.nh]=(byte)g.reads; g.hp[g.nh]=(byte)g.zp; g.hl[g.nh++]=(byte)g.lets; }
    if(g.en[b]==-1){ g.en[b]=(sbyte)e; Leave(g,Exit(ref g,b,rev)); return; }
    if(g.en[b]==e||g.kind[b]==1){ Leave(g,Exit(ref g,b,rev)); return; }
    if(g.kind[b]==0){ G h=g; h.kind[b]=1; Leave(h,Exit(ref h,b,rev)); g.kind[b]=2; }
    Slide(g,b,e,rev); }
  void Slide(G g,int b,int e,bool rev){ int a=e/10; int e8=e%10;
    Resolve(g,a,g1=>{ int ed=e8<8?e8:e8==8?g1.dir[a]:g1.dir[a]^2; // 들어온 방향
      int en=g1.en[b]; if(en==-2||g1.fl[b*2]>=0||g1.fl[b*2+1]>=0){ Slide2(g1,b,ed,rev); return; }
      int a0=en/10; Resolve(g1,a0,g2=>{ int e0=g2.en[b]%10; // 처음 들어온 방향. b 의 처음 나간 방향은 e0 이나 그 반대
        for(int f=0;f<2;f++){ int want=f==0?e0:e0^2; G h=g2; if(h.dir[b]>=0){ if(h.dir[b]!=want)continue; h.fl[b*2+(want>>2)]=(sbyte)f; Slide2(h,b,ed,rev); }
          else { h.dir[b]=(sbyte)want; h.axes=Math.Max(h.axes,want>=4?2:1); for(int i=0;i<6;i++){ if(h.en[i]==b*10+8)h.en[i]=(sbyte)(b*10+want); else if(h.en[i]==b*10+9)h.en[i]=(sbyte)(b*10+(want^2)); }
            h.last[b*10+want]=g2.last[b*10+8];h.last[b*10+(want^2)]=g2.last[b*10+9]; int n1=g2.nx[b*10+8],n2=g2.nx[b*10+9]; h.nx[b*10+8]=h.nx[b*10+9]=-1; if(n1>=0&&!Link(ref h,b,want,n1)){infeas++;continue;} if(n2>=0&&!Link(ref h,b,want^2,n2)){infeas++;continue;} h.fl[b*2+(want>>2)]=(sbyte)f; Slide2(h,b,ed,rev);} } }); }); }
  void Slide2(G g,int b,int ed,bool rev){ if(g.en[b]==-2&&g.dir[b]<0){ Resolve(g,b,h=>Slide2(h,b,ed,rev)); return; }
    int ax=ed>>2; int f=g.fl[b*2+ax]; for(int q=0;q<2;q++){ if(f>=0&&q!=f)continue; G h=g; h.fl[b*2+ax]=(sbyte)q; int x=ed^(q==1?2:0)^(rev?2:0); Leave(h,b*10+x);} }
  public static string Raw(ref G g,int e){ var sb=new System.Text.StringBuilder(); sb.Append(e).Append(';'); for(int i=0;i<6;i++){sb.Append($"{g.dir[i]},{g.kind[i]},{g.fl[i*2]},{g.fl[i*2+1]},{g.en[i]}"); for(int k=0;k<10;k++)sb.Append(",").Append(g.nx[i*10+k]); sb.Append(';');} return sb.ToString(); }
  public List<string> raw=new();
  public static string Show(ref G g){ string n="SRCTDE",dd="RLDU"; var sb=new System.Text.StringBuilder($"pass={g.pass} lets={g.lets} reads={g.reads} "); for(int i=0;i<6;i++){ if(g.en[i]==-1)continue; sb.Append(n[i]).Append("?!~"[g.kind[i]]).Append(g.dir[i]<0?"?":dd[g.dir[i]>>1]+""+((g.dir[i]&1)+1)).Append('['); for(int k=0;k<10;k++)if(g.nx[i*10+k]>=0)sb.Append(k<8?dd[k>>1]+""+((k&1)+1):k==8?"+":"-").Append(n[g.nx[i*10+k]]).Append(' ');sb.Append("] ");}return sb.ToString(); }
  public void Start(int c){ G g=new G(); for(int i=0;i<6;i++){g.dir[i]=-1;g.en[i]=-1;g.row[i]=(byte)i;g.col[i]=(byte)i;} for(int i=0;i<12;i++)g.fl[i]=-1; for(int i=0;i<60;i++)g.nx[i]=-1; g.cf=1; g.fr=c==0?1:c==1?1:1; g.nk=0; int st=c==0?2:3; g.en[st]=-2; Leave(g,c==0?29:38); } }
class Prog { static void Main(string[] av){ W.LIM=double.Parse(av[0]); var ts=Enumerable.Range(0,2).Select(c=>new Thread(()=>{ var w=new W(); w.Start(c); lock(W.SW){ Console.WriteLine($"{(w.cut?"멈춤":"끝")} 시작 {(c==0?"ㅊ 뒤":"타 앞")} 잎 {w.leaves} 마디 {w.nodes} 0고리 {w.zloop} 순환 {w.cyc} A {w.ca} B {w.cb} B0 {w.cb0} AB {w.cab} 닫힌순환 {w.aclos} | B 가운데 닫힘 {w.bclos} 열림 {w.bopen} (배치 {w.lay.Count}) 맨앞당읽기 {w.maxr} 사본 {w.maxcf} 길이 {w.maxw} 깊 {w.deep} {W.SW.Elapsed.TotalSeconds:F0}s | "+string.Join(' ',w.byrd.Take(16).Select((x,i)=>$"{i}:{x}"))); File.WriteAllLines($"cyc{c}.txt",w.ex); File.WriteAllLines($"raw{c}.txt",w.raw.Distinct()); foreach(var e in w.ex.Take(0))Console.WriteLine("   "+e);} },1<<29)).ToList(); foreach(var t in ts)t.Start(); foreach(var t in ts)t.Join(); } }
