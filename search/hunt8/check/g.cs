// 무작위 배치마다 "묶음 고정 놀이"를 푼다. 상대(코드)가 찍지도 잃지도 않고 고정을 끝없이 시킬 수 있으면 '열림'.
// 글자: O 타, D ㅃ, R 밯, S 상, B ㅊ, P 맣, H ㅎ, Q 마, X 빈 글자
using System; using System.Collections.Generic; using System.Linq; using System.Threading.Tasks;
class G{
 const int RT=0,DN=1,LF=2,UP=3,M=6; static readonly int[] vd={0,0,2,2,3,3,1,1};
 static void Turn(int v,ref int d,ref int s){ if(v<8){d=vd[v];s=1+(v&1);} else if(v==8){if((d&1)==1)d^=2;} else if(v==9)d^=2; else if(v==10){if((d&1)==0)d^=2;} }
 static Dictionary<string,int> runs=new(); static int KK=2,noF=0,mxF=0,mxF1=0,noR=0,noG=0,mxG=0;
 static void Main(string[] a){
  string L=a[0]; double sec=double.Parse(a[1]); int seed=int.Parse(a[2]),th=int.Parse(a[3]); int n=L.Length; bool KE=a.Contains("keep"),KN=!a.Contains("nokn"),NM=a.Contains("nom"); bool OLD=a.Contains("old"),HAND=a.Contains("hand"),RW=a.Contains("row"); bool nd=a.Contains("nd");
  var RK=new long[32]; long tot=0,val=0,star=0,win=0; var op=new Dictionary<string,(long,string)>(); object lk=new(); var t0=DateTime.Now;
  var lines=System.IO.File.ReadAllLines("../lay_"+(Environment.GetEnvironmentVariable("PRE")??"")+L+".txt"); int fi=0; th=1;
  Parallel.For(0,th,new ParallelOptions{MaxDegreeOfParallelism=th},q=>{
   var r=new Random(seed*1000+q); long tt=0,tv=0,ts=0,tw=0; var my=new Dictionary<string,(long,string)>();
   int[,] g=new int[12,12]; int[] len=new int[10],R=new int[n],C=new int[n],V=new int[n]; int N=n*8; int[,] nx=new int[N,2]; 
   bool[] Y=new bool[N*M*9],X=new bool[N*M*9],ar=new bool[N*M*9],cp=new bool[N*M*9]; var rk=new long[32]; bool[] rc=new bool[N],pr=new bool[N]; var st=new Stack<int>(); var succ=new List<int>();
   while(fi<lines.Length&&(DateTime.Now-t0).TotalSeconds<sec) for(int rep=0;rep<500;rep++){
    if(fi>=lines.Length) break; var ln=lines[fi++]; tt++; var mt=System.Text.RegularExpressions.Regex.Match(ln,@"H(\d+)W(\d+) len ([\d,]+): (.*)"); int H=int.Parse(mt.Groups[1].Value),W=int.Parse(mt.Groups[2].Value); var ls=mt.Groups[3].Value.Split(',').Select(int.Parse).ToArray(); for(int i=0;i<H;i++){len[i]=ls[i];for(int j=0;j<W;j++)g[i,j]=-1;}
    { int k=0; foreach(System.Text.RegularExpressions.Match m in System.Text.RegularExpressions.Regex.Matches(mt.Groups[4].Value,@"\w\((\d+),(\d+)\)v(\d+)")){ R[k]=int.Parse(m.Groups[1].Value);C[k]=int.Parse(m.Groups[2].Value);V[k]=int.Parse(m.Groups[3].Value); g[R[k],C[k]]=k; k++; } }
    int mc=len.Take(H).Max();
    int Fly(int x,int y,int d,int s){ for(int i=0;i<200;i++){
       if(d==RT) y=mc<y+s?0:y+s; else if(d==LF) y=y<s?(len[x]==0?0:len[x]-1):y-s; 
       else if(d==DN){ if(H<=x+s){int z=0;while(z<H&&!(y<len[z]))z++; x=z;} else x+=s; }
       else { if(x<s){int z=H-1;while(z>=0&&!(y<len[z]))z--; x=z<0?0:z;} else x-=s; }
       if(x>=H) return -1; int k=(y<len[x])?g[x,y]:-1; if(k>=0) return k*8+d*2+s-1; } return -1; }
    for(int k=0;k<n;k++) for(int d=0;d<4;d++) for(int s=1;s<=2;s++){ int dd=d,ss=s; Turn(V[k],ref dd,ref ss); nx[k*8+d*2+s-1,0]=Fly(R[k],C[k],dd^2,ss); nx[k*8+d*2+s-1,1]=Fly(R[k],C[k],dd,ss); }
    int s0=g[0,0]>=0&&len[0]>0?g[0,0]*8+DN*2:Fly(0,0,DN,1); if(s0<0) continue;
    Array.Clear(rc); st.Clear(); st.Push(s0); rc[s0]=true; int seen=0;
    while(st.Count>0){int z=st.Pop(); char c=L[z/8]; seen|=1<<(z/8); if(c=='H') continue; for(int f=0;f<2;f++){ if(f==0&&"XSR".IndexOf(c)>=0) continue; int w=nx[z,f]; if(w>=0&&!rc[w]){rc[w]=true;st.Push(w);} } }
    bool all=true; foreach(char c in "ODRBPS") { bool any=false; for(int k=0;k<n;k++) if(L[k]==c&&(seen>>k&1)==1) any=true; all&=any; } if(!all) continue;
    tv++;
    // 상태 id = (z*M + m-1)*9 + t*3 + kn ; t 0 상수 1 자유 2 반쯤 ; kn 0 모름 1 =0 2 0아님
    int Id(int z,int m,int t,int kn)=>(z*M+m-1)*9+t*3+(KN||t>0?kn:0);
    void New(int w){ if(w<0) return; succ.Add(Id(w,1,0,0)); succ.Add(Id(w,1,1,0)); if(KE) succ.Add(Id(w,1,2,0)); }
    void Pop(int w,int m,int k,int t,int kn){ if(w<0) return; if(m==M){ for(int j=0;j<k;j++) succ.Add(Id(w,M-j,t,kn)); succ.Add(Id(w,M-k,t,kn)); } else if(m>k) succ.Add(Id(w,m-k,t,kn)); else if(t==0) New(w); }
    // 고정/살림 없이 상대가 고르는 다음 상태
    void Succ(int id){ succ.Clear(); int z=id/(M*9),m=id/9%M+1,t=id/3%3,kn=id%3; char c=L[z/8]; int w=nx[z,1];
      if(c=='H') return; if(c=='P'){ if(t==0) Pop(w,m,1,0,2); return;}
      if(c=='B'){ if(t==0){ for(int f=0;f<2;f++) if(kn==0||kn-1==f) Pop(nx[z,f],m,1,0,f+1); } else Pop(w,m,1,t,2); return; }
      if(w<0) return; if(c=='D') succ.Add(Id(w,Math.Min(M,m+1),t,kn)); else if(c=='Q') Pop(w,m,1,t,kn); else if(c=='O'){ if(m==1) New(w); else Pop(w,m,2,t,kn); } else succ.Add(Id(w,m,t,kn)); }
    int A=N*M*9;
    // 갈림: 자유(또는 반쯤)인 앞을 ㅊ 이 처음 볼 때 우리가 고르는 다음 상태들 opt=0: 0쪽 고정, 1: 0아닌쪽 고정, 2: 살림
    bool Opt(int id,int op_){ succ.Clear(); int z=id/(M*9),m=id/9%M+1,t=id/3%3; if(op_<2){ Pop(nx[z,op_],m,1,0,op_+1); return true; } if(t!=1||!KE) return false; Pop(nx[z,1],m,1,2,2); return true; }
    bool Sv(int z,int m){ if(OLD) return m>1; for(int i=0;i<4000;i++){ if(z<0) return false; char c=L[z/8]; if(c=='H'||c=='P') return false; if(c=='O'){ if(m==1) return true; m-=2; } else if(c=='D') m++; else if(c=='B'||c=='Q') m--; if(m<=0) return false; if(m>300) return false; z=nx[z,1]; } return false; }
    bool SvM(int z,int m){ if(m<M) return Sv(z,m); for(int j=M;j<M+12;j++) if(Sv(z,j)) return true; return false; }
    bool Br(int id)=>(id/3%3!=1||id%3!=0||L[id/(M*9)/8]!='B'||SvM(id/(M*9),id/9%M+1))&&!(id/3%3==1&&id/9%M==0)&&L[id/(M*9)/8]=='B'&&id/3%3>0&&id%3==0;
    Array.Clear(ar); st.Clear(); for(int z=0;z<N;z++) if(rc[z]) for(int t=0;t<(KE?3:2);t++){ int q0=Id(z,1,t,0); ar[q0]=true; st.Push(q0);} 
    while(st.Count>0){int q0=st.Pop(); Succ(q0); foreach(int w in succ) if(!ar[w]){ar[w]=true;st.Push(w);} if(Br(q0)) for(int oo=0;oo<3;oo++) if(Opt(q0,oo)) foreach(int w in succ) if(!ar[w]){ar[w]=true;st.Push(w);} }
    // 맣 에 닿을 수 있는가: 값이 모두 상수라고 보고 (한 입력의 실행) 따진다
    Array.Clear(cp); for(bool ch=true;ch;){ch=false; for(int q0=A-1;q0>=0;q0--) if(rc[q0/(M*9)]&&q0/3%3==0&&!cp[q0]){ bool b=L[q0/(M*9)/8]=='P'; if(!b){Succ(q0); foreach(int w in succ) if(w/3%3==0&&cp[w]) b=true;} if(b){cp[q0]=true;ch=true;} } }
    for(int q0=0;q0<A;q0++) if(q0/3%3>0) cp[q0]=cp[q0-q0/3%3*3];
    for(int q0=0;q0<A;q0++) if(!ar[q0]) cp[q0]=false;
    int it=0; bool opn=false; for(int q0=0;q0<A;q0++) Y[q0]=cp[q0];
    while(true){ Array.Clear(X); for(int q0=0;q0<A;q0++) if(cp[q0]&&Br(q0)){ bool ok=true; for(int oo=0;oo<3&&ok;oo++) if(Opt(q0,oo)&&!succ.Any(w=>Y[w])) ok=false; if(ok) X[q0]=true; }
      for(bool ch=true;ch;){ch=false; for(int q0=A-1;q0>=0;q0--) if(cp[q0]&&!X[q0]&&L[q0/(M*9)/8]!='P'){ Succ(q0); foreach(int w in succ) if(X[w]){X[q0]=true;ch=true;break;} } }
      bool same=true,any=false; for(int q0=0;q0<A;q0++){ if(X[q0]!=Y[q0]) same=false; Y[q0]=X[q0]; any|=X[q0]; } if(!any) break; it++; if(same||it>30){opn=true;break;} }
    if(!opn){tw++;rk[Math.Min(it,30)]++;continue;} rk[31]++;
    // 찍기 전에 큐가 자라는 바퀴가 있는가. 없으면 처음부터 가장 많이 자라는 양을 잰다.
    var tp=new bool[N]; for(bool ch3=true;ch3;){ ch3=false; for(int z=0;z<N;z++) if(!tp[z]&&L[z/8]!='H'){ bool b=L[z/8]=='P'; for(int f=0;f<2&&!b;f++){ if(f==0&&L[z/8]!='B') continue; int w=nx[z,f]; if(w>=0&&tp[w]) b=true; } if(b){tp[z]=true;ch3=true;} } }
    { int[] ds=new int[N]; Array.Fill(ds,int.MinValue); ds[s0]=0; bool pos=false; for(int it2=0;it2<=N;it2++){ bool ch2=false; for(int z=0;z<N;z++){ if(ds[z]==int.MinValue) continue; char c=L[z/8]; if(c=='H') continue; int wt=c=='R'||c=='D'?1:(c=='O'||c=='B'||c=='Q')?-1:0; for(int f=0;f<2;f++){ if(f==0&&"XSR".IndexOf(c)>=0||f==1&&c=='P') continue; int w=nx[z,f]; if(w<0) continue; if(ds[w]<0){ ds[w]=0; ch2=true; } if(!tp[w]||f==0&&c!='B') continue; if(ds[z]+wt>ds[w]){ ds[w]=ds[z]+wt; ch2=true; } } } if(!ch2) break; if(it2==N) pos=true; }
      if(!pos&&!a.Contains("nog")){ int mx=ds.Max()-ds.Where(v=>v!=int.MinValue).Min(); lock(lk){ noG++; mxG=Math.Max(mxG,mx); } continue; } }
    // 찍기 전에 읽는 바퀴가 있는가
    { int[] ds=new int[N]; Array.Fill(ds,int.MinValue); ds[s0]=0; bool pos=false; for(int it2=0;it2<=N;it2++){ bool ch2=false; for(int z=0;z<N;z++){ if(ds[z]==int.MinValue) continue; char c=L[z/8]; if(c=='H') continue; int wt=c=='R'?1:0; for(int f=0;f<2;f++){ if(f==0&&"XSR".IndexOf(c)>=0||f==1&&c=='P') continue; int w=nx[z,f]; if(w<0) continue; if(ds[w]<0){ ds[w]=0; ch2=true; } if(!tp[w]||f==0&&c!='B') continue; if(ds[z]+wt>ds[w]){ ds[w]=ds[z]+wt; ch2=true; } } } if(!ch2) break; if(it2==N) pos=true; }
      if(!pos&&!a.Contains("nog")){ int mx=ds.Max()-ds.Where(v=>v!=int.MinValue).Min(); lock(lk){ noR++; } continue; } }
    // 만든 값이 쌓이지 않는가: 상태 (z,j), j 는 맨 앞 값의 여벌 수. 두 무게가 모두 자라지 않아야 한다.
    { const int J=8; int N1=N*(J+1),NN=2*N1; var tq=new bool[N]; bool TOF=a.Contains("tof"),TOK=a.Contains("tok"); if(!TOF&&!TOK) Array.Fill(tq,true); else for(bool ch4=true;ch4;){ ch4=false; for(int z=0;z<N;z++) if(!tq[z]&&L[z/8]!='H'){ bool b=L[z/8]=='P'; for(int f=0;f<2&&!b;f++){ if(f==0&&(TOK?L[z/8]!='B':"XSR".IndexOf(L[z/8])>=0)) continue; int w=nx[z,f]; if(w>=0&&tq[w]) b=true; } if(b){tq[z]=true;ch4=true;} } }
      bool Few(int kind,out int wid){ var ds=new int[NN]; Array.Fill(ds,-1); for(int z=0;z<N;z++) if(rc[z]&&tq[z]) ds[z*(J+1)]=ds[N1+z*(J+1)]=0; wid=0; for(int it2=0;it2<=NN+1;it2++){ bool c2=false; for(int q0=0;q0<NN;q0++){ if(ds[q0]<0) continue; int pq=q0/N1,z=q0%N1/(J+1),j=q0%(J+1); char c=L[z/8]; if(c=='H'||c=='P'&&pq==1) continue; for(int f=0;f<2;f++){ if(f==0&&c!='B') continue; int w=nx[z,f]; if(w<0||!tq[w]) continue; int j2=j,wt=0;
             if(c=='R') wt=kind==0?0:1; else if(c=='D') j2=j+1; else if(c=='P'||c=='Q'||c=='B'){ if(j>0) j2=j-1; else wt=kind==0?(c=='B'&&f==0?-1:0):-KK; } else if(c=='O'){ if(j>1){j2=j-2;wt=kind==0?1:KK;} else if(j==1){j2=0;wt=kind==0?1:0;} else wt=kind==0?1:-KK; }
             if(j2>J){ wid=99; return false; } int q1=(c=='P'?1:pq)*N1+w*(J+1)+j2,nv=Math.Max(0,ds[q0]+wt); if(nv>ds[q1]){ds[q1]=nv;c2=true;} } } if(!c2){ wid=ds.Max(); return true; } if(ds.Max()>200) return false; } return false; }
      if(Few(0,out int w0)&&Few(1,out int w1)){ lock(lk){ noF++; mxF=Math.Max(mxF,w0); mxF1=Math.Max(mxF1,w1); } continue; } }
    // 실제 입력을 넣어 첫 출력 때 남은 글자를 본다
    { var sb0=new System.Text.StringBuilder("451\n"); var rr=new Random(5); var set=new HashSet<int>(); while(set.Count<450) set.Add(rr.Next(100,999)); foreach(int v in set.OrderBy(x=>rr.Next())) sb0.Append(v).Append('\n'); sb0.Append("1000\n"); string I=sb0.ToString();
      string Run(){ int z=s0,ip=0; bool sel=false; var qu=new LinkedList<long>(); for(long t=0;t<3000000;t++){ if(z<0) return "길 없음"; char c=L[z/8]; int f=1; if(c=='H') return "찍기 전에 끝남"; if(c=='P'){ if(qu.Count==0) f=0; else return (I.Length-ip)>4?"일찍 찍음":"다 읽고 찍음"; }
         else if(c=='R'){ long v=ip<I.Length?I[ip++]:-1; if(sel) qu.AddLast(v); else qu.AddFirst(v); if(qu.Count>200000) return "큐가 넘침 남은 "+(I.Length-ip); }
         else if(c=='S'){ if(!sel){ sel=true; qu.Clear(); } } else if(c=='D'){ if(qu.Count==0) f=0; else qu.AddFirst(qu.First.Value); }
         else if(c=='Q'){ if(qu.Count==0) f=0; else qu.RemoveFirst(); } else if(c=='B'){ if(qu.Count==0) f=0; else { long v=qu.First.Value; qu.RemoveFirst(); f=v!=0?1:0; } }
         else if(c=='O'){ if(qu.Count<2) f=0; else { long x=qu.First.Value; qu.RemoveFirst(); long y=qu.First.Value; qu.RemoveFirst(); if(sel) qu.AddLast(y-x); else qu.AddFirst(y-x); } }
         z=nx[z,f]; } return (I.Length-ip)>4?"덜 읽고 돎":"다 읽고 돎"; }
      string rs=Run(); lock(lk) runs[rs]=runs.TryGetValue(rs,out var o9)?o9+1:1; if(rs.StartsWith("다 읽고")) lock(lk) Console.WriteLine("   !! "+rs+" "+ln); }
    // 열린 배치: ㅊ 상태마다 두 쪽의 낱말
    string Word(int z){ var sb=new System.Text.StringBuilder(); for(int i=0;i<70;i++){ if(z<0) return sb+"~"; char c=L[z/8]; if(c!='S'&&c!='X') sb.Append(c); if(c=='B') return sb.ToString()+(z%8); if(c=='P'||c=='H') return sb.ToString(); z=nx[z,1]; } return sb+"~"; }
    var ws=new SortedSet<string>(); for(int z=0;z<N;z++) if(L[z/8]=='B'&&Enumerable.Range(0,M*9).Any(i=>Y[z*M*9+i])) ws.Add((z%8)+": 0→"+Word(nx[z,0])+" ≠→"+Word(nx[z,1]));
    string key=string.Join("  ",ws), lay=$"H{H}W{W} len {string.Join(",",len.Take(H))}: "+string.Join(" ",Enumerable.Range(0,n).Select(k=>$"{L[k]}({R[k]},{C[k]})v{V[k]}"));
    my[key]=my.TryGetValue(key,out var o)?(o.Item1+1,o.Item2):(1,lay); }
   lock(lk){for(int i=0;i<32;i++)RK[i]+=rk[i];tot+=tt;val+=tv;star+=ts;win+=tw; foreach(var kv in my) op[kv.Key]=op.TryGetValue(kv.Key,out var o)?(o.Item1+kv.Value.Item1,o.Item2):kv.Value;} });
  Console.WriteLine($"{L}: 배치 {tot}, 모두 쓰는 것 {val}, 놀이로 막힘 {win}, 열림 {val-win} ({op.Count}가지)");
  Console.WriteLine($"   큐가 자라지 않는 것 {noG}, 자라는 폭 최대 {mxG}"); Console.WriteLine($"   남은 것 가운데 읽는 바퀴가 없는 것 {noR}, 있는 것 {op.Values.Sum(v=>v.Item1)}"); Console.WriteLine("   깊이 "+string.Join(" ",Enumerable.Range(0,32).Where(i=>RK[i]>0).Select(i=>(i==31?"끝없음":i.ToString())+":"+RK[i])));
  Console.WriteLine($"   만든 값이 쌓이지 않는 것 {noF}, 폭 {mxF} {mxF1}");
  Console.WriteLine("   실제로 돌린 것: "+string.Join(", ",runs.Select(v=>v.Key+" "+v.Value)));
  foreach(var kv in op.OrderByDescending(x=>x.Value.Item1).Take(9)) Console.WriteLine($"   {kv.Value.Item1}  {kv.Key}   [{kv.Value.Item2}]");
 }}
