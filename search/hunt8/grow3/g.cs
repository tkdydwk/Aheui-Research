// 겨냥한 찾기: ㅊ 하나(방향 없는 모음)인 배치 가운데 자리만 본 깊이가 끝없고, 풀이라면 꼭 있어야 할 조건을 모두 갖춘 것을 담금질로 찾는다.
using System; using System.Collections.Generic; using System.Linq; using System.Threading.Tasks;
class G{ static readonly int[] vd={0,0,2,2,3,3,1,1};
 static void Main(string[] a){ string L=a[0]; double sec=double.Parse(a[1]); int seed=int.Parse(a[2]),th=int.Parse(a[3]); int need=a.Length>4?int.Parse(a[4]):99; int n=L.Length,N=n*8,ib=L.IndexOf('B');
  var found=new Dictionary<string,(int,string)>(); long runs=0,tries=0; long[] best=new long[40]; object lk=new(); var t0=DateTime.Now;
  Parallel.For(0,th,new ParallelOptions{MaxDegreeOfParallelism=th},q=>{ var r=new Random(seed*977+q); const int MH=9,MW=10; int[] R=new int[n],C=new int[n],V=new int[n],X=new int[MH]; int H=0,W=0; int[,] g=new int[MH,MW]; int[] len=new int[MH]; int[,] nx=new int[N,2]; long tr=0,rn=0; long[] bs=new long[40];
   int Score(out bool ok){ ok=false; for(int i=0;i<H;i++){len[i]=0;for(int j=0;j<W;j++)g[i,j]=-1;} for(int k=0;k<n;k++){ if(g[R[k],C[k]]>=0) return -1; g[R[k],C[k]]=k; if(C[k]+1>len[R[k]])len[R[k]]=C[k]+1; } int mc=0; for(int i=0;i<H;i++){ len[i]=Math.Min(W,len[i]+X[i]); mc=Math.Max(mc,len[i]); }
    int Fly(int x,int y,int d,int s){ for(int i=0;i<60;i++){ if(d==0) y=mc<y+s?0:y+s; else if(d==2) y=y<s?(len[x]==0?0:len[x]-1):y-s; else if(d==1){ if(H<=x+s){int z=0;while(z<H&&!(y<len[z]))z++; x=z;} else x+=s; } else { if(x<s){int z=H-1;while(z>=0&&!(y<len[z]))z--; x=z<0?0:z;} else x-=s; } if(x>=H) return -1; int k=(y<len[x])?g[x,y]:-1; if(k>=0) return k*8+d*2+s-1; } return -1; }
    for(int k=0;k<n;k++) for(int d=0;d<4;d++) for(int s=1;s<=2;s++){ int dd=d,ss=s,v=V[k]; if(v<8){dd=vd[v];ss=1+(v&1);} else if(v==8){if((d&1)==1)dd^=2;} else if(v==9)dd^=2; else if(v==10){if((d&1)==0)dd^=2;} nx[k*8+d*2+s-1,0]=Fly(R[k],C[k],dd^2,ss); nx[k*8+d*2+s-1,1]=Fly(R[k],C[k],dd,ss); }
    int s0=g[0,0]>=0?g[0,0]*8+2:Fly(0,0,1,1); if(s0<0) return -1;
    bool F(int z,int f)=>L[z/8]!='H'&&(f==1||"XSR".IndexOf(L[z/8])<0); // 비었을 때 되돌아가는 것까지
    ulong Cl(int z0,bool fail,bool strict){ ulong m=0; Span<int> st=stackalloc int[N*2+4]; int sp=0; if(!strict){m|=1UL<<z0;} st[sp++]=z0; while(sp>0){int z=st[--sp]; for(int f=0;f<2;f++){ if(!(fail?F(z,f):(L[z/8]!='H'&&(f==1||L[z/8]=='B')))) continue; int w=nx[z,f]; if(w>=0&&(m>>w&1)==0){m|=1UL<<w;st[sp++]=w;} } } return m; }
    ulong rc=Cl(s0,true,false); int sc=0; 
    foreach(char c in "SRDOP"){ bool any=false; for(int z=0;z<N;z++) if((rc>>z&1)==1&&L[z/8]==c) any=true; if(any) sc++; }
    bool hh=false,rcy=false,pcy=false; for(int z=0;z<N;z++) if((rc>>z&1)==1){ if(L[z/8]=='H') hh=true; if(L[z/8]=='R'&&(Cl(z,true,true)>>z&1)==1){ ulong m=Cl(z,true,true); rcy=true; for(int w=0;w<N;w++) if((m>>w&1)==1&&L[w/8]=='P'){ ulong m2=Cl(w,true,true); if((m2>>w&1)==1) for(int h=0;h<N;h++) if((m2>>h&1)==1&&L[h/8]=='H') pcy=true; } } }
    if(hh) sc+=2; if(rcy) sc+=2; if(pcy) sc+=3; 
    // 자리만 본 깊이
    Span<int> e0=stackalloc int[8],e1=stackalloc int[8],val=stackalloc int[8]; ulong[] can=new ulong[1]; 
    int Ex(int z,int f){ int w=nx[z,f]; for(int i=0;i<N+2;i++){ if(w<0) return -1; char c=L[w/8]; if(c=='P'||c=='H') return -1; if(c=='B') return w%8; w=nx[w,1]; } return -1; }
    bool Cn(int b){ ulong m=Cl(ib*8+b,false,true); for(int w=0;w<N;w++) if((m>>w&1)==1&&L[w/8]=='P') return true; return false; }
    int ent=0; int real=0; for(int b=0;b<8;b++){ int z=ib*8+b; val[b]=0; e0[b]=e1[b]=-1; if((rc>>z&1)==1&&Cn(b)){ ent|=1<<((b>>1&1)*2+(b&1)); val[b]=99; e0[b]=Ex(z,0); e1[b]=Ex(z,1); if(e0[b]>=0&&e1[b]>=0) real=1; } }
    for(int lv=1;lv<=9;lv++){ int S=0; for(int b=0;b<8;b++) if(val[b]==99) S|=1<<b; bool ch=true; while(ch){ ch=false; for(int b=0;b<8;b++) if((S>>b&1)==1){ int A(int e,Span<int> vv)=>e<0?0:vv[e]; int x=A(e0[b],val),y=A(e1[b],val); bool good=(x<99&&(y<99||(S>>e1[b]&1)==1))||(y<99&&(x<99||(S>>e0[b]&1)==1)); if(!good){S&=~(1<<b);ch=true;} } } if(S==0) break; for(int b=0;b<8;b++) if((S>>b&1)==1) val[b]=lv; }
    bool inf=false; for(int b=0;b<8;b++) if(val[b]==99) inf=true;
    sc+=Math.Min(2,System.Numerics.BitOperations.PopCount((uint)ent)); sc+=real; if(inf) sc+=4;
    // Lean 의 Flat / Starve 조건: 뒤집히지 않는 바퀴 가운데 큐를 늘리는 것, 읽는 것
    Span<bool> tp=stackalloc bool[N]; for(bool ch3=true;ch3;){ ch3=false; for(int z=0;z<N;z++) if(!tp[z]&&L[z/8]!='H'){ bool b=L[z/8]=='P'; for(int f=0;f<2&&!b;f++){ if(f==0&&L[z/8]!='B') continue; int w=nx[z,f]; if(w>=0&&tp[w]) b=true; } if(b){tp[z]=true;ch3=true;} } }
    bool Pos(bool read,Span<bool> tp1){ Span<int> ds=stackalloc int[N]; for(int z=0;z<N;z++) ds[z]=(rc>>z&1)==1&&tp1[z]?0:-1; for(int it2=0;it2<=N+1;it2++){ bool c2=false; for(int z=0;z<N;z++){ if(ds[z]<0) continue; char c=L[z/8]; if(c=='H'||c=='P') continue; int wt=read?(c=='R'?1:0):c=='R'||c=='D'?1:(c=='O'||c=='B'||c=='Q')?-1:0; for(int f=0;f<2;f++){ if(f==0&&c!='B') continue; int w=nx[z,f]; if(w>=0&&tp1[w]&&ds[z]+wt>ds[w]){ds[w]=ds[z]+wt;c2=true;} } } if(!c2) return false; } return true; }
    bool gr=Pos(false,tp),fd=Pos(true,tp); if(gr) sc+=4; if(fd) sc+=2;
    int pr1=0; for(int b=0;b<8;b++){ int z=ib*8+b; if((rc>>z&1)==0) continue; for(int f=0;f<2;f++){ int w=nx[z,f]; for(int i=0;i<N&&w>=0&&L[w/8]!='B'&&L[w/8]!='H';i++){ if(L[w/8]=='P'){pr1=1;break;} w=nx[w,1]; } } } sc+=pr1; bool few=false; if(gr&&fd){ const int J=8; int N1=N*(J+1),NN=2*N1; few=true; for(int kind=0;kind<2&&few;kind++){ var ds=new int[NN]; Array.Fill(ds,-1); for(int z=0;z<N;z++) if((rc>>z&1)==1) ds[z*(J+1)]=ds[N1+z*(J+1)]=0;
        for(int it2=0;;it2++){ bool c2=false; for(int q0=0;q0<NN&&few;q0++){ if(ds[q0]<0) continue; int pq=q0/N1,z=q0%N1/(J+1),j=q0%(J+1); char c=L[z/8]; if(c=='H'||c=='P'&&pq==1) continue; for(int f=0;f<2;f++){ if(f==0&&c!='B') continue; int w=nx[z,f]; if(w<0) continue; int j2=j,wt=0;
             if(c=='R') wt=kind; else if(c=='D') j2=j+1; else if(c=='P'||c=='Q'||c=='B'){ if(j>0) j2=j-1; else wt=kind==0?(c=='B'&&f==0?-1:0):-2; } else if(c=='O'){ if(j>1){j2=j-2;wt=kind==0?1:2;} else if(j==1){j2=0;wt=kind==0?1:0;} else wt=kind==0?1:-2; }
             if(j2>J){few=false;break;} int q1=(c=='P'?1:pq)*N1+w*(J+1)+j2,nv=Math.Max(0,ds[q0]+wt); if(nv>(kind==0?3:60)){few=false;break;} if(nv>ds[q1]){ds[q1]=nv;c2=true;} } } if(!c2||!few) break; } } if(!few) sc+=4; }
    ok=inf&&hh&&rcy&&gr&&fd&&!few; return sc; }
   while((DateTime.Now-t0).TotalSeconds<sec){ rn++; H=r.Next(1,MH+1); W=r.Next(H<3?8:3,MW+1); if(r.Next(3)==0&&H>2){} if(H*W<n+2) continue; for(int k=0;k<n;k++){R[k]=r.Next(H);C[k]=r.Next(W);V[k]=k==ib?8+r.Next(3):r.Next(4)==0?8+r.Next(4):r.Next(8);} for(int i=0;i<H;i++) X[i]=r.Next(3); int cur=Score(out _); 
     for(int it=0;it<20000;it++){ tr++; double T=Math.Max(0.25,1.2*(1-it/6000.0)+0.15); int k=r.Next(n),m=r.Next(6); int o1=R[k],o2=C[k],o3=V[k]; int ri=r.Next(H),ox=X[ri]; int k2=r.Next(n);
       if(m<2){R[k]=r.Next(H);C[k]=r.Next(W);} else if(m==2){ if(r.Next(2)==0)R[k]=r.Next(H); else C[k]=r.Next(W);} else if(m==3||m==4) V[k]=k==ib?8+r.Next(3):r.Next(4)==0?8+r.Next(4):r.Next(8); else X[ri]=r.Next(3);
       int s2=Score(out bool ok); if(s2>=cur||(s2>=0&&r.NextDouble()<Math.Exp((s2-cur)/T))){cur=s2; if(s2>=0) bs[s2]++; if(ok){ 
          string Word(int z){ var sb=new System.Text.StringBuilder(); for(int i=0;i<70;i++){ if(z<0) return sb+"~"; char c=L[z/8]; if(c!='S'&&c!='X') sb.Append(c); if(c=='B') return sb.ToString()+"UD"[0..0]+(((z>>1&1)==0)?"h":"v")+(z%2+1); if(c=='H') return sb.ToString(); z=nx[z,1]; } return sb+"~"; }
          int st0=g[0,0]>=0?g[0,0]*8+2:Fly2(0,0); int Fly2(int x,int y){ return -9; }
          var ws=new SortedSet<string>(); for(int b=0;b<8;b++){ int z=ib*8+b; if(nx[z,0]==-1&&nx[z,1]==-1) continue; ws.Add((((b>>1&1)==0)?"h":"v")+(b%2+1)+":"+string.Join("|",new[]{Word(nx[z,0]),Word(nx[z,1])}.OrderBy(x=>x,StringComparer.Ordinal))); }
          string key=string.Join("  ",ws); string lay=$"H{H}W{W} len {string.Join(",",len.Take(H))}: "+string.Join(" ",Enumerable.Range(0,n).Select(i=>$"{L[i]}({R[i]},{C[i]})v{V[i]}")); lock(lk){ found[key]=found.TryGetValue(key,out var o)?(o.Item1+1,o.Item2):(1,lay); } } }
       else {R[k]=o1;C[k]=o2;V[k]=o3;X[ri]=ox;} } }
   lock(lk){runs+=rn;tries+=tr;for(int i=0;i<40;i++)best[i]+=bs[i];} });
  Console.WriteLine($"{L}: 시작 {runs}, 배치 {tries}, 찾은 낱말 꼴 {found.Count}, 점수별 "+string.Join(" ",Enumerable.Range(20,12).Select(i=>i+":"+best[i])));
  System.IO.File.WriteAllLines("../lay_"+"T_"+L+".txt",found.Values.Select(v=>v.Item2));
  foreach(var kv in found.OrderByDescending(x=>x.Value.Item1).Take(4)) Console.WriteLine($"  {kv.Value.Item1}  {kv.Key}   [{kv.Value.Item2}]"); } }
