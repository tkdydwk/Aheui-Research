using System.Text.RegularExpressions;
// 사용법은 README.md
var a=args;
if(a[0]=="limit"){ Limit.Run(a); return; }
if(a[0]=="list"){ Cycle.List(int.Parse(a[2]),int.Parse(a[1]),a[3]); return; }
var words=new SortedSet<string>(StringComparer.Ordinal); foreach(var f in a[4..]) foreach(var l in File.ReadLines(f)) words.Add(l.Split(' ')[0]);
var mix=new List<(string,double)>();
// 1. 입력이 끝난 뒤 데이터와 -1 이 한 값에 섞이는 낱말을 고른다
int N0=int.Parse(a[1]); long lim=long.Parse(a[2]);
var res=new System.Collections.Concurrent.ConcurrentBag<(double,string)>();
Parallel.ForEach(words,new ParallelOptions{MaxDegreeOfParallelism=6},w=>{
  int cap=1<<22; var M=new double[cap]; var Q=new double[cap]; int mask=cap-1; long h=0,t=0; // 큐
  // 앞쪽 복사본은 h 를 줄여서 쓴다
  h=1000; t=1000; int ip=0; double best=0; var per=new List<double>(); long steps=0; int i=0; double cur=0; long mark=-1; bool stop=false; double tb=0; int gen=0;
  while(!stop){ char c=w[i]; i=i+1==w.Length?0:i+1; steps++; if(steps>lim) break;
    if(c=='R'){ if(ip<N0){ M[t&mask]=1;Q[t&mask]=0; ip++; if(ip==N0) mark=t; } else { M[t&mask]=0;Q[t&mask]=1; } t++; }
    else if(c=='A'){ if(t-h<2) continue; double m=M[h&mask]+M[(h+1)&mask], q=Q[h&mask]+Q[(h+1)&mask]; h+=2; M[t&mask]=m;Q[t&mask]=q; t++; if(m>0&&q/m>cur) cur=q/m; }
    else if(c=='D'){ if(t==h) continue; h--; M[h&mask]=M[(h+1)&mask];Q[h&mask]=Q[(h+1)&mask]; }
    else { if(t==h) continue; if(M[h&mask]>0) tb=Math.Max(tb,Q[h&mask]/M[h&mask]); h++; }
    if(t-h>cap-4) stop=true;
    if(mark>=0&&h>mark){ per.Add(cur); cur=0; mark=t; gen++; } }
  if(per.Count>0) res.Add((per.Max(),w+" 시험최대="+tb.ToString("0.##")+" "+string.Join(" ",per.Select(x=>x.ToString("0.##"))))); else res.Add((-1,w)); });
foreach(var (x0,s) in res.OrderBy(x=>x.Item1)) if(x0!=0) mix.Add((s.Split(' ')[0],x0));

Console.WriteLine($"순환 낱말 {words.Count}, 섞이지 않는 것 {words.Count-mix.Count}");
// 2. 섞이는 낱말마다, 모든 시작 위치에서 0 시험을 피하는 입력을 찾는다
long lim2=long.Parse(a[3]); var rnd=new Random(7);
string Mk(int n,string ds,bool neg){ var s=new HashSet<string>(); while(s.Count<n){ var t=""; for(int i=0;i<3;i++) t+=ds[rnd.Next(ds.Length)]; if(t[0]!='0') s.Add((neg&&rnd.Next(2)==0?"-":"")+t); } return n+"\n"+string.Concat(s.Select(z=>z+"\n")); }
var inp=new List<string>(); foreach(var ds in new[]{"6789","789","2468","13579","0123456789","99887"}) foreach(int n in new[]{19,7}) inp.Add(Mk(ds.Length<4?Math.Min(n,18):n,ds,false)); inp.Add(Mk(200,"0123456789",true)); inp.Add(Mk(400,"0123456789",true)); inp.Add(Mk(62,"6789",true));
Console.WriteLine($"섞이는 낱말 {mix.Count}, 입력 {inp.Count}");
var bad=new System.Collections.Concurrent.ConcurrentBag<string>(); long ok=0; var used=new int[inp.Count];
Parallel.ForEach(mix,new ParallelOptions{MaxDegreeOfParallelism=8},wx=>{ var w=wx.Item1; int cap=1<<21; var V=new long[cap]; int mask=cap-1;
  for(int st=0;st<w.Length;st++){ bool good=false; var info="";
    for(int ii=0;ii<inp.Count&&!good;ii++){ var s=inp[ii]; long h=1000,t=1000; int ip=0,i=st; long k=0; bool zero=false; long at=0;
      for(;k<lim2;k++){ char c=w[i]; i=i+1==w.Length?0:i+1;
        if(c=='R'){ V[t&mask]=ip<s.Length?s[ip]:-1; ip++; t++; } else if(c=='A'){ if(t-h<2) continue; long v=V[h&mask]+V[(h+1)&mask]; h+=2; V[t&mask]=v; t++; }
        else if(c=='D'){ if(t==h) continue; h--; V[h&mask]=V[(h+1)&mask]; } else { if(t==h) continue; if(V[h&mask]==0){ zero=true; at=k; break; } h++; }
        if(t-h>cap-4) break; }
      if(!zero){ good=true; Interlocked.Increment(ref used[ii]); } else info+=" "+at; }
    if(good) Interlocked.Increment(ref ok); else bad.Add($"{w} 시작{st} 비율{wx.Item2}:{info}"); } });
Console.WriteLine($"된 (낱말,시작) {ok}, 안 된 것 {bad.Count}; 쓰인 입력 {string.Join(",",used)}"); foreach(var b in bad.OrderBy(x=>x)) Console.WriteLine(b);
