// cycle limit 걸음 나눔 몫 파일… : 순환마다, 시작 위치마다 정해진 걸음 동안 ㅊ 이 0 을 안 보는 올바른 입력(4059자 이상)을 찾는다
static class Limit { public static void Run(string[] a){
var words=a[4..].SelectMany(f=>File.ReadAllLines(f)).Select(x=>x.Split(' ')[0]).Where(x=>x!="").Distinct().OrderBy(x=>x,StringComparer.Ordinal).ToArray();
long lim=long.Parse(a[1]); int md=int.Parse(a[2]), rm=int.Parse(a[3]);
string Mk(int n,int seed){ var r=new Random(seed); var s=new HashSet<int>(); while(s.Count<n){ int v=r.Next(100,1000); s.Add(r.Next(2)==0?-v:v);} return n+"\n"+string.Concat(s.Select(z=>z+"\n")); }
var inp=new List<string>(); foreach(var n in new[]{1000,950,987,963,999,941,972,928}) inp.Add(Mk(n,n));
// 위의 여덟 개로 안 되는 순환에만 쓰이는 입력
void Add(IEnumerable<int> v){ var s=v.Count()+"\n"+string.Concat(v.Select(z=>z+"\n")); if(s.Length>=4059) inp.Add(s); }
var pos=Enumerable.Range(100,900).ToList(); var hi=pos.OrderByDescending(x=>x).ToList(); var neg=pos.Select(x=>-x).ToList();
foreach(var n in new[]{1000,980,960,940}){ Add(hi.Take(n/2).Concat(hi.Take(n/2).Select(x=>-x)).ToList()); Add(Enumerable.Range(1000-n/2,n/2).SelectMany(x=>new[]{-x,x}).OrderBy(x=>x).ToList());
 for(int sd=0;sd<40;sd++){ var rn=new Random(n*10+sd); Add(neg.Concat(pos).OrderBy(_=>rn.Next()).Take(n).ToList()); } }
if(inp.Any(s=>s.Length<4059)) throw new Exception("짧은 입력");
int Bits(string w){ int n(char c)=>w.Count(x=>x==c); long g=n('R')+n('D')-n('A')-n('B'); long need=lim/w.Length*g+20000; int b=16; while((1L<<b)<need+8) b++; return b; }
var jobs=new List<(string,int)>(); foreach(var w in words) for(int st=0;st<w.Length;st++) jobs.Add((w,st));
jobs=jobs.Where((_,i)=>i%md==rm).ToList(); int ok=0; var bad=new List<string>(); var used=new int[inp.Count];
foreach(var grp in jobs.GroupBy(j=>Bits(j.Item1)).OrderBy(x=>x.Key)){ int cap=1<<grp.Key, mask=cap-1, next=-1; var jl=grp.ToList(); int nt=Math.Max(1,Math.Min(4,1<<(27-grp.Key)));
 Console.WriteLine($"크기 2^{grp.Key}: {jl.Count}개"); if(grp.Key>27) throw new Exception("너무 큼");
var th=Enumerable.Range(0,nt).Select(_=>new Thread(()=>{ var V=new long[cap]; for(;;){ int j=Interlocked.Increment(ref next); if(j>=jl.Count) return; var (w,st)=jl[j]; bool good=false; string info="";
  for(int ii=0;ii<inp.Count&&!good;ii++){ var s=inp[ii]; long h=1000,t=1000,at=-1; int ip=0,i=st;
    for(long k=0;k<lim;k++){ char c=w[i]; if(++i==w.Length)i=0;
      if(c=='R'){ V[t++&mask]=ip<s.Length?s[ip++]:-1; }
      else if(c=='A'){ if(t-h<2) continue; long v=V[h&mask]+V[(h+1)&mask]; h+=2; V[t++&mask]=v; }
      else if(c=='D'){ if(t==h) continue; h--; V[h&mask]=V[(h+1)&mask]; }
      else { if(t==h) continue; if(V[h&mask]==0){ at=k; break; } h++; }
      if(t-h>cap-4){ at=-2; break; } }
    if(at==-1){ good=true; Interlocked.Increment(ref used[ii]); } else info+=" "+at; }
  if(good) Interlocked.Increment(ref ok); else lock(bad) bad.Add($"{w} {st}:{info}"); } })).ToList();
th.ForEach(x=>x.Start()); th.ForEach(x=>x.Join()); GC.Collect(); }
Console.WriteLine($"낱말 {words.Length}, (낱말,시작) {jobs.Count}, 0을 피한 것 {ok}, 못 피한 것 {bad.Count}; 처음 여덟 입력으로 피한 것 {used.Take(8).Sum()}"); foreach(var b in bad.OrderBy(x=>x)) Console.WriteLine(b);
} }
