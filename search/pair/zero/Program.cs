// 짝 순환이 큐를 가득 채울 때까지 0 을 보지 않는 입력이 있는가? 설명은 ../README.md.
// 짝 순환마다: 상 을 만나기 전 읽은 앞부분 p, 구체적인 입력에서 처음 0 을 보는 걸음
var rnd=new Random(args.Length>5?int.Parse(args[5]):5); long lim=long.Parse(args[0]);
string Num(){ int k=rnd.Next(10); int m=k<2?rnd.Next(1,10):k<4?rnd.Next(10,100):rnd.Next(100,1000); return (rnd.Next(3)==0?"-":"")+m; }
string Rest(int cnt,string first){ var s=new HashSet<string>(); var l=new List<string>(); if(first!=null){ l.Add(first); s.Add(first);} while(l.Count<cnt){ var x=Num(); if(s.Add(x)) l.Add(x);} return string.Concat(l.Select(z=>z+"\n")); }
var cases=new List<(int rd,string p,Func<string> mk)>{
 (0,"",()=>{int n=rnd.Next(1,13); return n+"\n"+Rest(n,null);}), (1,"9",()=>"\n"+Rest(9,null)), (1,"90",()=>"\n"+Rest(90,null)), (1,"901",()=>"\n"+Rest(901,null)),
 (2,"901n",()=>Rest(901,null)), (3,"901nd",()=>rnd.Next(10)+"\n"+Rest(900,null)), (4,"901ndd",()=>"5\n"+Rest(900,null)) };
foreach(var (rd,p,mk) in cases){ if(args.Length>3&&!args[3].Split(',').Contains(p==""?"0":p)) continue; int CAP=1<<int.Parse(args[2]);
  // 같은 끝없는 명령열은 하나로
  string Can(string x){ var t=x.Split('|'); var a=t[0]; var b=t[1]; for(int q=1;q<=b.Length/2;q++) if(b.Length%q==0&&string.Concat(Enumerable.Repeat(b[..q],b.Length/q))==b){ b=b[..q]; break; } while(a.Length>0&&a[^1]==b[^1]){ b=b[^1]+b[..^1]; a=a[..^1]; } return a+"|"+b; }
  var W=File.ReadAllLines($"pair9_{rd}.txt").Select(Can).Distinct().OrderBy(x=>x,StringComparer.Ordinal).ToArray(); var res=new long[W.Length]; var qs=new long[W.Length]; var ins=Enumerable.Range(0,int.Parse(args[1])).Select(_=>mk()).ToArray();
  var buf=new ThreadLocal<long[]>(); var used=new int[ins.Length]; var fail=new System.Collections.Concurrent.ConcurrentBag<string>(); long tot=0; var sw=System.Diagnostics.Stopwatch.StartNew();
  Parallel.For(0,W.Length,new ParallelOptions{MaxDegreeOfParallelism=args.Length>4?int.Parse(args[4]):4},i=>{ var t=W[i].Split('|'); string pre=t[0],w=t[1]; int cap=CAP*2,mask=cap-1; var V=(buf.Value??=new long[cap]); bool good=false; string why="";
    for(int n=0;n<ins.Length&&!good;n++){ var s=ins[n]; long h=1000,e=1000; int ip=0; long k=0; int j=0; bool z=false; for(;k<lim;k++){ char c; if(k<pre.Length) c=pre[(int)k]; else { c=w[j]; if(++j==w.Length) j=0; }
        if(c=='R'){ V[e&mask]=ip<s.Length?s[ip]:-1; ip++; e++; if(e-h>CAP) break; } else if(c=='A'){ if(e-h<2) continue; long v=V[h&mask]+V[(h+1)&mask]; h+=2; V[e&mask]=v; e++; } else if(c=='D'){ if(e==h) continue; h--; V[h&mask]=V[(h+1)&mask]; } else { if(e==h) continue; if(V[h&mask]==0){z=true;break;} h++; } }
      Interlocked.Add(ref tot,k); if(!z&&k<lim){ good=true; Interlocked.Increment(ref used[n]); } else why+=" "+(z?e-h:-1); }
    if(!good) fail.Add(W[i]+why); });
  Console.WriteLine($"{p,-7} 순환 {W.Length} 큐가 {CAP} 를 넘을 때까지 0 을 피함 {W.Length-fail.Count} 쓴 입력 {string.Join(",",used.Where(x=>x>0))} 걸음 {tot:N0} {sw.Elapsed.TotalSeconds:0}s 실패 {string.Join(" ; ",fail.Take(3))}"); }
