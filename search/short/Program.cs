using System.Diagnostics; using static Ops;
Console.OutputEncoding=new System.Text.UTF8Encoding(false); int W=Environment.GetEnvironmentVariable("LBT") is string wt?int.Parse(wt):Math.Max(1,Environment.ProcessorCount);
if(args[0]=="grow") return Grow.Main(args);
if(args[0]=="check") return Check(int.Parse(args[1]),int.Parse(args[2]));
if(args[0]=="checkr") return CheckR(int.Parse(args[1]),int.Parse(args[2]),double.Parse(args[3]));
if(args[0]=="run"){ // run 길이 한도 ㅅ정리 필수명령 폴더 [줄수]
    int total=int.Parse(args[1]),budget=int.Parse(args[2]); bool sl=args[3]=="1",kl=args[4]=="1"; string dir=args[5]; int only=args.Length>6?int.Parse(args[6]):0; int minC=kl?(sl?7:6):1; Directory.CreateDirectory(dir);
    var tests=new[]{ Test.Sort(3,1,12), Test.Sort(5), Test.Sort(-4,20,7,1), Test.Sort(0,-1), Test.Sort(2,1), Test.Sort(9,27,81), Test.Sort(10,-10,0,1000,-1000,5,4,3) };
    var shapes=Shape.All(total,minC).Where(s=>only==0||s.Length==only).Select(s=>new Shape(s)).Where(s=>s.Start>=0).ToList(); string logf=Path.Combine(dir,$"L{total}.tsv"); var done=File.Exists(logf)?File.ReadAllLines(logf).Select(l=>l.Split('\t')[0]).ToHashSet():new();
    var all=new Stats(); var sw=Stopwatch.StartNew(); long dt=0;
    foreach(var g in shapes){ if(done.Contains(g.ToString())) continue; var t0=sw.Elapsed.TotalSeconds; var tot=new Stats(); var surv=new HashSet<string>(); var hold=new HashSet<string>(); object lk=new(); var cl=new System.Collections.Concurrent.ConcurrentDictionary<long,byte>(); var th=new Thread[W]; int split=int.Parse(Environment.GetEnvironmentVariable("SPLIT")??"6");
        for(int w=0;w<W;w++){ int me=w; th[w]=new Thread(()=>{ long ord=0; var s=new Search2(g,tests,budget,sl,kl,null,tests.Select(t=>t.MinIn).ToArray()); s.SplitDepth=split; s.Primary=me==0; s.Claim=()=>cl.TryAdd(ord++,0);
            s.OnSurv=(q,_,_)=>{ lock(lk) surv.Add(q.Save()); }; s.OnHold=(q,t,_)=>{ lock(lk) hold.Add(q.Save()); }; s.Run(); Interlocked.Add(ref dt,s.DecT); lock(lk) tot.Add(s.St); },256<<20); th[w].Start(); }
        foreach(var t in th) t.Join(); all.Add(tot);
        File.AppendAllLines(Path.Combine(dir,$"L{total}.hold.txt"),hold); File.AppendAllLines(Path.Combine(dir,$"L{total}.surv.txt"),surv);
        File.AppendAllText(logf,$"{g}\t{tot.Nodes}\t{tot.Leaves}\t{tot.Wrong}\t{tot.Stuck}\t{tot.Loop}\t{tot.Halted}\t{tot.Mem}\t{tot.Slow}\t{tot.Hold}\t{tot.Surv}\t{sw.Elapsed.TotalSeconds-t0:F1}\n"); }
    Console.WriteLine($"길이 {total}: 모양 {shapes.Count}개 (이미 끝난 것 {done.Count}), 노드 {all.Nodes:N0}, 잎 {all.Leaves:N0} (틀림 {all.Wrong:N0}, 오류 {all.Stuck:N0}, 무한반복 {all.Loop:N0}, 일찍끝 {all.Halted:N0}, 메모리초과 {all.Mem:N0}, 한도초과 {all.Hold:N0}), 통과 {all.Surv:N0}, {sw.Elapsed.TotalSeconds:F1}초, 판정기 {dt/(double)Stopwatch.Frequency:F0}/{sw.Elapsed.TotalSeconds*W:F0} 스레드초");
    return 0; }
if(args[0]=="plant"){ // plant 파일 지울칸수 횟수 씨앗 : 옳은 코드에서 몇 칸을 지우고 되찾는지
    var rows=File.ReadAllText(args[1]).TrimEnd('\n','\r').Replace("\r","").Split('\n'); int k=int.Parse(args[2]),R=int.Parse(args[3]); var g=new Shape(rows.Select(x=>x.Length).ToArray()); int n=g.N; var txt=string.Concat(rows);
    int[] strokes={0,2,4,4,2,5,5,3,5,7,9,9,7,9,9,8,4,4,6,2,4,1,3,4,3,4,4,3}; var st=new Dictionary<int,int>{[0]=0,[21]=Q,[27]=P}; var op=new int[n]; var vo=new int[n];
    int St(int t){ if(!st.TryGetValue(t,out int x)) st[t]=x=st.Values.Count(v=>v<MAXST); return x; }
    for(int i=0;i<n;i++){ int z=txt[i]-0xAC00,l=z/588,v=z/28%21,t=z%28; op[i]=l switch{2=>DIV,3=>ADD,4=>MUL,5=>MOD,6=>t==21?PNUM:t==27?PCHR:POP,7=>t==21?RNUM:t==27?RCHR:PUSH+strokes[t],8=>DUP,9=>SEL+St(t),10=>MOV+St(t),12=>CMP,14=>BR,16=>SUB,17=>SWAP,18=>HALT,_=>NOP};
        vo[i]=v switch{0=>0,2=>4,4=>1,6=>5,8=>2,12=>6,13=>3,17=>7,18=>9,19=>10,20=>11,_=>8}; }
    var tests=new[]{ Test.Sort(3,1,12), Test.Sort(5), Test.Sort(-4,20,7,1), Test.Sort(0,-1), Test.Sort(2,1), Test.Sort(9,27,81), Test.Sort(10,-10,0,1000,-1000,5,4,3) }; int ok=0,miss=0; long nodes=0,hold=0; object lk=new(); int seed=int.Parse(args[4]);
    Parallel.For(0,R,new ParallelOptions{MaxDegreeOfParallelism=W},r=>{ var q=new Random(seed*1000+r); var free=Enumerable.Range(0,n).OrderBy(_=>q.Next()).Take(k).ToHashSet(); var s=new Search2(g,tests,200000,true,true,null,tests.Select(t=>t.MinIn).ToArray()); s.NStack=st.Values.Where(v=>v<MAXST).Max()+1;
        for(int i=0;i<n;i++) if(!free.Contains(i)){ s.Dom[i]=1UL<<op[i]; s.Src0[i]=0; s.Undef--; if(vo[i]<8){ s.Stat[i]=1; s.Mask[i]=1<<vo[i]; } else { s.Stat[i]=2; s.Kt[i]=1<<(vo[i]-8); } }
        bool found=false; s.OnHold=(_,_,_)=>{}; s.OnSurv=(x,_,_)=>{ bool m=true; foreach(int i in free){ if(x.Src0[i]<0) continue; if((x.Dom[i]>>op[i]&1)==0) m=false; if(vo[i]<8? (x.Stat[i]==2||(x.Mask[i]>>vo[i]&1)==0): x.Stat[i]==1||(x.Stat[i]==2&&(x.Kt[i]>>(vo[i]-8)&1)==0)) m=false; } if(m) found=true; };
        var th=new Thread(()=>s.Run(),256<<20); th.Start(); th.Join(); lock(lk){ if(found) ok++; else { miss++; Console.WriteLine($"놓침: 칸 {string.Join(",",free)} 글자 {string.Concat(free.Select(i=>txt[i]))}"); } nodes+=s.St.Nodes; hold+=s.St.Hold; } });
    Console.WriteLine($"{Path.GetFileName(args[1])}: {k}칸 지우기 {R}번, 되찾음 {ok}, 놓침 {miss}, 노드 {nodes:N0}, 한도초과 {hold:N0}"); return miss==0?0:1; }
if(args[0]=="part"){ // part 모양 예산 ㅅ정리 필수명령 폴더 조각수 조각번호
    bool relax=args[1][0]=='r'; var g=new Shape(args[1].TrimStart('r').Split(',').Select(int.Parse).ToArray()); int budget=int.Parse(args[2]); bool sl=args[3]=="1",kl=args[4]=="1"; string dir=args[5]; int Pn=int.Parse(args[6]),pi=int.Parse(args[7]); Directory.CreateDirectory(dir);
    var tests=new[]{ Test.Sort(3,1,12), Test.Sort(5), Test.Sort(-4,20,7,1), Test.Sort(0,-1), Test.Sort(2,1), Test.Sort(9,27,81), Test.Sort(10,-10,0,1000,-1000,5,4,3) }; int split=int.Parse(Environment.GetEnvironmentVariable("SPLIT")??"8");
    var tot=new Stats(); var surv=new HashSet<string>(); var hold=new HashSet<string>(); object lk=new(); var cl=new System.Collections.Concurrent.ConcurrentDictionary<long,byte>(); var th=new Thread[W]; long units=0; var sw=Stopwatch.StartNew();
    for(int w=0;w<W;w++){ int me=w; th[w]=new Thread(()=>{ long ord=0; var s=new Search2(g,tests,budget,sl,kl,null,tests.Select(t=>t.MinIn).ToArray()); s.Relax=relax; s.SplitDepth=split; s.Primary=me==0&&pi==0; s.Claim=()=>{ long o=ord++; return (o*2654435761L>>8)%Pn==pi&&cl.TryAdd(o,0); };
        s.OnSurv=(q,_,_)=>{ lock(lk) surv.Add(q.Save()); }; s.OnHold=(q,t,_)=>{ lock(lk) hold.Add(q.Save()); }; s.Run(); lock(lk){ tot.Add(s.St); units=ord; } },256<<20); th[w].Start(); }
    foreach(var t in th) t.Join(); string id=(relax?"r":"")+$"{g}/{Pn}/{pi}".Replace(',','_').Replace('/','-');
    File.WriteAllLines(Path.Combine(dir,id+".hold"),hold); File.WriteAllLines(Path.Combine(dir,id+".surv"),surv);
    string line=$"{g}\t{Pn}\t{pi}\t{tot.Nodes}\t{tot.Leaves}\t{tot.Wrong}\t{tot.Stuck}\t{tot.Loop}\t{tot.Halted}\t{tot.Mem}\t{tot.Slow}\t{tot.Hold}\t{tot.Surv}\t{sw.Elapsed.TotalSeconds:F1}"; File.WriteAllText(Path.Combine(dir,id+".tsv"),line+"\n"); Console.WriteLine(line+$"\t단위 {units}, 이 조각 {cl.Count}"); return 0; }
if(args[0]=="more"){ // more 입력 예산 출력 [시간제한초] : 남은 후보를 더 큰 예산으로 이어서
    var lines=File.ReadAllLines(args[1]).Distinct().OrderBy(x=>x.GetHashCode()).ToArray(); int budget=int.Parse(args[2]); double lim=args.Length>4?double.Parse(args[4]):1e9; var tests=new[]{ Test.Sort(3,1,12), Test.Sort(5), Test.Sort(-4,20,7,1), Test.Sort(0,-1), Test.Sort(2,1), Test.Sort(9,27,81), Test.Sort(10,-10,0,1000,-1000,5,4,3) };
    var tot=new Stats(); var hold=new HashSet<string>(); var surv=new HashSet<string>(); object lk=new(); int nxt=-1,did=0,skip=0; var per=new string[lines.Length]; long gt=0,gn=0,dt2=0,at=0; var sw=Stopwatch.StartNew(); var th=new Thread[W];
    for(int w=0;w<W;w++){ th[w]=new Thread(()=>{ while(true){ int i=Interlocked.Increment(ref nxt); if(i>=lines.Length) return; if(sw.Elapsed.TotalSeconds>lim){ lock(lk){ hold.Add(lines[i]); skip++; } continue; }
        var g=new Shape(lines[i].Split(';')[0].Split(',').Select(int.Parse).ToArray()); var s=new Search2(g,tests,budget,true,true,null,tests.Select(t=>t.MinIn).ToArray()); s.Load(lines[i]); s.AccBudget=30000; s.More=true;
        s.OnHold=(q,_,_)=>{ lock(lk) hold.Add(q.Save()); }; s.OnSurv=(q,_,_)=>{ lock(lk) surv.Add(q.Save()); }; s.Run(); lock(lk){ per[i]=$"{s.St.Leaves}\t{s.St.Mem}\t{s.St.Slow}\t{s.St.Loop}\t{s.St.Hold}\t{s.St.Surv}\t{lines[i]}"; tot.Add(s.St); did++; gt+=s.GrmT; gn+=s.GrmN; dt2+=s.DecT; at+=s.AccT; } } },256<<20); th[w].Start(); }
    foreach(var t in th) t.Join(); File.WriteAllLines(args[3],hold); File.WriteAllLines(args[3]+".res",per.Where(x=>x!=null)); if(surv.Count>0) File.AppendAllLines(args[3]+".surv",surv);
    if(Search2.Verify>0) Console.WriteLine($"가속기 검사: 일치 {Search2.VOk}, 끝까지 못 따라감(그동안 어긋남 없음) {Search2.VLong}, 불일치 {Search2.VBad}; 종류별 [{string.Join(' ',Search2.VK)}]");
    Console.WriteLine($"  그램 {gn}번 {gt/1e7:F1}초, 추상 {dt2/1e7:F1}초, 가속 {at/1e7:F1}초");
    Console.WriteLine($"후보 {lines.Length} 중 {did} 처리(건너뜀 {skip}): 틀림 {tot.Wrong}, 오류 {tot.Stuck}, 무한 {tot.Loop}, 일찍끝 {tot.Halted}, 메모리 {tot.Mem}, 느림 {tot.Slow}, 남음 {hold.Count}, 통과 {surv.Count}, {sw.Elapsed.TotalSeconds:F1}초"); return 0; }
if(args[0]=="same"){ // same 입력 출력 : 앞으로의 움직임이 같은 후보끼리 묶고 대표만 적는다
    var lines=File.ReadAllLines(args[1]); var keys=new string[lines.Length]; var tests=new[]{ Test.Sort(3,1,12), Test.Sort(5), Test.Sort(-4,20,7,1), Test.Sort(0,-1), Test.Sort(2,1), Test.Sort(9,27,81), Test.Sort(10,-10,0,1000,-1000,5,4,3) };
    Parallel.For(0,lines.Length,new ParallelOptions{MaxDegreeOfParallelism=W},i=>{ var g=new Shape(lines[i].Split(';')[0].Split(',').Select(int.Parse).ToArray()); var s=new Search2(g,tests,args.Length>3?int.Parse(args[3]):600,true,true,null,tests.Select(t=>t.MinIn).ToArray()); s.Load(lines[i]); string k=null; s.AnySel=args.Length>4; s.OnEof=(q,c)=>k=q.CurTest+":"+q.Future(c); s.OnHold=(q,t,c)=>{ if(k==null) k="H"+t+" in"+c.In+":"+q.Future(c); }; s.Run(); keys[i]=s.St.Leaves!=1?"갈림"+lines[i]:k??("없음"+lines[i]); }); // 실행이 한 갈래가 아닌 후보는 묶지 않는다
    var gs=lines.Zip(keys).GroupBy(x=>x.Second).OrderByDescending(x=>x.Count()).ToList(); File.WriteAllLines(args[2],gs.Select(x=>x.First().First)); File.WriteAllLines(args[2]+".keys",gs.Select(x=>x.Count()+"\t"+x.Key)); Console.WriteLine($"후보 {lines.Length}개 -> 서로 다른 움직임 {gs.Count}가지 (키 없음 {keys.Count(x=>x.StartsWith("없음"))}, 갈래가 여럿 {keys.Count(x=>x.StartsWith("갈림"))})"); return 0; }
if(args[0]=="show"){ var lines=File.ReadAllLines(args[1]); var rr=new Random(int.Parse(args[3])); var tests=new[]{ Test.Sort(3,1,12), Test.Sort(5), Test.Sort(-4,20,7,1), Test.Sort(0,-1), Test.Sort(2,1), Test.Sort(9,27,81), Test.Sort(10,-10,0,1000,-1000,5,4,3) };
    for(int k=0;k<int.Parse(args[2]);k++){ var l=lines[rr.Next(lines.Length)]; var g=new Shape(l.Split(';')[0].Split(',').Select(int.Parse).ToArray()); var s=new Search2(g,tests,int.Parse(args[4]),true,true,null,tests.Select(t=>t.MinIn).ToArray()); s.Load(l); int shown=0;
        s.OnHold=(q,t,c)=>{ if(shown++>0) return; Console.WriteLine(q.Dump()+" @"+t+$" cell {c.Cell} sel {c.Sel} in {c.In}"); for(int i=0;i<8;i++){ int n=c.Hi[i]-c.Lo[i]; if(n>0) Console.WriteLine($"  저장{i} n={n}: "+string.Join(" ",c.S[i].Skip(c.Lo[i]).Take(n).TakeLast(400).Take(260))); } }; s.Run(); } return 0; }
return 1;

int Check(int seed,int rounds){
    var r=new Random(seed); int[] all=Enumerable.Range(0,16).Concat(new[]{PUSH,PUSH+2,PUSH+5,PUSH+9,SEL,SEL+1,SEL+Q,SEL+P,MOV,MOV+1,MOV+Q,MOV+P}).ToArray(); long bad=0,passTot=0,progTot=0,rev=0; int nz=0; long holdT=0;
    var res=new object(); int nh=0; Parallel.For(0,rounds,new ParallelOptions{MaxDegreeOfParallelism=W},i=>{ Random q; lock(r) q=new Random(r.Next());
        int n=q.Next(2,5); int h=q.Next(1,4); var len=new int[h]; for(int j=0;j<n;j++) len[q.Next(h)]++; var g=new Shape(len); if(g.Start<0) return;
        int k=n==4?q.Next(2,4):q.Next(3,6); var ops=new HashSet<int>{HALT}; ops.Add(q.Next(2)==0?PNUM:PCHR); while(ops.Count<k) ops.Add(all[q.Next(all.Length)]); var os=ops.ToArray();
        string[] ins={"7\n","12\n3\n","","5"}; string inp=ins[q.Next(ins.Length)];
        // 목표 출력은 무작위 코드가 실제로 내는 출력에서 고른다
        string outp=null; for(int t=0;t<3000&&outp==null;t++){ var o1=Enumerable.Range(0,n).Select(_=>os[q.Next(os.Length)]).ToArray(); var v1=Enumerable.Range(0,n).Select(_=>q.Next(12)).ToArray(); var z=Probe(len,o1,v1,inp); if(z!=null&&z.Length>0) outp=z; }
        if(outp==null) return; var T=new[]{new Test{In=inp.ToCharArray(),Out=(outp+"\u0001").ToCharArray(),Name="t"}};
        var S=new List<(ulong[] op,int[] st,int[] mask,int[] kt,int[] src)>(); var se=new Search2(g,T,300,false,false,os); int holds=0;
        se.OnSurv=(x,_,_)=>S.Add(((ulong[])x.Dom.Clone(),(int[])x.Stat.Clone(),(int[])x.Mask.Clone(),(int[])x.Kt.Clone(),(int[])x.Src0.Clone())); se.OnHold=(x,_,_)=>{holds++;}; se.Run();
        long P=0,Bad=0,cnt=0,Rv=0; long tot=1; for(int j=0;j<n;j++) tot*=os.Length*12; if(tot>250000) return;
        var op=new int[n]; var vo=new int[n]; for(long code=0;code<tot;code++){ long z=code; for(int j=0;j<n;j++){ int y=(int)(z%(os.Length*12)); z/=os.Length*12; op[j]=os[y/12]; vo[j]=y%12; }
            bool? ok=Brute.Run(len,op,vo,T[0],300); cnt++; if(ok!=true&&code%7!=0) continue; bool cov=false; foreach(var s in S){ bool m=true; for(int j=0;j<n&&m;j++){ if(s.src[j]<0) continue; if((s.op[j]>>op[j]&1)==0){m=false;break;}
                    if(s.st[j]==1) m=vo[j]<8&&(s.mask[j]>>vo[j]&1)!=0; else if(s.st[j]==2) m=vo[j]>=8&&(s.kt[j]>>(vo[j]-8)&1)!=0; else if(vo[j]<8) m=(s.mask[j]>>vo[j]&1)!=0; else { m=false; int L=Lb(s.src[j],s.mask); for(int x=0;x<8;x++) if((L>>x&1)!=0&&(s.mask[j]>>Fk(vo[j]-8,x)&1)!=0) m=true; } }
                if(m){cov=true;break;} }
            if(ok==true){ P++; if(!cov) { Bad++; if(Bad==1) lock(res) Console.WriteLine($"놓침 {g} ops {string.Join(" ",op.Select(Name))} v {string.Join(",",vo)} in {inp.Replace("\n","/")} out {outp.Replace("\n","/")}"); } }
            else if(cov&&ok==false&&!vo.Any(v=>v>=8)) { Rv++; if(Rv==1) lock(res) Console.WriteLine($"헛통과 {g} ops {string.Join(" ",op.Select(Name))} v {string.Join(",",vo)} in {inp.Replace("\n","/")} out {outp.Replace("\n","/")}"); } }
        lock(res){ bad+=Bad; passTot+=P; progTot+=cnt; rev+=Rv; if(P>0) nz++; holdT+=holds; } });
    Console.WriteLine($"코드 {progTot:N0}개 중 정답 {passTot:N0}개 (정답이 있는 문제 {nz}개, 한도초과 {holdT}). 탐색이 놓친 것 {bad}, 잘못 통과시킨 것 {rev}"); return bad+rev==0?0:1; }
int Lb(int s,int[] mask){ if(s<8) return 1<<s; int m=mask[(s-8)>>1]; return ((s-8)&1)==0?m:((m&0x55)<<1)|((m&0xAA)>>1); }
int Fk(int k,int x){ bool v=(x&2)!=0; return k==0?x:k==2?x^1:k==1?(v?x^1:x):(v?x:x^1); }
string Probe(int[] len,int[] op,int[] vo,string inp){ var t=new Test{In=inp.ToCharArray(),Out=null,Name=""}; if(Brute.Run(len,op,vo,t,300)==true && Brute.SeenCells>=Math.Min(3,op.Length) && !Brute.Got.Contains('\uFFFD')) return Brute.Got; return null; }

// 완화 탐색 검사: 실제 격자의 옳은 코드마다, 완화 탐색의 통과 목록에 같은 명령·같은 이동 그래프가 있어야 한다
int CheckR(int seed,int rounds,double lim){ var r=new Random(seed); int[] all=Enumerable.Range(0,16).Concat(new[]{PUSH,PUSH+2,PUSH+5,PUSH+9,SEL,SEL+1,SEL+Q,SEL+P,MOV,MOV+1,MOV+Q,MOV+P}).ToArray(); long good=0,miss=0,pas=0; int probs=0; var cnts=new int[8]; var res=new object(); var sw=Stopwatch.StartNew();
    Parallel.For(0,rounds,new ParallelOptions{MaxDegreeOfParallelism=W},i=>{ if(sw.Elapsed.TotalSeconds>lim) return; Random q; lock(r) q=new Random(r.Next()); int maxv=Search2.Pass==0?8:12;
        int n=q.Next(2,6); int cells=n+q.Next(0,7); int h=q.Next(1,5); var len=new int[h]; for(int j=0;j<cells;j++) len[q.Next(h)]++; if(new Shape(len).Start<0) return; int k=n>=4?3:q.Next(3,5);
        var isL=new bool[cells]; void Mix(){ Array.Clear(isL); foreach(int z in Enumerable.Range(0,cells).OrderBy(_=>q.Next()).Take(n)) isL[z]=true; } Mix();
        var ops=new HashSet<int>{HALT}; ops.Add(q.Next(2)==0?PNUM:PCHR); while(ops.Count<k) ops.Add(all[q.Next(all.Length)]); var os=ops.ToArray(); string[] ins={"7\n","12\n3\n","","5"}; string inp=ins[q.Next(ins.Length)]; string outp=null;
        Brute.Path=null; for(int t=0;t<3000&&outp==null;t++){ Mix(); var o1=Enumerable.Range(0,cells).Select(z=>isL[z]?os[q.Next(os.Length)]:NOP).ToArray(); var v1=Enumerable.Range(0,cells).Select(z=>isL[z]?q.Next(maxv):8).ToArray(); var z=Probe(len,o1,v1,inp); if(z!=null&&z.Length>0) outp=z; } if(outp==null) return;
        var T=new[]{new Test{In=inp.ToCharArray(),Out=(outp+"\u0001").ToCharArray(),Name="t"}}; var S=new List<(ulong[] op,int[] src,int[] st,int[] tf,int[] tp)>(); var se=new Search2(new Shape(new[]{n}),T,300,false,false,os){Relax=true};
        se.OnSurv=(x,_,_)=>S.Add(((ulong[])x.Dom.Clone(),(int[])x.Src0.Clone(),(int[])x.Stat.Clone(),(int[])x.Tf.Clone(),(int[])x.Tp.Clone())); se.OnHold=(_,_,_)=>{}; se.Run(); lock(res) cnts[n]++; long G=0,M=0,PV=0;
        var op=new int[cells]; var vo=new int[cells]; for(int t=0;t<100000;t++){ Mix(); for(int j=0;j<cells;j++){ op[j]=isL[j]?os[q.Next(os.Length)]:NOP; vo[j]=isL[j]?q.Next(maxv):8; } Brute.Path=new(); if(Brute.Run(len,op,vo,T[0],300)!=true) continue; var path=Brute.Path.Where(x=>isL[x.Item1]).ToList(); G++; for(int j=0;j<cells;j++) if(isL[j]&&vo[j]>=8&&path.Any(x=>x.Item1==j)){ PV++; break; }
            var id=new Dictionary<int,int>(); foreach(var (c,_) in path) if(!id.ContainsKey(c)) id[c]=id.Count; bool cov=false;
            foreach(var s in S){ bool m=true; foreach(var (c,x) in id) if(s.src[x]<0||(s.op[x]>>op[c]&1)==0){m=false;break;} for(int e=0;m&&e+1<path.Count;e++){ int a=id[path[e].Item1],f=path[e].Item2,b=id[path[e+1].Item1]; if(s.st[a]!=2){ if(s.tf[2*a+f]!=b) m=false; } else if(!Enumerable.Range(0,8).Any(z=>s.tp[8*a+z]==b)) m=false; } if(m){cov=true;break;} }
            if(!cov){ M++; if(M==1) lock(res) Console.WriteLine($"놓침 {string.Join(",",len)} ops {string.Join(" ",op.Select(Name))} v {string.Join(",",vo)} in {inp.Replace("\n","/")} out {outp.Replace("\n","/")}"); } }
        Brute.Path=null; lock(res){ good+=G; miss+=M; pas+=PV; if(G>0) probs++; } });
    Console.WriteLine("글자 수별 문제: "+string.Join(" ",cnts)); Console.WriteLine($"완화 탐색 검사: 문제 {probs}개, 옳은 코드 {good:N0}개(되튕기는 모음 포함 {pas:N0}개), 놓침 {miss}"); return miss==0?0:1; }
