using System.Diagnostics;
// 진짜 격자에서 무작위 배치를 글자 단위로 돌린다. 글자: 0 S 1 R 2 C 3 T 4 D 5 D 6 H 7 P. 모음: 0-7 방향(dr,dc), 8 통과 9 가로만 되돌림 10 세로만 11 둘 다
class Prog { static readonly int[] DR={0,0,0,0,1,2,-1,-2},DC={1,2,-1,-2,0,0,0,0};
 static void Main(string[] av){ double lim=double.Parse(av[0]); int target=int.Parse(av[1]); long total=0; var tot=new long[12]; var pats=new Dictionary<string,long>(); var ex=new List<string>(); object lk=new(); var sw=Stopwatch.StartNew();
  Parallel.For(0,6,th=>{ var rng=new Random(1000+th); var loc=new long[12]; long n=0; var lp=new Dictionary<string,long>(); var lex=new List<string>(); var g=new int[7,7]; var vow=new int[8]; var kind=new int[200000]; var id=new int[200000];
   while(sw.Elapsed.TotalSeconds<lim){ for(int rep=0;rep<2000;rep++){ n++; int H=rng.Next(1,7),Wd=rng.Next(1,8); if(H*Wd<8)continue; for(int i=0;i<H;i++)for(int j=0;j<Wd;j++)g[i,j]=-1; int rS=0,cS=0; for(int k=0;k<8;k++){int a,b;do{a=rng.Next(H);b=rng.Next(Wd);}while(g[a,b]>=0);g[a,b]=k;vow[k]=rng.Next(4)==0?rng.Next(8,12):rng.Next(8);if(k==0){rS=a;cS=b;}}
     // 상 에서 빈 큐로 시작
     int r=rS,c=cS,d=rng.Next(8),dr=DR[d],dc=DC[d]; int qh=0,qt=0,rd=0,res=-1; long steps=0,lastq=0; int fc=0,fcRd=0,idRd=-5; 
     while(true){ if(++steps>lastq+3000){res=8;break;} int x=g[r,c]; bool fw=true; int len=qt-qh;
       if(x<0){} else { if(x==6){res=len>0?6:7;break;} if(x==7){res=5;break;}
         // kind: 0 영, 1 자유 글자, 2 상수(0 아님)
         switch(x){ case 1: kind[qt]=rd<2?2:1; id[qt]=rd; qt++; rd++; lastq=steps; if(rd%200==0&&rd>0){ if(rd<target&&rd>200&&fc==fcRd){res=10;break;} fcRd=fc; } if(false){fcRd=fc;idRd=id[qh];} if(rd>=target){res=9;} break;
           case 2: if(len==0){fw=false;break;} fw=kind[qh]!=0; if(kind[qh]==1&&!(len>1&&kind[qh+1]==1&&id[qh+1]==id[qh])){res=1;break;} qh++; if(len>1&&(kind[qh]!=kind[qh-1]||(kind[qh]!=0&&id[qh]!=id[qh-1])))fc++; break;
           case 3: if(len<2){fw=false;break;} { int fk=kind[qh],fi=id[qh];  int a=qh,b=qh+1; int ka=kind[a],kb=kind[b],ia=id[a],ib=id[b]; qh+=2; if(ka==1&&kb==1){ if(ia!=ib){res=2;break;} if(!(len>2&&kind[qh]==1&&id[qh]==ia)){res=1;break;} kind[qt]=0;id[qt]=0;qt++; } else if(ka==0&&kb==0){kind[qt]=0;qt++;} else if(ka==1||kb==1){kind[qt]=1;id[qt]=ka==1?ia:ib;qt++;} else if(ka==2&&kb==2&&ia==ib){kind[qt]=0;qt++;} else {kind[qt]=2;id[qt]=ka==0?ib:kb==0?ia:-1-ia-ib;qt++;} if(qh<qt&&(kind[qh]!=fk||(fk!=0&&id[qh]!=fi)))fc++; } break;
           case 4: case 5: if(len==0){fw=false;break;} if(qh==0){ if(qt>199000){res=8;break;} for(int i=qt-1;i>=0;i--){kind[i+50]=kind[i];id[i+50]=id[i];} qh+=50;qt+=50; } qh--; kind[qh]=kind[qh+1]; id[qh]=id[qh+1]; break; }
         if(res>=0)break; if(qt>199000){res=8;break;}
         int v=vow[x]; if(v<8){dr=DR[v];dc=DC[v];} else if((dc!=0&&(v==9||v==11))||(dr!=0&&(v==10||v==11))){dr=-dr;dc=-dc;} if(!fw){dr=-dr;dc=-dc;} }
       r+=dr;c+=dc; if(r<0)r=H-1;else if(r>=H)r=0; if(c<0)c=Wd-1;else if(c>=Wd)c=0; }
     loc[res]++; if(res==9){ // 큐의 꼴: 글자 사이 0 의 수의 집합
        var s=new SortedSet<int>(); int run=-1; for(int i=qh;i<qt;i++){ if(kind[i]!=0){ if(run>=0&&!(kind[i]==1&&i>qh&&kind[i-1]==1&&id[i]==id[i-1]))s.Add(run); run=0; } else if(run>=0)run++; } int ll=0,cl=0; for(int i=qh+1;i<qt;i++)if(kind[i]!=0&&kind[i-1]!=0&&id[i]!=id[i-1]){if(kind[i]==1&&kind[i-1]==1)ll++;else cl++;} string key=string.Join(",",s)+(s.Contains(0)?$" 글자끼리 {(ll>0?"있음":"없음")} 상수와 {cl}":""); lp[key]=lp.GetValueOrDefault(key)+1; if((lex.Count<3||ll>0)){var sb=new System.Text.StringBuilder(key+" | ");for(int i=0;i<H;i++){for(int j=0;j<Wd;j++)sb.Append(g[i,j]<0?".":"SRCTDEHP"[g[i,j]]+(vow[g[i,j]]<8?new[]{"r1","r2","l1","l2","d1","d2","u1","u2"}[vow[g[i,j]]]:new[]{"=","-","|","+"}[vow[g[i,j]]-8]));sb.Append('/');} lex.Add(sb.ToString());} } } }
   lock(lk){ total+=n; for(int i=0;i<12;i++)tot[i]+=loc[i]; foreach(var kv in lp)pats[kv.Key]=pats.GetValueOrDefault(kv.Key)+kv.Value; ex.AddRange(lex);} });
  string[] nm={"?","잃음","합침","","","맣","ㅎ(큐 있음)","ㅎ(빈 큐)","끝없음","끝까지 지킴","맨 앞이 그대로"}; Console.WriteLine($"배치 {total}"); for(int i=0;i<11;i++)if(tot[i]>0)Console.WriteLine($"  {nm[i]} {tot[i]}"); foreach(var kv in pats.OrderByDescending(k=>k.Value))Console.WriteLine($"  지킨 것의 0 개수 {{{kv.Key}}}: {kv.Value}"); foreach(var e in ex.OrderByDescending(x=>x.Contains("있음")).Take(6))Console.WriteLine("   "+e); } }
