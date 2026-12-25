// LNS on CFG: lns pool.txt targetN seconds seed out kmin kmax nodeLimit
#include "fast.h"
struct xo{u64 s;u64 operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}} rg; static inline int rnd(int n){return ((rg()>>20)*(u64)n)>>44;}
static inline double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct C{int n; int o[32],f[32],r[32];};
static int n; static signed char O[32],F[32],R[32]; static bool fresh[32]; // fresh: never referenced & fully unknown
struct S{ short pc,sel,rd,out; bool sep; int steps; int last; unsigned char e[5],b3; int d[5][28]; };
static vector<FT> T; static vector<int> LIM; static long nodes,limN; static bool stopf; static long found=0; static FILE*fo; static vector<int> opsAllowed; static unordered_set<u64> seenSol; static double tstop;
static u64 canonHash(){ int id[32]; memset(id,-1,sizeof id); int q[32],qn=0,h=0; q[qn++]=0;id[0]=0; while(h<qn){int x=q[h++]; if(F[x]>=0&&id[F[x]]<0){id[F[x]]=qn;q[qn++]=F[x];} if(R[x]>=0&&id[R[x]]<0){id[R[x]]=qn;q[qn++]=R[x];}} u64 hh=7; for(int i=0;i<qn;i++){int x=q[i]; hh=(hh^(u64)(O[x]+1+((F[x]>=0?id[F[x]]:-1)+1)*64+((R[x]>=0?id[R[x]]:-1)+1)*4096))*0x9E3779B97F4A7C15ull;hh^=hh>>31;} return hh; }
static int effN(){ int id[32]; memset(id,-1,sizeof id); int q[32],qn=0,h=0; q[qn++]=0;id[0]=0; while(h<qn){int x=q[h++]; if(F[x]>=0&&id[F[x]]<0){id[F[x]]=qn;q[qn++]=F[x];} if(R[x]>=0&&id[R[x]]<0){id[R[x]]=qn;q[qn++]=R[x];}} return qn; }
static void solution(){ FP g; g.n=n+0; for(int i=0;i<n;i++){g.o[i]=O[i]<0?HLT:O[i]; g.f[i]=F[i]<0?i:F[i]; g.r[i]=R[i]<0?i:R[i];} // don't-care edges: verify on full tests with self loops
 if(!okSmall(g,1)||!okFull(g))return; u64 h=canonHash(); if(!seenSol.insert(h).second)return; found++; // print canonical reachable
 int id[32]; memset(id,-1,sizeof id); int q[32],qn=0,hd=0; q[qn++]=0;id[0]=0; while(hd<qn){int x=q[hd++]; if(F[x]>=0&&id[F[x]]<0){id[F[x]]=qn;q[qn++]=F[x];} if(R[x]>=0&&id[R[x]]<0){id[R[x]]=qn;q[qn++]=R[x];}} fprintf(fo,"%d",qn); for(int i=0;i<qn;i++){int x=q[i];fprintf(fo," %d %d %d",O[x],O[x]==HLT?-1:(F[x]>=0?id[F[x]]:-1),R[x]>=0?id[R[x]]:-1);} fprintf(fo,"\n"); fflush(fo); }
static void initS(S&s){ s.pc=0;s.sel=0;s.rd=-1;s.out=0;s.sep=true;s.steps=0;s.last=0;memset(s.e,0,5);s.b3=0; }
static void go(S&s,int ti){ if(stopf)return; for(;;){ if(++s.steps>LIM[ti])return; const FT&t=T[ti]; int pc=s.pc; int op=O[pc];
  if(op<0){ if((++nodes&4095)==0&&(nodes>limN||now()>tstop)){stopf=true;return;} bool fr=fresh[pc]; fresh[pc]=false; s.steps--; for(int c:opsAllowed){ O[pc]=c; S z=s; go(z,ti); if(stopf)break; } O[pc]=-1; fresh[pc]=fr; return; }
  int sel=s.sel; bool q=sel==3; int*d=s.d[sel]; int h=q?s.e[3]-s.b3:s.e[sel]; bool fwd=true; int hlt=0;
  if(h<need[op])fwd=false; else { unsigned char&E=s.e[sel]; auto top=[&]{return q?d[s.b3]:d[E-1];}; auto pop=[&]{return q?d[s.b3++]:d[--E];}; auto push=[&](int i,int v)->bool{ if(s.e[i]>=27){ if(i==3&&s.b3>0){ int k=s.e[3]-s.b3; memmove(s.d[3],s.d[3]+s.b3,k*4); s.b3=0;s.e[3]=k; if(k>=27)return false; } else return false; } s.d[i][s.e[i]++]=v; if(i==4)s.last=v; return true; };
   switch(op){ case RD: if(s.rd>=t.N)return; {int v=s.rd<0?t.N:t.v[s.rd]; s.rd++; if(!push(sel,v))return;} break;
    case DUP: if(q){ if(s.b3>0){s.b3--;d[s.b3]=d[s.b3+1];} else { if(E>=27)return; for(int i=E;i>0;i--)d[i]=d[i-1]; E++; } } else { int v=sel==4?s.last:d[E-1]; if(!push(sel,v))return; } break;
    case SWP: if(q)swap(d[s.b3],d[s.b3+1]); else swap(d[E-1],d[E-2]); break; case POP:pop();break;
    case P0:if(!push(sel,0))return;break;case P2:if(!push(sel,2))return;break;case P3:if(!push(sel,3))return;break;case P9:if(!push(sel,9))return;break;case P4:case P5:case P6:case P7:case P8:if(!push(sel,op-P4+4))return;break;
    case ADD:case SUB:case CMP:case MUL:case DIV:case MOD:{ ll y=pop(),v=pop(),r; if(op==ADD)r=v+y;else if(op==SUB)r=v-y;else if(op==CMP)r=v>=y;else if(op==MUL)r=v*y;else{if(!y)return;ll qq=v/y,m=v%y;if(m&&((m<0)!=(y<0))){qq--;m+=y;}r=op==DIV?qq:m;} if(llabs(r)>1000000000)return; if(q){ if(!push(3,r))return; } else d[E++]=r; break;}
    case BR: if(pop()==0)fwd=false; break; case S0:case S1:case S2:case SQ:case SP:s.sel=op-S0;break;
    case M0:case M1:case M2:case MQ:case MP:{int v=pop(); if(!push(op-M0,v))return; break;}
    case PRN: if(!s.sep||s.out>=t.N||top()!=t.s[s.out])return; pop(); s.out++;s.sep=false;break; case PRC: if(s.sep||top()!=10)return; pop(); s.sep=true;break;
    case HLT: if(s.out!=t.N||(h&&(top()&255)))return; hlt=1;break; case NOP:break; } }
  if(hlt){ if(ti+1==(int)T.size()){solution();return;} initS(s); ti++; continue; }
  signed char&tg=fwd?F[pc]:R[pc]; if(tg>=0){s.pc=tg;continue;}
  if((++nodes&4095)==0&&(nodes>limN||now()>tstop)){stopf=true;return;} bool usedFresh=false; for(int x=0;x<n;x++){ if(fresh[x]){ if(usedFresh)continue; usedFresh=true; } tg=x; bool fr=fresh[x]; fresh[x]=false; S z=s; z.pc=x; go(z,ti); fresh[x]=fr; if(stopf)break; } tg=-1; return; } }
int main(int c,char**v){ initFast(); stdTests(); vector<C> P; auto loadP=[&]{ P.clear(); ifstream f(v[1]); string l; while(getline(f,l)){stringstream ss(l); C x; ss>>x.n; bool ok=true; for(int i=0;i<x.n;i++)if(!(ss>>x.o[i]>>x.f[i]>>x.r[i]))ok=false; if(ok)P.push_back(x);} }; loadP(); int target=atoi(v[2]); double secs=atof(v[3]); rg.s=atoll(v[4])*7919ull+12345; for(int i=0;i<20;i++)rg(); fo=fopen(v[5],"a"); int kmin=atoi(v[6]),kmax=atoi(v[7]); limN=atol(v[8]);
 for(auto t:vector<vector<int>>{{5},{1,0},{-1,2},{4,-3,0},{0,4,-3},{-3,0,4},{4,0,-3},{0,-3,4},{-3,4,0},{3,9,-4,1},{4,3,2,1},{1,2,3,4}})T.push_back(mkT(t)); for(auto&t:T)LIM.push_back(60+t.N*60+t.N*t.N*30);
 for(int k=0;k<NO;k++)if(k!=NOP)opsAllowed.push_back(k);
 double T0=now(),nr=60; long att=0,full=0,totNodes=0; map<int,array<long,3>> stat; int k=(kmin+kmax)/2; while(true){ double e=now()-T0; if(e>secs)break; if(e>nr){fprintf(stderr,"t %.0f att %ld complete %ld nodes %ld found %ld k %d\n",e,att,full,totNodes,found,k);nr+=60;}
  const C&p=P[rnd(P.size())]; // choose nodes to remove: p.n-target ; region holes
  int rem=p.n-target; if(rem<0)continue; k=kmin+rnd(kmax-kmin+1); // k nodes become unknown (after removal)
  // region: random walk/BFS from random node on undirected graph
  vector<vector<int>> adj(p.n); for(int i=0;i<p.n;i++)for(int y:{p.f[i],p.r[i]})if(y>=0){adj[i].push_back(y);adj[y].push_back(i);} vector<int> reg; vector<char> in(p.n,0); int st=rnd(p.n); reg.push_back(st);in[st]=1; while((int)reg.size()<k+rem){ vector<int> cand; for(int x:reg)for(int y:adj[x])if(!in[y])cand.push_back(y); int y; if(cand.empty()||rnd(6)==0)y=rnd(p.n); else y=cand[rnd(cand.size())]; if(in[y])continue; in[y]=1;reg.push_back(y);} 
  // new program: keep nodes not in region; node 0 must be the start: if start in region then a fresh node 0
  n=target; int id[32]; memset(id,-1,sizeof id); int nx=0; if(!in[0])id[0]=nx++; else nx=1; for(int i=1;i<p.n;i++)if(!in[i])id[i]=nx++; for(int i=0;i<n;i++){O[i]=F[i]=R[i]=-1;fresh[i]=true;} fresh[0]=false; for(int i=0;i<p.n;i++)if(!in[i]){int a=id[i];O[a]=p.o[i];fresh[a]=false;F[a]=p.f[i]>=0&&!in[p.f[i]]?id[p.f[i]]:-1;R[a]=p.r[i]>=0&&!in[p.r[i]]?id[p.r[i]]:-1;}
  int extra=rnd(4); for(int z=0;z<extra;z++){int a=rnd(n); if(O[a]<0)continue; int w=rnd(3); if(w==0)O[a]=-1; else if(w==1)F[a]=-1; else R[a]=-1;}
  nodes=0;stopf=false;tstop=now()+20; long f0=found; S s; initS(s); go(s,0); att++; totNodes+=nodes; auto&a=stat[k]; a[0]++; if(!stopf){full++;a[1]++;} a[2]+=nodes; if(found>f0){fprintf(stderr,"FOUND +%ld (k %d) at %.0f\n",found-f0,k,now()-T0);} }
 fprintf(stderr,"END att %ld complete %ld nodes %ld found %ld |",att,full,totNodes,found); for(auto&x:stat)fprintf(stderr," k%d:%ld/%ld avg %.0f",x.first,x.second[1],x.second[0],(double)x.second[2]/x.second[0]); fprintf(stderr,"\n"); }
