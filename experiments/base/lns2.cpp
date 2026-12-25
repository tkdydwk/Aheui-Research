// faster LNS: lns2 pool.txt targetN seconds seed out nodeLimit [limfactor]
#include "fast.h"
struct xo{u64 s;u64 operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}} rg; static inline int rnd(int n){return ((rg()>>20)*(u64)n)>>44;}
static inline double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct C{int n; int o[32],f[32],r[32];};
static int n; static signed char O[40],F[40],R[40]; static bool fresh[40];
const int MX=16;
struct S{ unsigned char pc,sel,out,sep; signed char rd; unsigned char ti; short steps; int last; unsigned char e[5],b3; int d[5][MX]; };
static inline void cp(S&z,const S&s){ memcpy(&z,&s,offsetof(S,d)); for(int i=0;i<5;i++){int k=s.e[i]; for(int j=0;j<k;j++)z.d[i][j]=s.d[i][j];} }
static vector<FT> T; static vector<int> LIM; static long nodes,limN; static bool stopf; static long found=0; static FILE*fo; static int opsA[40],nOps=0; static unordered_set<u64> seenSol; static double tstop; static double limF=1;
static int order_(int*q){ int id[40]; memset(id,-1,sizeof id); int qn=0,h=0; q[qn++]=0;id[0]=0; while(h<qn){int x=q[h++]; if(O[x]==HLT)continue; if(F[x]>=0&&id[F[x]]<0){id[F[x]]=qn;q[qn++]=F[x];} if(R[x]>=0&&id[R[x]]<0){id[R[x]]=qn;q[qn++]=R[x];}} return qn; }
static void solution(){ FP g; g.n=n; for(int i=0;i<n;i++){g.o[i]=O[i]<0?HLT:O[i]; g.f[i]=F[i]<0?i:F[i]; g.r[i]=R[i]<0?i:R[i];} if(!okSmall(g,1)||!okFull(g))return; int q[40]; int qn=order_(q); int id[40]; for(int i=0;i<qn;i++)id[q[i]]=i; u64 hh=7; for(int i=0;i<qn;i++){int x=q[i]; int a=O[x]==HLT||F[x]<0?-1:id[F[x]],b=R[x]<0?-1:id[R[x]]; hh=(hh^(u64)(O[x]+1+(a+1)*64+(b+1)*4096))*0x9E3779B97F4A7C15ull;hh^=hh>>31;} if(!seenSol.insert(hh).second)return; found++; fprintf(fo,"%d",qn); for(int i=0;i<qn;i++){int x=q[i];fprintf(fo," %d %d %d",O[x],O[x]==HLT||F[x]<0?-1:id[F[x]],R[x]<0?-1:id[R[x]]);} fprintf(fo,"\n"); fflush(fo); }
static inline void initS(S&s,int ti){ s.pc=0;s.sel=0;s.rd=-1;s.out=0;s.sep=1;s.steps=0;s.last=0;s.ti=ti;memset(s.e,0,5);s.b3=0; }
static void go(S&s){ if(stopf)return; for(;;){ if(++s.steps>LIM[s.ti])return; const FT&t=T[s.ti]; const int pc=s.pc; const int op=O[pc];
  if(op<0){ if((++nodes&4095)==0&&(nodes>limN||now()>tstop)){stopf=true;return;} bool fr=fresh[pc]; fresh[pc]=false; s.steps--; S z; for(int i=0;i<nOps;i++){ O[pc]=opsA[i]; cp(z,s); go(z); if(stopf)break; } O[pc]=-1; fresh[pc]=fr; return; }
  const int sel=s.sel; int*d=s.d[sel]; unsigned char&E=s.e[sel]; bool fwd=true;
  if(sel!=3){ const int h=E; if(h<need[op])fwd=false; else switch(op){
    case RD: if(s.rd>=t.N||h>=MX)return; {int v=s.rd<0?t.N:t.v[s.rd]; s.rd++; d[E++]=v; if(sel==4)s.last=v;} break;
    case DUP: if(h>=MX)return; {int v=sel==4?s.last:d[h-1]; d[E++]=v;} break; case SWP:{int x=d[h-1];d[h-1]=d[h-2];d[h-2]=x;break;} case POP:E--;break;
    case P0:case P2:case P3:case P9:case P4:case P5:case P6:case P7:case P8:{ if(h>=MX)return; int v=op==P0?0:op==P2?2:op==P3?3:op==P9?9:op-P4+4; d[E++]=v; if(sel==4)s.last=v; break;}
    case ADD:E--;d[h-2]+=d[h-1];if(abs(d[h-2])>100000000)return;break;case SUB:E--;d[h-2]-=d[h-1];if(abs(d[h-2])>100000000)return;break;case CMP:E--;d[h-2]=d[h-2]>=d[h-1];break;
    case MUL:{E--;ll r=(ll)d[h-2]*d[h-1];if(llabs(r)>100000000)return;d[h-2]=r;break;} case DIV:case MOD:{E--;int y=d[h-1],v=d[h-2];if(!y)return;int q=v/y,m=v%y;if(m&&((m<0)!=(y<0))){q--;m+=y;}d[h-2]=op==DIV?q:m;break;}
    case BR: if(d[--E]==0)fwd=false; break; case S0:case S1:case S2:case SQ:case SP:s.sel=op-S0;break;
    case M0:case M1:case M2:case MQ:case MP:{int v=d[--E];int k=op-M0; if(s.e[k]>=MX){ if(k==3&&s.b3>0){int c=s.e[3]-s.b3;memmove(s.d[3],s.d[3]+s.b3,c*4);s.b3=0;s.e[3]=c;} else return;} s.d[k][s.e[k]++]=v; if(k==4)s.last=v; break;}
    case PRN: if(!s.sep||s.out>=t.N||d[h-1]!=t.s[s.out])return; E--; s.out++;s.sep=0;break; case PRC: if(s.sep||d[h-1]!=10)return; E--; s.sep=1;break;
    case HLT: if(s.out!=t.N||(h&&(d[h-1]&255)))return; if(s.ti+1==(int)T.size()){solution();return;} initS(s,s.ti+1); continue; } }
  else { if(s.b3>8){int c=E-s.b3;memmove(d,d+s.b3,c*4);s.b3=0;E=c;} const int h=E-s.b3; if(h<need[op])fwd=false; else { auto push=[&](int v){ if(E>=MX)return false; d[E++]=v; return true;}; switch(op){
    case RD: if(s.rd>=t.N)return; {int v=s.rd<0?t.N:t.v[s.rd]; s.rd++; if(!push(v))return;} break; case DUP: if(s.b3>0){s.b3--;d[s.b3]=d[s.b3+1];} else { if(E>=MX)return; for(int i=E;i>0;i--)d[i]=d[i-1]; E++; } break; case SWP:swap(d[s.b3],d[s.b3+1]);break; case POP:s.b3++;break;
    case P0:case P2:case P3:case P9:case P4:case P5:case P6:case P7:case P8:{int v=op==P0?0:op==P2?2:op==P3?3:op==P9?9:op-P4+4; if(!push(v))return; break;}
    case ADD:case SUB:case CMP:case MUL:case DIV:case MOD:{ ll y=d[s.b3++],v=d[s.b3++],r; if(op==ADD)r=v+y;else if(op==SUB)r=v-y;else if(op==CMP)r=v>=y;else if(op==MUL)r=v*y;else{if(!y)return;ll q=v/y,m=v%y;if(m&&((m<0)!=(y<0))){q--;m+=y;}r=op==DIV?q:m;} if(llabs(r)>100000000)return; if(!push(r))return; break;}
    case BR: if(d[s.b3++]==0)fwd=false; break; case S0:case S1:case S2:case SQ:case SP:s.sel=op-S0;break;
    case M0:case M1:case M2:case MP:{int v=d[s.b3++];int k=op-M0; if(s.e[k]>=MX)return; s.d[k][s.e[k]++]=v; if(k==4)s.last=v; break;} case MQ:{int v=d[s.b3++]; if(!push(v))return; break;}
    case PRN: if(!s.sep||s.out>=t.N||d[s.b3]!=t.s[s.out])return; s.b3++; s.out++;s.sep=0;break; case PRC: if(s.sep||d[s.b3]!=10)return; s.b3++; s.sep=1;break;
    case HLT: if(s.out!=t.N||(h&&(d[s.b3]&255)))return; if(s.ti+1==(int)T.size()){solution();return;} initS(s,s.ti+1); continue; } } }
  signed char&tg=fwd?F[pc]:R[pc]; if(tg>=0){s.pc=tg;continue;}
  if((++nodes&4095)==0&&(nodes>limN||now()>tstop)){stopf=true;return;} bool usedFresh=false; S z; for(int x=0;x<n;x++){ if(fresh[x]){ if(usedFresh)continue; usedFresh=true; } tg=x; bool fr=fresh[x]; fresh[x]=false; cp(z,s); z.pc=x; go(z); fresh[x]=fr; if(stopf)break; } tg=-1; return; } }
int main(int c,char**v){ initFast(); stdTests(); vector<C> P; auto loadP=[&]{ P.clear(); ifstream f(v[1]); string l; while(getline(f,l)){stringstream ss(l); C x; ss>>x.n; bool ok=true; for(int i=0;i<x.n;i++)if(!(ss>>x.o[i]>>x.f[i]>>x.r[i]))ok=false; if(ok)P.push_back(x);} }; loadP(); int target=atoi(v[2]); double secs=atof(v[3]); rg.s=atoll(v[4])*7919ull+12345; for(int i=0;i<20;i++)rg(); fo=fopen(v[5],"a"); limN=atol(v[6]); if(c>7)limF=atof(v[7]);
 for(auto t:vector<vector<int>>{{5},{1,0},{-1,2},{4,-3,0},{0,4,-3},{-3,0,4},{4,0,-3},{0,-3,4},{-3,4,0},{3,9,-4,1},{4,3,2,1},{1,2,3,4}})T.push_back(mkT(t)); 
 // step limits from pool statistics
 LIM.assign(T.size(),0); { vector<int> mx(T.size(),0); for(int z=0;z<200;z++){const C&p=P[rnd(P.size())]; n=p.n; for(int i=0;i<n;i++){O[i]=p.o[i];F[i]=p.f[i];R[i]=p.r[i];} for(size_t i=0;i<T.size();i++){ // count steps via cfg runner
     Pg g; g.n=n; for(int j=0;j<n;j++)g.a[j]={(unsigned char)O[j],(unsigned char)max(0,(int)F[j]),(unsigned char)max(0,(int)R[j])}; vector<int> tt(T[i].v,T[i].v+T[i].N),ss(T[i].s,T[i].s+T[i].N); resetVM(); int pc=0,k=0; for(;k<5000;k++){int r=doOp(g.a[pc].op,tt,ss); if(r>=2)break; pc=r?g.a[pc].f:g.a[pc].r;} mx[i]=max(mx[i],k);} } for(size_t i=0;i<T.size();i++){LIM[i]=mx[i]*1.5*limF+20;fprintf(stderr,"%d:%d ",T[i].N,mx[i]);} fprintf(stderr,"\n"); }
 for(int k:{RD,DUP,SWP,POP,P0,P2,P5,P9,ADD,SUB,CMP,BR,MUL,DIV,MOD,S0,S1,S2,SQ,SP,M0,M1,M2,MQ,MP,PRN,PRC,HLT})opsA[nOps++]=k; if(getenv("ALLOPS"))for(int k:{P3,P4,P6,P7,P8})opsA[nOps++]=k;
 double T0=now(),nr=60; long att=0,full=0,totNodes=0; map<pair<int,int>,array<double,4>> stat; while(true){ double e=now()-T0; if(e>secs)break; if(e>nr){fprintf(stderr,"t %.0f att %ld complete %ld nodes %ld found %ld\n",e,att,full,totNodes,found);nr+=60;}
  const C&p=P[rnd(P.size())]; int rem=p.n-target; if(rem<0)continue; int k=rnd(4); int extra=k==0?3+rnd(5):k==1?rnd(5):k==2?rnd(3):0; 
  vector<vector<int>> adj(p.n); for(int i=0;i<p.n;i++)for(int y:{p.f[i],p.r[i]})if(y>=0){adj[i].push_back(y);adj[y].push_back(i);} vector<int> reg; vector<char> in(p.n,0); int st=rnd(p.n); reg.push_back(st);in[st]=1; while((int)reg.size()<k+rem){ vector<int> cand; for(int x:reg)for(int y:adj[x])if(!in[y])cand.push_back(y); int y; if(cand.empty()||rnd(5)==0)y=rnd(p.n); else y=cand[rnd(cand.size())]; if(in[y])continue; in[y]=1;reg.push_back(y);} 
  n=target; int id[40]; memset(id,-1,sizeof id); int nx=0; if(!in[0])id[0]=nx++; else nx=1; for(int i=1;i<p.n;i++)if(!in[i])id[i]=nx++; if(nx>n)continue; for(int i=0;i<n;i++){O[i]=F[i]=R[i]=-1;fresh[i]=true;} fresh[0]=false; for(int i=0;i<p.n;i++)if(!in[i]){int a=id[i];O[a]=p.o[i];fresh[a]=false;F[a]=p.f[i]>=0&&!in[p.f[i]]?id[p.f[i]]:-1;R[a]=p.r[i]>=0&&!in[p.r[i]]?id[p.r[i]]:-1;}
  for(int z=0;z<extra;z++){int a=rnd(n); if(O[a]<0)continue; int w=rnd(5); if(w==0)O[a]=-1; else if(w<=2)F[a]=-1; else R[a]=-1;}
  nodes=0;stopf=false;tstop=now()+60; long f0=found; double t1=now(); S s; initS(s,0); go(s); att++; totNodes+=nodes; auto&a=stat[{k,extra}]; a[0]++; if(!stopf){full++;a[1]++;} a[2]+=nodes; a[3]+=now()-t1; if(found>f0){fprintf(stderr,"FOUND +%ld (k %d extra %d) at %.0f\n",found-f0,k,extra,now()-T0);} }
 fprintf(stderr,"END att %ld complete %ld nodes %ld found %ld rate %.0fk/s\n",att,full,totNodes,found,totNodes/(now()-T0)/1000); for(auto&x:stat)fprintf(stderr," k%d+%d: %.0f/%.0f avg nodes %.0f avg t %.2f\n",x.first.first,x.first.second,x.second[1],x.second[0],x.second[2]/x.second[0],x.second[3]/x.second[0]); }
