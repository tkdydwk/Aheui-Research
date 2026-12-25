// growth of exhaustive lazy CFG search with n totally unknown nodes; counts nodes. grow n [loss] [nodelimit] testorder
#include "fast.h"
static int n; static signed char O[40],F[40],R[40]; static bool fresh[40]; const int MX=16;
struct S{ unsigned char pc,sel,out,sep; signed char rd; unsigned char ti; short steps; unsigned char cnt[6]; short last; unsigned char e[6],b3,tot; int pw; short d[6][MX]; };
static inline void cp(S&z,const S&s){ memcpy(&z,&s,offsetof(S,d)); for(int i=0;i<5;i++){int k=s.e[i]; if(k>8)memcpy(z.d[i],s.d[i],32); else memcpy(z.d[i],s.d[i],16);} }
static inline bool same(const S&a,const S&b){ if(a.pc!=b.pc||a.sel!=b.sel||a.out!=b.out||a.sep!=b.sep||a.rd!=b.rd||a.last!=b.last||a.tot!=b.tot||a.b3-a.e[3]!=b.b3-b.e[3])return false; for(int i=0;i<5;i++)if(i!=3){ if(a.e[i]!=b.e[i]||memcmp(a.d[i],b.d[i],2*a.e[i]))return false;} return !memcmp(a.d[3]+a.b3,b.d[3]+b.b3,2*(a.e[3]-a.b3)); }
struct TT{int N; short v[8],s[8];}; static vector<TT> T; static vector<int> LIM,TOT; static long nodes=0,limN,sols=0,lim1=0; static bool stopf=false,useLoss=true; static int opsA[40],nOps=0; static int maxUsedStack; static long byDepth[40]; static int assigned=0; static int kinds;
static inline void initS(S&s,int ti){ memset(&s,0,offsetof(S,d)); s.rd=-1;s.sep=1;s.ti=ti; s.pw=8; }
static inline int ix(int v){ return (v>=107&&v<=807&&v%100==7)?v/100-1:-1; }
static bool s1used=false; // canonical stacks: S2 only after S1 used
static u32 have=0; static const u32 REQ=(1u<<RD)|(1u<<PRN)|(1u<<PRC)|(1u<<HLT)|(1u<<BR)|(1u<<DUP);
static void go(S&s){ if(stopf)return; S sv; bool havesv=false; for(;;){ if(++s.steps>LIM[s.ti]){lim1++;return;} const TT&t=T[s.ti]; const int pc=s.pc; const int op=O[pc];
  if(op<0){ if(++nodes>limN){stopf=true;return;} bool fr=fresh[pc]; fresh[pc]=false; assigned++; byDepth[assigned]++; int left=n-assigned; s.steps--; S z; for(int i=0;i<nOps;i++){ int o=opsA[i]; bool su=s1used; if((o==S2||o==M2)&&!s1used)continue; if(o==S1||o==M1)s1used=true; u32 h0=have; have|=1u<<o; if(__builtin_popcount(REQ&~have)<=left){ O[pc]=o; cp(z,s); go(z);} have=h0; s1used=su; if(stopf)break; } O[pc]=-1; fresh[pc]=fr; assigned--; return; }
  if(havesv&&same(s,sv))return; if(s.steps==s.pw){cp(sv,s);havesv=true;s.pw=s.pw*2;}
  const int sel=s.sel; short*d=s.d[sel]; unsigned char&E=s.e[sel]; bool fwd=true; const int h=sel==3?E-s.b3:E;
  auto inc=[&](int v){int k=ix(v); if(k>=0)s.cnt[k]++; s.tot++;}; auto dec=[&](int v)->bool{ s.tot--; int k=ix(v); if(k>=0&&--s.cnt[k]==0&&useLoss&&k>=s.out)return false; return true;};
  if(h<need[op])fwd=false; else { auto pop=[&]()->int{return sel==3?d[s.b3++]:d[--E];}; auto push=[&](int i,int v)->bool{ unsigned char&e=s.e[i]; if(e>=MX){ if(i==3&&s.b3>0){int c=e-s.b3;memmove(s.d[3],s.d[3]+s.b3,c*2);s.b3=0;e=c;} else return false; } s.d[i][e++]=v; if(i==4)s.last=v; return true; };
   switch(op){
    case RD: if(s.rd>=t.N)return; {int v=s.rd<0?t.N:t.v[s.rd]; s.rd++; if(!push(sel,v))return; inc(v);} break;
    case DUP: if(sel==3){ if(s.b3>0){s.b3--;d[s.b3]=d[s.b3+1];} else { if(E>=MX)return; for(int i=E;i>0;i--)d[i]=d[i-1]; E++; } inc(d[s.b3]); } else { int v=sel==4?s.last:d[E-1]; if(!push(sel,v))return; inc(v);} break;
    case SWP: if(sel==3)swap(d[s.b3],d[s.b3+1]); else swap(d[E-1],d[E-2]); break; case POP: if(!dec(pop()))return; break;
    case P0:case P2:case P3:case P9:case P4:case P5:case P6:case P7:case P8:{int v=op==P0?0:op==P2?2:op==P3?3:op==P9?9:op-P4+4; if(!push(sel,v))return; s.tot++; break;}
    case ADD:case SUB:case CMP:case MUL:case DIV:case MOD:{ int y=pop(),v=pop(); long r; if(op==ADD)r=v+y;else if(op==SUB)r=v-y;else if(op==CMP)r=v>=y;else if(op==MUL)r=(long)v*y;else{if(!y)return;int q=v/y,m=v%y;if(m&&((m<0)!=(y<0))){q--;m+=y;}r=op==DIV?q:m;} if(labs(r)>30000)return; { int k=ix(r); if(k>=0)s.cnt[k]++; s.tot++; } bool a=dec(y),b=dec(v); if(!a||!b)return; if(sel==3){ if(!push(3,r))return; } else d[E++]=r; break;}
    case BR:{ int v=pop(); if(!dec(v))return; if(v==0)fwd=false; break;} case S0:case S1:case S2:case SQ:case SP:s.sel=op-S0;break;
    case M0:case M1:case M2:case MQ:case MP:{int v=pop(); if(!push(op-M0,v))return; break;}
    case PRN:{ if(!s.sep||s.out>=t.N)return; int v=pop(); if(v!=t.s[s.out])return; s.out++;s.sep=0; dec(v); break;} case PRC:{ if(s.sep)return; int v=pop(); if(v!=10)return; s.tot--; s.sep=1;break;}
    case HLT:{ if(s.out!=t.N)return; if(h){int v=sel==3?d[s.b3]:d[E-1]; if(v&255)return;} if(s.ti+1==(int)T.size()){sols++;return;} initS(s,s.ti+1); havesv=false; continue; } }
   if(s.tot>TOT[s.ti])return; }
  signed char&tg=fwd?F[pc]:R[pc]; if(tg>=0){s.pc=tg;continue;}
  if(++nodes>limN){stopf=true;return;} bool usedFresh=false; S z; for(int x=0;x<n;x++){ if(fresh[x]){ if(usedFresh)continue; usedFresh=true; } tg=x; cp(z,s); z.pc=x; go(z); if(stopf)break; } tg=-1; return; } }
int main(int c,char**v){ n=atoi(v[1]); useLoss=atoi(v[2]); limN=atol(v[3]); int ord=atoi(v[4]); auto mk=[&](vector<int> r){TT t; t.N=r.size(); for(size_t i=0;i<r.size();i++){t.v[i]=107+100*r[i];t.s[i]=107+100*i;} return t;}; vector<vector<int>> L; if(ord==0)L={{0},{1,0},{0,1},{2,0,1},{1,2,0}}; else if(ord==1)L={{1,0},{0,1},{2,0,1}}; else L={{2,0,1},{1,2,0},{0,2,1},{1,0,2},{2,1,0},{0,1,2}}; for(auto&r:L){T.push_back(mk(r)); int N=r.size(); LIM.push_back(N==1?100:N==2?250:450); TOT.push_back(N==1?6:N==2?8:9);} for(int k:{RD,DUP,SWP,POP,P0,P2,P3,P4,P5,P6,P7,P8,P9,ADD,SUB,CMP,BR,MUL,DIV,MOD,S0,S1,S2,SQ,SP,M0,M1,M2,MQ,MP,PRN,PRC,HLT})opsA[nOps++]=k; for(int i=0;i<n;i++){O[i]=F[i]=R[i]=-1;fresh[i]=true;} auto t0=chrono::steady_clock::now(); S s; initS(s,0); go(s); printf("n %d loss %d ord %d nodes %ld%s sols %ld limhits %ld time %.1f | depth:",n,useLoss,ord,nodes,stopf?"+":"",sols,lim1,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); for(int i=1;i<=n;i++)printf(" %ld",byDepth[i]); puts(""); }
