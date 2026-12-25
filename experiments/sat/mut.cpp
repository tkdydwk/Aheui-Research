// neutral-drift search on control-flow graphs. mut start.cfg seconds seed [T]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u64;
const char*ON[]={"방","빠","파","마","바","반","받","다","타","자","차","따","나","라","사","산","삳","상","샇","싸","싼","싿","쌍","쌓","망","맣","밟","하","아","밤","발","밦","밝","밣"}; const int NO=34; enum{RD,DUP,SWP,POP,P0,P2,P3,ADD,SUB,CMP,BR,MUL,DIV,MOD,S0,S1,S2,SQ,SP,M0,M1,M2,MQ,MP,PRN,PRC,P9,HLT,NOP,P4,P5,P6,P7,P8};
struct Nd{unsigned char op,f,r;}; struct Pg{int n;Nd a[40];};
struct xo{u64 s;u64 operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}} rg; inline int rnd(int n){return (rg()>>11)%n;}
const int CAP=64; struct Sto{ll d[CAP*8];int b,e;}; static Sto st[5]; ll lastp; 
vector<vector<int>> tests; long evs=0,steps=0;
static const unsigned char need[NO]={0,1,2,1,0,0,0,2,2,2,1,2,2,2,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0};
bool runT(const Pg&g,const vector<int>&t,const vector<int>&so){ int N=t.size(); for(auto&s:st)s.b=s.e=CAP; lastp=0; int sel=0,pc=0,rd=-1,out=0; bool sep=true; int lim=60+N*50+N*N*45; 
 for(int k=0;k<lim;k++){ const Nd&x=g.a[pc]; int op=x.op; Sto&s=st[sel]; int sz=s.e-s.b; if(sz<need[op]){pc=x.r;continue;} if(s.e>CAP*8-4||sz>30||s.b<4)return false; bool q=sel==3;
  auto pop=[&]{return q?s.d[s.b++]:s.d[--s.e];}; auto push=[&](int i,ll v){Sto&z=st[i]; z.d[z.e++]=v; if(i==4)lastp=v;};
  switch(op){case RD: if(rd>=N)return false; push(sel,rd<0?N:t[rd]);rd++;break; case DUP:if(q){s.b--;s.d[s.b]=s.d[s.b+1];}else push(sel,sel==4?lastp:s.d[s.e-1]);break; case SWP:if(q)swap(s.d[s.b],s.d[s.b+1]);else swap(s.d[s.e-1],s.d[s.e-2]);break; case POP:pop();break; case P0:push(sel,0);break;case P2:push(sel,2);break;case P3:push(sel,3);break;case P9:push(sel,9);break;case P4:case P5:case P6:case P7:case P8:push(sel,op-P4+4);break;
   case ADD:case SUB:case CMP:case MUL:case DIV:case MOD:{ll y=pop(),v=pop(),r; if(op==ADD)r=v+y;else if(op==SUB)r=v-y;else if(op==CMP)r=v>=y;else if(op==MUL)r=v*y;else {if(!y)return false; ll qq=v/y,m=v%y; if(m&&((m<0)!=(y<0))){qq--;m+=y;} r=op==DIV?qq:m;} if(llabs(r)>(1ll<<40))return false; s.d[s.e++]=r;break;}
   case BR: if(pop()==0){pc=x.r;continue;}break; case S0:case S1:case S2:case SQ:case SP:sel=op-S0;break; case M0:case M1:case M2:case MQ:case MP:push(op-M0,pop());break;
   case PRN:{ if(!sep||out>=N)return false; if(pop()!=so[out])return false; out++;sep=false;break;} case PRC:{ll v=pop(); if(v!=10||sep)return false; sep=true;break;}
   case HLT:{ steps+=k; if(out!=N)return false; if(sz==0)return true; ll v=q?s.d[s.b]:s.d[s.e-1]; return (v&255)==0;} case NOP:break;}
  pc=x.f; } return false; }
vector<vector<int>> sorted_; bool ok(const Pg&g){evs++; for(size_t i=0;i<tests.size();i++)if(!runT(g,tests[i],sorted_[i])){ if(i>0&&rnd(8)==0){swap(tests[i],tests[i-1]);swap(sorted_[i],sorted_[i-1]);} return false;} return true;}
int reach(const Pg&g,bool*v){memset(v,0,40);vector<int> q={0};v[0]=1;int c=0;while(q.size()){int x=q.back();q.pop_back();c++; if(g.a[x].op==HLT)continue; int y[2]={g.a[x].f,(need[g.a[x].op]>0)?g.a[x].r:g.a[x].f};for(int z:y)if(!v[z]){v[z]=1;q.push_back(z);}}return c;}
void show(const Pg&g){bool v[40];int c=reach(g,v);printf("%d\n",g.n);for(int i=0;i<g.n;i++)printf("%s %d %d\n",ON[g.a[i].op],g.a[i].f,g.a[i].r);printf("reach %d\n\n",c);fflush(stdout);}
int main(int c,char**v){ ifstream f(v[1]); Pg g; f>>g.n; for(int i=0;i<g.n;i++){string s;int a,b;f>>s>>a>>b;int k=0;while(k<NO&&s!=ON[k])k++;g.a[i]={(unsigned char)k,(unsigned char)a,(unsigned char)b};} double secs=atof(v[2]); rg.s=atoi(v[3])*7919ull+12345; 
 auto addt=[&](vector<int> t){auto s=t;sort(s.begin(),s.end());tests.push_back(t);sorted_.push_back(s);}; for(auto t:vector<vector<int>>{{4,-3,0},{0,4,-3},{-3,0,4},{4,0,-3},{0,-3,4},{-3,4,0},{5},{0},{-2},{1,0},{0,1},{-1,0},{7,-9},{3,9,-4,1},{1,2,3,4},{4,3,2,1},{2,-1,0,1},{-8,5,-7,6,0,1},{2,5,1,4,3,0},{12,-7,3,900,-1000,1000,0,5},{8,7,6,5,4,3,2,1,0,-1},{-5,-4,-3,-2,-1,0,1,2,3},{256,512,-256,0,1}})addt(t);
 if(!ok(g)){puts("start program is wrong");return 1;} bool vv[40]; int cur=reach(g,vv),best=cur; int extra=6; int N=min(39,g.n+extra); for(int i=g.n;i<N;i++)g.a[i]={NOP,(unsigned char)i,(unsigned char)i}; g.n=N; fprintf(stderr,"start ok reach %d\n",cur);
 auto T0=chrono::steady_clock::now(); long it=0,acc=0; Pg bg=g; int slack=c>4?atoi(v[4]):1; set<u64> seenBest; while(true){ if((++it&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-T0).count()>secs)break; Pg h=g; int m=1+rnd(4); reach(h,vv); int fr[40],nf=0,us[40],nu=0; for(int i=0;i<h.n;i++)(vv[i]?us[nu++]:fr[nf++])=i;
  for(int k=0;k<m;k++){int i=us[rnd(nu)]; switch(rnd(6)){case 0:h.a[i].op=rnd(NO);break; case 1:h.a[i].f=us[rnd(nu)];break;case 2:h.a[i].r=us[rnd(nu)];break; case 3:{ if(nf){int z=fr[rnd(nf)]; h.a[z].op=rnd(NO); bool w=rnd(3)==0; int t=w?h.a[i].r:h.a[i].f; h.a[z].f=t; h.a[z].r=rnd(2)?t:us[rnd(nu)]; (w?h.a[i].r:h.a[i].f)=z;}break;} case 4:{int j=us[rnd(nu)]; (rnd(2)?h.a[i].f:h.a[i].r)=h.a[j].f; break;} case 5:{ // bypass successor
     int j=h.a[i].f; h.a[i].f=h.a[j].f; break;} } }
  int r=reach(h,vv); if(r>best+slack||(r>cur&&rnd(4)))continue; if(!ok(h))continue; acc++; g=h; cur=r; if(getenv("POOL")&&r<=atoi(getenv("POOL"))&&it%7==0){ // canonical hash over reachable graph (BFS order)
   int id[40]; memset(id,-1,sizeof id); vector<int> q={0}; id[0]=0; u64 hh=7; for(size_t z=0;z<q.size();z++){int x=q[z]; hh=(hh^(g.a[x].op+1))*0x9E3779B97F4A7C15ull;hh^=hh>>31; if(g.a[x].op==HLT)continue; int y[2]={g.a[x].f,need[g.a[x].op]>0?g.a[x].r:g.a[x].f}; for(int w:y){if(id[w]<0){id[w]=q.size();q.push_back(w);} hh=(hh^(id[w]+100))*0x9E3779B97F4A7C15ull;hh^=hh>>31;}}
   if(seenBest.size()<200000&&seenBest.insert(hh).second&&rnd(getenv("PSKIP")?atoi(getenv("PSKIP")):50)==0){printf("pool\n");show(g);} }
  if(r<=best){ u64 hh=1; for(int i=0;i<g.n;i++)if(vv[i])hh=hh*31+g.a[i].op*7+1; if(r<=27&&seenBest.size()<400&&(it%50==0)){} } if(r<best){best=r;bg=g;printf("best %d at %ld\n",best,it);show(g);} }
 printf("END best %d it %ld acc %ld\n",best,it,acc); }
