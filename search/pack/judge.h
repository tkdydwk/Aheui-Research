// 백준과 같은 판(rpaheui 1.2.2-24)의 컴파일, -O2 최적화, 실행을 옮긴 것
#pragma once
#include "machine_step.h"
#include <list>
namespace jd {
enum { J_HALT=18,J_NONE=11,B2=-3,B1=-2,JMP=-1,BRZ=14,SEL=9,MOV=10,PUSH_=7,DUP_=8,ADD_=3,SUB_=16,MUL_=4,DIV_=2,MOD_=5,CMP_=12,SWAP_=17,POP_=6,PNUM=19,PCHR=20,RNUM=21,RCHR=22 };
static const int REQ[23]={0,0,2,2,2,2,1,0,1,0,1,0,2,0,1,0,2,2,0,1,1,0,0}, DEL[23]={0,0,2,2,2,2,1,0,1,0,1,0,2,0,1,0,2,2,0,1,1,0,0}, ADDN[23]={0,0,1,1,1,1,0,1,2,0,0,0,1,0,0,0,1,2,0,0,0,1,1};
static inline int req(int o){return o==B2?2:o==B1?1:o==JMP?0:REQ[o];} static inline int del_(int o){return o<0?0:DEL[o];} static inline int add_(int o){return o<0?0:ADDN[o];}
static int OPJ[NOPS],VALJ[NOPS]; static const int STO[5]={0,4,7,21,27};
static void init(){ auto s=[&](int o,int j,int v=-1){OPJ[o]=j;VALJ[o]=v;}; s(RD,RNUM);s(RC,RCHR);s(DUP,DUP_);s(SWP,SWAP_);s(ADD,ADD_);s(SUB,SUB_);s(CMP,CMP_);s(BR,BRZ);s(MUL,MUL_);s(DIV,DIV_);s(MOD,MOD_);s(DROP,POP_);s(PRN,PNUM);s(PRC,PCHR);s(HLT,J_HALT); for(int i=0;i<10;i++)s(K0+i,PUSH_,i); for(int i=0;i<5;i++){s(S0+i,SEL,STO[i]);s(M0+i,MOV,STO[i]);} }
typedef pair<int,int> Ln; // op, operand (labels index label map)
struct Code{ vector<Ln> L; map<int,int> lab; };
static bool isBr(int o){return o==BRZ||o==B1||o==B2;} static bool isJ(int o){return isBr(o)||o==JMP;}
static void jump(Code&c){ for(auto&x:c.lab){ if(x.second>=0&&x.second<(int)c.L.size()){ auto&l=c.L[x.second]; if(l.first==JMP)x.second=c.lab[l.second]; } } }
static bool adjust(Code&c,const vector<char>&r){ if(r.size()!=c.L.size())return false; vector<int> us(r.size()); int k=0; for(size_t i=0;i<r.size();i++){us[i]=k;if(!r[i])k++;} vector<Ln> n; map<int,int> nl; for(size_t i=0;i<c.L.size();i++){ if(!r[i])continue; n.push_back(c.L[i]); if(isJ(c.L[i].first)){ int t=c.lab[c.L[i].second]; nl[c.L[i].second]=t>=0&&t<(int)us.size()?t-us[t]:1000000; } } c.L=n;c.lab=nl; return true; }
static vector<char> dead2(Code&c){ int n=c.L.size(); typedef array<int,28> A; vector<A> mn(n); for(auto&a:mn)a.fill(-1); struct Jb{int pc,sel;A s;}; deque<Jb> q; A z; z.fill(0); q.push_back({0,0,z}); auto ml=[](const A&a,const A&b){ if(a[0]==-1)return b; A r; for(int i=0;i<28;i++)r[i]=min(a[i],b[i]); return r; };
  while(!q.empty()){ Jb j=q.front(); q.pop_front(); int pc=j.pc,sel=j.sel; A s=j.s; while(pc<n){ int st=s[sel]; int op=c.L[pc].first,v=c.L[pc].second; A m=mn[pc]; if(m[sel]>=0){ int d=m[sel]-s[sel]; if(d<=add_(op)-del_(op)&&ml(m,s)==m)break; }
     if(op==B1||op==B2){ if(st>=req(op)){pc++;continue;} mn[pc]=ml(m,s); q.push_back({c.lab[v],sel,s}); }
     else { mn[pc]=ml(m,s); st-=del_(op); if(st<0)st=0; st+=add_(op); s[sel]=st; if(op==BRZ)q.push_back({c.lab[v],sel,s}); else if(op==JMP){pc=c.lab[v];continue;} else if(op==SEL){ mn[pc]=ml(m,s); sel=v; } else if(op==MOV)s[v]+=1; else if(op==J_HALT)break; }
     pc++; } } vector<char> r(n); for(int i=0;i<n;i++)r[i]=mn[i][0]>=0; return r; }
static void order(Code&c){ auto&L=c.L; for(int gi=0;gi<300;gi++){ int n=L.size(); vector<int> jm(n,-1),jr(n,-2); for(int d=0;d<n;d++)if(L[d].first==JMP){ int t=c.lab[L[d].second]; jm[d]=t; if(t<n){ if(jr[t]!=-2)jr[t]=-1; else jr[t]=d; } } bool ch=false;
   for(int i=1;i<n;i++){ if(jr[i]==-2)continue; int f=jr[i]; if(f==-1)continue; if(jm[i-1]<0)continue; int ix=i; bool brk=false; while(ix+1<n){ ix++; if(jm[ix]>=0){brk=true;break;} if(jr[ix]!=-2){ix=-1;brk=true;break;} if(isBr(L[ix].first)){ix=-1;brk=true;break;} } if(!brk)ix=-1; if(ix<0)continue; if(ix==f)continue;
     int size=ix-i+1; if(ix<f){ int diff=f-size; for(auto&x:c.lab){int d=x.second; if(i<=d&&d<=ix)x.second+=diff-1; else if(ix<d&&d<=f)x.second-=size; else if(f<d)x.second-=1;} vector<Ln> r(L.begin(),L.begin()+i); if((ix+1)<(f))r.insert(r.end(),L.begin()+ix+1,L.begin()+f); if((i)<(ix+1))r.insert(r.end(),L.begin()+i,L.begin()+ix+1); r.insert(r.end(),L.begin()+f+1,L.end()); L=r; }
     else { int diff=i-f; for(auto&x:c.lab){int d=x.second; if(i<=d&&d<=ix)x.second-=diff; else if(f<=d&&d<i)x.second+=size-1; else if(ix<d)x.second-=1;} vector<Ln> r(L.begin(),L.begin()+f); if((i)<(ix+1))r.insert(r.end(),L.begin()+i,L.begin()+ix+1); if((f+1)<(i))r.insert(r.end(),L.begin()+f+1,L.begin()+i); r.insert(r.end(),L.begin()+ix+1,L.end()); L=r; }
     ch=true; break; } if(!ch)break; }
  set<int> u; for(auto&l:L)if(isJ(l.first))u.insert(l.second); for(auto it=c.lab.begin();it!=c.lab.end();){ if(!u.count(it->first))it=c.lab.erase(it); else ++it; } }
static vector<char> oper(Code&c,bool&bad){ auto&L=c.L; int n=L.size(); vector<int> qm(n,-1); deque<pair<int,int>> q; q.push_back({0,0}); while(!q.empty()){ auto [pc,iq]=q.front(); q.pop_front(); while(pc<n){ if(pc<0){bad=true;return {};} int op=L[pc].first,v=L[pc].second; if(qm[pc]>=0){ if(iq==0||qm[pc]==1)break; } qm[pc]=iq; if(isBr(op)){ q.push_back({pc+1,iq}); q.push_back({c.lab[v],iq}); break; } else if(op==JMP){ q.push_back({c.lab[v],iq}); break; } else { pc++; if(op==SEL)iq=v==21||v==27; else if(op==J_HALT)break; } } }
  set<int> tg; map<int,int> rm; for(auto&x:c.lab){tg.insert(x.second); if(rm.count(x.second))rm[x.second]=-1; else rm[x.second]=x.first;} vector<char> r(n); for(int i=0;i<n;i++)r[i]=qm[i]>=0;
  auto truthy=[&](int i){return qm[i]!=0;};
  for(int i=1;i<n;i++){ int i1=i-1; while(i1>=0&&L[i1].first==J_NONE)i1--; if(i1<0)i1=0; if(truthy(i)||truthy(i1))continue; if(tg.count(i))continue; if(L[i].first==DUP_&&L[i1].first==PUSH_)L[i]=L[i1]; }
  for(int i=2;i<n;i++){ int op=L[i].first,v=L[i].second; int i1=i-1; while(L[i1].first==J_NONE&&i1>=1)i1--; int i2=i1-1; while(L[i1].first==J_NONE&&i2>=0)i2--; int k2=i2<0?i2+n:i2; int op1=L[i1].first,v1=L[i1].second,op2=L[k2].first,v2=L[k2].second; if(op2!=PUSH_)continue; if(op1==PUSH_){} else if(op1==DUP_)v1=v2; else continue; if(truthy(i)||truthy(i1)||truthy(k2))continue; if(tg.count(i1)||tg.count(i))continue; bool ij=op==JMP; int target=-1; int lv=v; if(ij){ target=c.lab[v]; if(target<0||target>=n)continue; if(rm[target]==v){ op=L[target].first; v=L[target].second; } } if(!(op==DIV_||op==ADD_||op==MUL_||op==MOD_||op==CMP_||op==SUB_))continue; if((op==DIV_||op==MOD_)&&!v1){bad=true;return {};} int w=op==ADD_?v2+v1:op==SUB_?v2-v1:op==MUL_?v2*v1:op==DIV_?v2/v1:op==MOD_?v2%v1:v2>=v1; if(ij){ L[i1]={PUSH_,w}; L[k2]={J_NONE,-1}; r[k2]=0; int jv=L[i].second; int t=c.lab[jv]; c.lab[jv]+=1; rm.erase(t); if(rm.count(t+1))rm[t+1]=-1; else rm[t+1]=jv; (void)lv; } else { L[i]={PUSH_,w}; L[i1]={J_NONE,-1}; L[k2]={J_NONE,-1}; r[i1]=0; r[k2]=0; } }
  return r; }
// graph interface: G::start(), G::key(state) (incoming), etc. is provided by the callers through serialize()
static bool optimize2(Code&c){ jump(c); auto r=dead2(c); if(!adjust(c,r))return false; order(c); for(auto&x:c.lab)if(x.second<0||x.second>=(int)c.L.size())return false; /* 갈래가 코드 밖을 가리키면 진짜 판은 컴파일하다가 멈춘다 */ bool bad=false; auto r2=oper(c,bad); if(bad)return false; jump(c); return adjust(c,r2); }
struct Run{ int a[5][CAP*4]; };
static int sidx(int v){ return v==0?0:v==4?1:v==7?2:v==21?3:4; }
struct Fst{ vector<short> op,val,to; };
static void flat(const Code&c,Fst&f){ int n=c.L.size(); f.op.resize(n);f.val.resize(n);f.to.resize(n); for(int i=0;i<n;i++){ f.op[i]=c.L[i].first;f.val[i]=c.L[i].second;f.to[i]=-1; if(isJ(c.L[i].first)){auto it=c.lab.find(c.L[i].second); f.to[i]=it==c.lab.end()?-1:it->second;} } }
static bool run(const Fst&f,const Case&T,int mul=1){ static VM<true> m; m.init(T); int n=f.op.size(),pc=0; int lim=(6*T.n*T.n*T.n+24*T.n*T.n+70*T.n+80)*3*mul; while(pc>=0&&pc<n){ if(!lim--)return false; int op=f.op[pc],v=f.val[pc]; if(op==B1||op==B2){ if(m.sz<req(op)){pc=f.to[pc];continue;} pc++; continue; } if(op==JMP){pc=f.to[pc];continue;} if(op==J_NONE){pc++;continue;}
   int rl=m.len(); if(rl<req(op))return false; // would crash
   int s0=m.sz; int e; switch(op){ case BRZ: { int x=m.pop(); m.sz--; if(!x){pc=f.to[pc];continue;} pc++; continue; } case PUSH_: if(!m.push(m.sel,v))return false; m.sz++; pc++; continue; case SEL: m.sel=sidx(v); m.sz=m.len(); pc++; continue; case MOV: { int x=m.pop(); if(!m.push(sidx(v),x))return false; m.sz--; pc++; continue; }
     case J_HALT: return m.out==m.OL&&(!m.len()||!((m.sel==3?m.a[3][m.h]:m.a[m.sel][m.t[m.sel]-1])&255)); default: break; }
   static const int back[23]={-1,-1,DIV,ADD,MUL,MOD,DROP,-1,DUP,-1,-1,-1,CMP,-1,-1,-1,SUB,SWP,-1,PRN,PRC,RD,RC}; int q=back[op]; if(q<0)return false; int need=req(op); m.sz=max(m.sz,need); int before=m.sz; e=m.exec(q); if(e!=1)return false; m.sz=s0+(m.sz-before); pc++; }
  // falling off the end = halt
  if(pc<0)return false; return m.out==m.OL&&(!m.len()||!((m.sel==3?m.a[3][m.h]:m.a[m.sel][m.t[m.sel]-1])&255)); }
}
