// shared: CFG + grid evaluators (rpaheui semantics), tests
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long u64; typedef unsigned u32;
static const char*ON[]={"방","빠","파","마","바","반","받","다","타","자","차","따","나","라","사","산","삳","상","샇","싸","싼","싿","쌍","쌓","망","맣","밟","하","아","밤","발","밦","밝","밣"}; const int NO=34; enum{RD,DUP,SWP,POP,P0,P2,P3,ADD,SUB,CMP,BR,MUL,DIV,MOD,S0,S1,S2,SQ,SP,M0,M1,M2,MQ,MP,PRN,PRC,P9,HLT,NOP,P4,P5,P6,P7,P8};
static const unsigned char need[NO]={0,1,2,1,0,0,0,2,2,2,1,2,2,2,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0};
struct Nd{unsigned char op,f,r;}; struct Pg{int n;Nd a[64];};
const int CAP=64; struct Sto{ll d[CAP*8];int b,e;}; static Sto st[5]; static ll lastp;
static vector<vector<int>> tests,sorted_;
static void addt(vector<int> t){auto s=t;sort(s.begin(),s.end());tests.push_back(t);sorted_.push_back(s);}
static void stdTests(){ for(auto t:vector<vector<int>>{{4,-3,0},{0,4,-3},{-3,0,4},{4,0,-3},{0,-3,4},{-3,4,0},{5},{0},{-2},{1,0},{0,1},{-1,0},{7,-9},{3,9,-4,1},{1,2,3,4},{4,3,2,1},{2,-1,0,1},{-8,5,-7,6,0,1},{2,5,1,4,3,0},{12,-7,3,900,-1000,1000,0,5},{8,7,6,5,4,3,2,1,0,-1},{-5,-4,-3,-2,-1,0,1,2,3},{256,512,-256,0,1},{10,20,3}})addt(t); }
// generic step on storages; returns 0 fail(reverse) 1 ok 2 error 3 halt
static int sel_; static int rd_,out_; static bool sep_;
static inline int doOp(int op,const vector<int>&t,const vector<int>&so){ int N=t.size(); Sto&s=st[sel_]; int sz=s.e-s.b; if(sz<need[op])return 0; if(s.e>CAP*8-4||sz>40||s.b<4)return 2; bool q=sel_==3;
 auto pop=[&]{return q?s.d[s.b++]:s.d[--s.e];}; auto push=[&](int i,ll v){Sto&z=st[i]; z.d[z.e++]=v; if(i==4)lastp=v;};
 switch(op){case RD: if(rd_>=N)return 2; push(sel_,rd_<0?N:t[rd_]);rd_++;break; case DUP:if(q){s.b--;s.d[s.b]=s.d[s.b+1];}else push(sel_,sel_==4?lastp:s.d[s.e-1]);break; case SWP:if(q)swap(s.d[s.b],s.d[s.b+1]);else swap(s.d[s.e-1],s.d[s.e-2]);break; case POP:pop();break; case P0:push(sel_,0);break;case P2:push(sel_,2);break;case P3:push(sel_,3);break;case P9:push(sel_,9);break;case P4:case P5:case P6:case P7:case P8:push(sel_,op-P4+4);break;
  case ADD:case SUB:case CMP:case MUL:case DIV:case MOD:{ll y=pop(),v=pop(),r; if(op==ADD)r=v+y;else if(op==SUB)r=v-y;else if(op==CMP)r=v>=y;else if(op==MUL)r=v*y;else {if(!y)return 2; ll qq=v/y,m=v%y; if(m&&((m<0)!=(y<0))){qq--;m+=y;} r=op==DIV?qq:m;} if(llabs(r)>(1ll<<40))return 2; s.d[s.e++]=r;break;}
  case BR: if(pop()==0)return 0;break; case S0:case S1:case S2:case SQ:case SP:sel_=op-S0;break; case M0:case M1:case M2:case MQ:case MP:push(op-M0,pop());break;
  case PRN:{ if(!sep_||out_>=N)return 2; if(pop()!=so[out_])return 2; out_++;sep_=false;break;} case PRC:{ll v=pop(); if(v!=10||sep_)return 2; sep_=true;break;}
  case HLT:{ if(out_!=N)return 2; if(sz==0)return 3; ll v=q?s.d[s.b]:s.d[s.e-1]; return (v&255)==0?3:2;} case NOP:break;}
 return 1; }
static inline void resetVM(){for(auto&s:st)s.b=s.e=CAP; lastp=0; sel_=0; rd_=-1; out_=0; sep_=true;}
static bool runCfg(const Pg&g,int start,const vector<int>&t,const vector<int>&so,unsigned char (*used)[2]=nullptr){ int N=t.size(); resetVM(); int pc=start; int lim=80+N*80+N*N*60; for(int k=0;k<lim;k++){int r=doOp(g.a[pc].op,t,so); if(r==2)return false; if(r==3)return true; if(used)used[pc][r?0:1]=1; pc=r?g.a[pc].f:g.a[pc].r;} return false;}
static bool okCfg(const Pg&g,int start=0){ for(size_t i=0;i<tests.size();i++)if(!runCfg(g,start,tests[i],sorted_[i]))return false; return true;}
static Pg loadCfg(const string&fn){ ifstream f(fn); Pg g; f>>g.n; for(int i=0;i<g.n;i++){string s;int a,b;f>>s>>a>>b;int k=0;while(k<NO&&s!=ON[k])k++; if(k==NO){fprintf(stderr,"bad op %s\n",s.c_str());exit(1);} g.a[i]={(unsigned char)k,(unsigned char)a,(unsigned char)b};} return g;}
// geometry. ds: d*2+(s-1); d:0 right 1 down 2 left 3 up ; reverse = ds^4
struct Shape{int H; vector<int> R; int P; vector<pair<int,int>> cell; int T[64][8];};
static bool mkShape(Shape&S,const vector<int>&R,const vector<char>&hole={}){ S.R=R;S.H=R.size();S.cell.clear(); int mc=0; for(int x:R)mc=max(mc,x); vector<vector<int>> id(S.H,vector<int>(mc+1,-1)); int k=0,raw=0; for(int r=0;r<S.H;r++)for(int x=0;x<R[r];x++){ bool h=raw<(int)hole.size()&&hole[raw]; raw++; if(h){id[r][x]=-2;continue;} id[r][x]=k++; S.cell.push_back({r,x});} S.P=k; if(R[0]<1)return false;
 for(int p=0;p<S.P;p++)for(int ds=0;ds<8;ds++){int d=ds/2,s=ds%2+1; auto[r,x]=S.cell[p]; int it=0; while(1){ if(++it>200)return false; if(d==0){x+=s;if(x>mc)x=0;}else if(d==2){x-=s;if(x<0){x=mc;while(x>=0&&x>=R[r])x--; if(x<0)x=0;}}else if(d==1){r+=s;if(r>S.H-1){r=0;while(r<S.H&&x>=R[r])r++; if(r>=S.H)return false;}}else{r-=s;if(r<0){r=S.H-1;while(r>=0&&x>=R[r])r--; if(r<0)return false;}} if(x<R[r]&&id[r][x]>=0)break;} S.T[p][ds]=id[r][x];} return true;}
static int VF_(int w,int ds){ if(w<8)return w; int d=ds/2; if(w==8)return ds; bool vert=d&1; if(w==9&&!vert)return ds; if(w==10&&vert)return ds; return ds^4;}
static string enc(int o,int w){static const int vi[]={0,2,13,17,4,6,8,12,1,18,20,19}; string z=ON[o];int cp=((z[0]&15)<<12)|((z[1]&63)<<6)|(z[2]&63);int b=cp-0xAC00;int L=b/588,Tt=b%28;cp=0xAC00+L*588+vi[w]*28+Tt;string out;out+=char(0xE0|cp>>12);out+=char(0x80|((cp>>6)&63));out+=char(0x80|(cp&63));return out;}
static string renderG(const Shape&S,const unsigned char*op,const unsigned char*vw){ string r; int k=0; for(int y=0;y<S.H;y++){ if(y)r+="\n"; for(int x=0;x<S.R[y];x++){ if(k<S.P&&S.cell[k].first==y&&S.cell[k].second==x){r+=enc(op[k],vw[k]);k++;} else r+="·"; } } return r; }
// run grid (cells indexes) : op[p], vw[p]
static bool runGrid(const Shape&S,const unsigned char*op,const unsigned char*vw,const vector<int>&t,const vector<int>&so,unsigned char*seen=nullptr){ int N=t.size(); resetVM(); int pc=0,ds=2; int lim=80+N*80+N*N*60; for(int k=0;k<lim;k++){ if(seen)seen[pc]=1; ds=VF_(vw[pc],ds); int r=doOp(op[pc],t,so); if(r==2)return false; if(r==3)return true; if(!r)ds^=4; pc=S.T[pc][ds]; } return false;}
static bool okGrid(const Shape&S,const unsigned char*op,const unsigned char*vw,unsigned char*seen=nullptr){ if(seen)memset(seen,0,64); for(size_t i=0;i<tests.size();i++)if(!runGrid(S,op,vw,tests[i],sorted_[i],seen))return false; return true;}
