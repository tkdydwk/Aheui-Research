// 시험 입력, 흐름도 읽기, 갈래마다 대신 갈 수 있는 곳 구하기
#pragma once
#include "layout_base.h"
#include "judge_chart.h"
static vector<Case> SM,FULL;
static bool okQ(Fast&f,int mode,const vector<Case>&T,array<unsigned char,64>&u){ for(auto&t:T){ if(mode!=1&&!runF<false>(f,t,u))return false; if(mode==1&&!runF<true>(f,t,u))return false; } return true; }
static bool okT(Fast&f,int mode,const vector<Case>&T,array<unsigned char,64>&u){ if(mode==3){ array<unsigned char,64> a{}; Fast g=f; if(okQ(g,0,T,a)){u=a;f=g;return true;} a.fill(0); g=f; if(okQ(g,1,T,a)){u=a;f=g;return true;} return false; } return okQ(f,mode,T,u); }
static void mkTests(){ tests.clear(); for(auto x:vector<vector<int>>{{2,1},{3,1,2},{5},{0},{0,1},{-1,-2},{2,3,1},{1,-1,0},{1,2,3},{7,-3,0,12},{4,2,3,1},{10,1,0,-10,3},{5,4,3,2,1},{-5,9,2,-8,4,0,33}})addCase(x); SM=tests; tests.clear();
 { mt19937 r2(77); for(int k=0;k<40;k++){ int bg=k%5==0?1000:k%5==1?100:9; int n=3+r2()%8; set<int> s; vector<int> x; while((int)x.size()<n){int v=(int)(r2()%(2*bg+1))-bg; if(s.insert(v).second)x.push_back(v);} if(k%4==0&&!s.count(0))x[r2()%n]=0; addCase(x); } for(int k=0;k<4;k++){ int n=20; set<int> s; vector<int> x; while((int)x.size()<n){int v=(int)(r2()%2001)-1000; if(x.size()==7&&k%2)v=0; if(s.insert(v).second)x.push_back(v);} addCase(x);} FULL=tests; } }
static vector<Fast> readPool(const char*fn){ vector<Fast> v; ifstream f(fn); string l; while(getline(f,l)){ stringstream s(l); int n; if(!(s>>n)||n>30)continue; Fast g; g.n=n; for(int i=0;i<n;i++){ string o; int a,b; s>>o>>a>>b; int k=0; while(string(NAME[k])!=o)k++; g.op[i]=k; g.yes[i]=a; g.no[i]=b; } v.push_back(g);} return v; }
// fill layout input with every alternative target; keep must outlive q
static void prep(Lay&q,const Fast&g,int mode){ int n=g.n; q.n=n; q.op=&g.op[0]; Fast base=g; for(int i=0;i<n;i++){if(base.yes[i]<0)base.yes[i]=i;if(base.no[i]<0)base.no[i]=i;} array<unsigned char,64> u{}; int bm=0; if(mode==3){ Fast h=base; bm=okQ(h,0,SM,u)?0:1; }
 for(int i=0;i<n;i++){ q.hT[i]=g.yes[i]>=0; q.hF[i]=g.no[i]>=0; q.AT[i]=q.hT[i]?1u<<g.yes[i]:0; q.AF[i]=q.hF[i]?1u<<g.no[i]:0; for(int t=0;t<n;t++){ if(q.hT[i]&&t!=g.yes[i]){Fast h=base;h.yes[i]=t;if(mode==3?okQ(h,bm,SM,u):okT(h,mode,SM,u))q.AT[i]|=1u<<t;} if(q.hF[i]&&t!=g.no[i]){Fast h=base;h.no[i]=t;if(mode==3?okQ(h,bm,SM,u):okT(h,mode,SM,u))q.AF[i]|=1u<<t;} } }
 q.check=[base,n,mode](const Lay&m){ Fast h=base; for(int i=0;i<n;i++){ if(m.pos[i]<0)continue; if(m.hT[i])h.yes[i]=m.cT[i]; if(m.hF[i])h.no[i]=m.cF[i]; } array<unsigned char,64> w{}; if(mode!=3)return okT(h,mode,SM,w)&&okT(h,mode,FULL,w); if(!okT(h,3,SM,w))return false; string t=const_cast<Lay&>(m).show(); return jd::gridOK(t,SM)&&jd::gridOK(t,FULL,2,2); }; }
