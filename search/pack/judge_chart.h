// 흐름도를 격자 없이 바로 백준 판의 방식으로 컴파일한다
#pragma once
#include "judge_grid.h"
namespace jd {
// serialize a chart: one compiled state per node; unused arrows go to node `dflt`
static void serC(const Fast&g,Code&c,int dflt=0){ c.L.clear();c.lab.clear(); vector<int> cm(g.n,-1),cb(g.n,-1); deque<pair<int,int>> q; q.push_back({0,-1}); while(!q.empty()){ auto [p,m]=q.front(); q.pop_front(); if(m>=0)c.lab[m]=c.L.size(); while(true){ if(cm[p]>=0){ int t=cb[p]>=0?cb[p]:cm[p]; int id=c.L.size(); c.lab[id]=t; c.L.push_back({JMP,id}); break; } int op=g.op[p],jo=OPJ[op],val=VALJ[op]; cm[p]=c.L.size(); int rq=REQ[jo]; int f=g.no[p]<0?dflt:g.no[p]; if(jo==PUSH_)c.L.push_back({jo,val}); else if(rq>0){ int idx=c.L.size(); cb[p]=idx; c.L.push_back({rq==1?B1:B2,idx}); cm[p]=idx+1; if(jo==BRZ){c.L.push_back({BRZ,idx}); q.push_back({f,idx});} else c.L.push_back({jo,val}); q.push_back({f,idx}); } else { c.L.push_back({jo,val}); if(jo==J_HALT)break; } p=g.yes[p]<0?dflt:g.yes[p]; } } }
static bool chartOK(const Fast&g,const vector<Case>&T,int dflt=0){ Code c; serC(g,c,dflt); if(!optimize2(c))return false; Fst f; flat(c,f); for(auto&x:T)if(!run(f,x))return false; return true; }
}
