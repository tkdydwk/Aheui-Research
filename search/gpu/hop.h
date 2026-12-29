// 뜨겁게 흔들고 식히기를 되풀이하며 새 식구를 모은다(해설 9.7절). GPU판과 CPU판이 함께 쓴다
// 식구 = 줄마다 어떤 첫소리가 몇 개 있는지가 같은 배치. 식구마다 가장 짧은 것 하나를 보관함에 둔다
#pragma once
#include <math.h>
#include <string.h>
#define main main_repair
#include "../pack/repair.cpp"
#undef main
namespace gp {
#include "repair_core.h"
}
static const int OPM[gp::NOPS]={RD,DUP,SWP,ADD,SUB,CMP,BR,PRN,PRC,HLT,K5,S0,S1,S2,SP,M0,M1,M2,MP};
static bool toChain(const Sol&s,gp::Chain&c,unsigned seed){ memset(&c,0,sizeof c); c.dn=-1; c.tf=1; if(s.g.n>gp::MAXN||(int)s.R.size()>gp::HM-1)return false; jd::GG o; if(!jd::parse(s.text,o))return false; c.n=s.g.n; Shape S; mkShape(S,s.R); set<int> cs; for(int i=0;i<s.g.n;i++){ int k=-1; for(int j=0;j<gp::NOPS;j++)if(OPM[j]==s.g.op[i])k=j; if(k<0)return false; c.op[i]=k; c.yes[i]=s.g.yes[i]; c.no[i]=s.g.no[i]; c.pos[i]=S.off[(int)s.r[i]]+s.c[i]; c.ex[i]=s.ex[i]; c.nv[i]=-1; cs.insert(c.pos[i]); } for(int i=0;i<c.n;i++)for(int j=0;j<c.n;j++)if(i!=j&&c.pos[i]==c.pos[j]){ int v=o.g[(int)s.r[i]][(int)s.c[i]][1]; for(int z=8;z<12;z++)if(VI_[z]==v)c.nv[i]=z-8; if(c.nv[i]<0)return false; } c.H=s.R.size(); int N=0; for(size_t i=0;i<s.R.size();i++){c.R[i]=s.R[i];N+=s.R[i];} c.L=cs.size(); c.h=N-c.L; c.rh=realH(s.R,cs); gp::u32 e; c.E=gp::essential(c.n,c.op,c.yes,c.no,e); c.rng=seed*2654435761u|1; return true; }
static string toText(const gp::Chain&c){ vector<int> R(c.R,c.R+c.H); Shape S; mkShape(S,R); vector<string> cell(S.N," "); for(int i=0;i<c.n;i++){ int cp=aheui::letters(NAME[OPM[(int)c.op[i]]])[0][0]; cell[(int)c.pos[i]]=aheui::utf8(cp+28*VI_[c.nv[i]>=0?8+c.nv[i]:c.op[i]==gp::HLT?0:c.ex[i]]); } string t; for(int r=0,z=0;r<S.H;r++){ if(r)t+="\n"; for(int k=0;k<R[r];k++)t+=cell[z++]; } return t; }
static vector<Sol> readSols(const char*fn){ vector<Sol> v; ifstream f(fn); string l,c; auto fl=[&]{ if(c.size()){ Sol s; if(parseSol(c,s))v.push_back(s); } c=""; }; while(getline(f,l)){ if(l.empty())fl(); else c+=(c.size()?"\n":"")+l; } fl(); return v; }
static vector<gp::Test> mkT(){ vector<vector<int>> X={{2,1},{3,1,2},{5},{0},{0,1},{-1,-2},{2,3,1},{1,-1,0},{1,2,3},{7,-3,0,12},{4,2,3,1},{10,1,0,-10,3},{5,4,3,2,1},{-5,9,2,-8,4,0,33}}; mt19937 r(77); for(int k=0;k<gp::NTX-gp::NTS;k++){ int n=6+k%4,bg=k%3==0?1000:k%3==1?100:9; set<int> s; vector<int> x; while((int)x.size()<n){int v=(int)(r()%(2*bg+1))-bg; if(s.insert(v).second)x.push_back(v);} if(k%4==0&&!s.count(0))x[r()%n]=0; X.push_back(x); } vector<gp::Test> T; for(auto&x:X){ gp::Test t; memset(&t,0,sizeof t); t.n=x.size(); auto s=x; sort(s.begin(),s.end()); for(size_t i=0;i<x.size();i++){t.x[i]=x[i];t.s[i]=s[i];} int n=t.n; t.lim=3*n*n*n+30*n*n+60*n+60; T.push_back(t); } return T; }

static unsigned long long hashText(const string&t){ unsigned long long h=1469598103934665603ull; for(unsigned char c:t){h^=c;h*=1099511628211ull;} return h; }
struct Goal{ float WL,WH,WE; int ET; };
struct Side{ Goal g; vector<int> age,mb; };   // 장치 하나가 맡은 묶음들의 나이와 가장 짧은 길이
struct Hop{
 struct El{ gp::Chain c; int b,vis; }; vector<El> A; unordered_map<string,int> ix; unordered_set<unsigned long long> badt; vector<gp::Chain> S; size_t nxt=0; vector<gp::Test> T=mkT(); mt19937 r; vector<Side> side; ofstream fo; mutex mu;
 int BM=74,RH=4,RD_=10; double HOT=2.5; long long done=0,bad=0; int best=999,small=99; map<int,long long> floors; string news;
 Hop(const char*seeds,const char*out,int bm,int rh,int rd,double hot,unsigned sd):r(sd),fo(out,ios::app),BM(bm),RH(rh),RD_(rd),HOT(hot){ initLay(); jd::init(); mkTests(); ::mode=3; for(auto&s:readSols(seeds)){ gp::Chain c; if(usable(s,c)){S.push_back(c);offer(c);} } shuffle(S.begin(),S.end(),r); }
 // 새 배치를 출발점으로 받는다. from 바이트부터 읽고, 다 읽은 곳을 돌려준다
 long long feed(const char*file,long long from){ ifstream f(file,ios::binary); f.seekg(0,ios::end); long long n=f.tellg(); if(n<=from)return from; string t(n-from,0); f.seekg(from); f.read(&t[0],t.size()); size_t e=t.rfind("\n\n"); if(e==string::npos)return from; t.resize(e+2); string l,c; istringstream z(t); while(getline(z,l)){ if(l.empty()){ Sol s; gp::Chain q; if(c.size()&&parseSol(c,s)&&usable(s,q)){S.push_back(q);offer(q);} c=""; } else c+=(c.size()?"\n":"")+l; } return from+e+2; }
 bool usable(const Sol&s,gp::Chain&c){ gp::u32 a=0,b=0; return toChain(s,c,1)&&gp::runAll(c.op,c.yes,c.no,T.data(),T.size(),a,b)&&jd::gridOK(s.text,SM)&&jd::gridOK(s.text,FULL,2,2); }
 static string family(const gp::Chain&c){ vector<string> R; string cell(gp::NC,'.'); for(int i=0;i<c.n;i++){ int o=c.op[i]; cell[(int)c.pos[i]]=char('a'+(o==gp::K5?gp::RD:o>=gp::M0?12:o>=gp::S0?11:o==gp::PRC?gp::PRN:o)); } int z=0; for(int a=0;a<c.H;a++){ string q; for(int k=0;k<c.R[a];k++)if(cell[z+k]!='.')q+=cell[z+k]; z+=c.R[a]; sort(q.begin(),q.end()); if(q.size())R.push_back(q); } sort(R.begin(),R.end()); string s; for(auto&q:R)s+=q+"/"; return s; }
 float cost(const Goal&g,const gp::Chain&c){ gp::Par P; P.WL=g.WL; P.WH=g.WH; return gp::costOf(P,c.L,c.rh,c.H)+(c.E>g.ET?g.WE*(c.E-g.ET):0); }
 // 새 식구이거나 더 짧으면 백준 판에서 확인하고 보관한다
 void offer(const gp::Chain&c){ int b=gp::bytesOf(c); if(c.dn>=0||(b>BM&&c.L>21))return; string k=family(c); auto it=ix.find(k); if(it!=ix.end()&&A[it->second].b<=b)return; string t=toText(c); auto h=hashText(t); if(badt.count(h))return; if(!jd::gridOK(t,SM)||!jd::gridOK(t,FULL,2,2)){ bad++; if(badt.size()>2000000)badt.clear(); badt.insert(h); return; }
  if(it==ix.end()){ ix[k]=A.size(); A.push_back({c,b,0}); } else { auto&e=A[it->second]; e.c=c; e.b=b; e.vis=0; } fo<<t<<"\n\n"; fo.flush(); if(b<best||c.L<small){ best=min(best,b); small=min(small,(int)c.L); news+=to_string(c.L)+"자 "+to_string(b)+"바이트\n"+t+"\n\n"; } }
 void seed(gp::Chain*O,Side&s,int q){ gp::Chain c; bool cool=false; if(A.empty()||(nxt<S.size()&&r()%4)){ c=S[nxt<S.size()?nxt++:r()%S.size()]; cool=true; } else { int bi=0; float bs=1e9; for(int z=0;z<4;z++){ int j=r()%A.size(); float v=A[j].b+1.5f*log2f(1+A[j].vis)+(r()%1000)/500.f; if(v<bs){bs=v;bi=j;} } A[bi].vis++; c=A[bi].c; }
  for(int i=q*NL;i<(q+1)*NL;i++){ O[i]=c; O[i].rng=r()|1; O[i].tf=cool?1:HOT; O[i].cost=cost(s.g,c); } s.mb[q]=999; s.age[q]=cool?0:-RH; }
 int open(gp::Chain*O,int N,Goal g){ Side s; s.g=g; s.age.resize(N/NL); s.mb.resize(N/NL); for(int q=0;q<N/NL;q++)seed(O,s,q); side.push_back(s); return side.size()-1; }
 // 한 바퀴 뒤: 보관할 것을 고르고, 온도를 내리고, 더 짧아지지 않는 묶음은 새 출발점으로 바꾼다
 void round(gp::Chain*O,int N,int id){ Side&s=side[id]; for(int i=0;i<N;i++){ int q=i/NL,b=gp::bytesOf(O[i]); if(s.age[q]>=0&&b<s.mb[q]){s.mb[q]=b;s.age[q]=0;} offer(O[i]); }
  for(int q=0;q<N/NL;q++){ int a=++s.age[q]; if(a<=0){ float f=a==0?1.f:(float)pow(HOT,min(1.0,-a*1.0/max(1,RH/2))); for(int i=q*NL;i<(q+1)*NL;i++)O[i].tf=f; } else if(a>=RD_){ floors[s.mb[q]]++; done++; seed(O,s,q); } } }
 string line(){ map<int,int> h; int w=0; for(auto&e:A){h[e.b]++;w+=e.c.L<=21;} ostringstream o; o<<"묶음 "<<done<<"번 끝남, 출발점 "<<nxt<<"/"<<S.size()<<"개 씀, 식구 "<<A.size()<<"개(21자 이하 "<<w<<"), 바이트별"; int k=0; for(auto&x:h)if(k++<8)o<<" "<<x.first<<":"<<x.second; o<<", 바닥"; k=0; for(auto&x:floors)if(k++<8)o<<" "<<x.first<<":"<<x.second; return o.str(); }
 void dump(const char*fn){ vector<int> o(A.size()); iota(o.begin(),o.end(),0); sort(o.begin(),o.end(),[&](int x,int y){return make_pair(A[x].b,(int)A[x].c.L)<make_pair(A[y].b,(int)A[y].c.L);}); ofstream f(fn); for(int i:o)f<<toText(A[i].c)<<"\n\n"; }
};
