// 코드에서 글자 k개를 지우고 k-1개로 다시 채운다(해설 9.8절). 흐름도에 매이지 않고, 실행이 빈 곳에 닿을 때마다 명령과 방향을 골라 간다
// 사용: refill_grid 코드.txt 초 시드 k 최대바이트 상태한도 출력.txt 1     (마지막 1은 글자를 고르는 모든 방법을 차례로 본다)
// 환경변수 KEEP=1이면 k개로 다시 채워 같은 길이의 다른 코드를 찾는다
#include "../gpu/hop.h"
using gp::u32; using gp::i8; typedef unsigned short u16;
static const u32 BL=1u<<31; struct Cell{ u32 ops; u16 v; };
static vector<gp::Test> TT; static int NT; static int LIMT[32];
static Cell C[40]; static i8 o1[40],v1[40]; static int nx[40][8]; static int NCELL; static int lettersLeft,blanksLeft; static long long nodes,cap,steps; static u32 USE; static u16 PART[8][8];
static int exitOf(int v,int e){ return v<8?v:gp::turn(v-8,e); }
struct M{ short a[4][14]; i8 t[4]; i8 sel,in,out; short last; };
static function<bool()> onFound;
static inline void det(int z){ Cell&c=C[z]; o1[z]=c.ops==BL?-1:(c.ops&&!(c.ops&(c.ops-1)))?__builtin_ctz(c.ops):-2; v1[z]=(c.v&(c.v-1))?-2:__builtin_ctz(c.v); if(o1[z]>=0&&v1[z]<0)o1[z]=-2; }
// 0 fail(size), 1 ok, 2 ok but zero branch, 3 dead, 4 finished test
static inline int ex1(M&m,int o,const gp::Test&T){ const int n=T.n; int top=m.t[m.sel]; if(top<gp::NEED[o])return 0; short*A=m.a[m.sel];
 if(o>=gp::M0){ int d=o-gp::M0; int v=A[top-1]; m.t[m.sel]=top-1; if(m.t[d]>=14)return 3; m.a[d][m.t[d]++]=v; if(d==3)m.last=v; return 1; } if(o>=gp::S0){m.sel=o-gp::S0;return 1;}
 switch(o){ case gp::RD:case gp::K5:case gp::DUP:{ int v; if(o==gp::RD){ if(m.in>n)return 3; v=m.in?T.x[m.in-1]:n; m.in++; } else if(o==gp::K5)v=5; else v=m.sel==3?m.last:A[top-1]; if(top>=14)return 3; A[top]=v; m.t[m.sel]=top+1; if(m.sel==3)m.last=v; return 1; }
  case gp::SWP:{ short v=A[top-1];A[top-1]=A[top-2];A[top-2]=v; return 1; }
  case gp::ADD:case gp::SUB:case gp::CMP:{ int x=A[top-1],y=A[top-2]; int r=o==gp::ADD?y+x:o==gp::SUB?y-x:(y>=x); if(r>30000||r<-30000)return 3; A[top-2]=r; m.t[m.sel]=top-1; return 1; }
  case gp::BR: m.t[m.sel]=top-1; return A[top-1]?1:2;
  case gp::PRN: if((m.out&1)||m.out>=2*n||T.s[m.out>>1]!=A[top-1])return 3; m.out++; m.t[m.sel]=top-1; return 1;
  case gp::PRC: if(!(m.out&1)||A[top-1]!=10)return 3; m.out++; m.t[m.sel]=top-1; return 1;
  case gp::HLT: return m.out==2*n&&(!top||!(A[top-1]&255))?4:3; } return 3; }
static bool stop_=false; static u32 RQ; static int UND; /* RQ: 아직 없는 꼭 필요한 명령, UND: 명령이 정해지지 않은 글자 */
static inline bool room(u32 rq,int slots){ return __builtin_popcount(rq)<=slots; }
static void go(M m,int z,int e,int lim,int ti){ // at cell z, moving e, before executing z
 const gp::Test*T=&TT[ti]; while(true){ if(--lim<0)return; steps++; Cell&c=C[z]; int o=o1[z];
  if(o==-1){ z=nx[z][e]; continue; }
  if(o>=0){ int r=ex1(m,o,*T); if(r==3)return; if(r==4){ if(++ti>=NT){ if(onFound())stop_=true; return; } T=&TT[ti]; m=M{}; z=0; e=2; lim=LIMT[ti]; continue; } int x=v1[z]<8?v1[z]:gp::turn(v1[z]-8,e); if(r!=1)x^=4; e=x; z=nx[z][e]; continue; }
  // choice point
  if(++nodes>cap||stop_)return; Cell save=c; i8 so=o1[z],sv=v1[z];
  if(c.ops&BL){ bool canL=lettersLeft>0,canB=blanksLeft>0; if(canL){ lettersLeft--; UND++; c.ops&=~BL; det(z); go(m,z,e,lim+1,ti); lettersLeft++; UND--; c=save;o1[z]=so;v1[z]=sv; } if(canB){ blanksLeft--; c.ops=BL; o1[z]=-1; go(m,z,e,lim+1,ti); blanksLeft++; c=save;o1[z]=so;v1[z]=sv; } return; }
  int top=m.t[m.sel]; u32 fail=0; for(u32 q=c.ops;q;q&=q-1){ int k=__builtin_ctz(q); if(gp::NEED[k]>top)fail|=1u<<k; }
  auto exits=[&](const M&mm,u32 ops,int neg){ for(int x=0;x<8;x++){ u16 mk=save.v&PART[e][x]; if(!mk)continue; if(stop_)return; c.ops=ops; c.v=mk; det(z); int y=neg?x^4:x; go(mm,nx[z][y],y,lim,ti); c=save;o1[z]=so;v1[z]=sv; } };
  const bool und=(c.ops&(c.ops-1))!=0; const u32 rq0=RQ; const int un0=UND; if(und&&(fail&(fail-1))==0&&fail){ u32 r2=rq0&~fail; if(!room(r2,un0-1+lettersLeft))fail=0; }
  for(u32 q=c.ops&~(und?0:0);q;q&=q-1){ int k=__builtin_ctz(q); if(gp::NEED[k]>top)continue; if(und){ RQ=rq0&~(1u<<k); UND=un0-1; if(!room(RQ,UND+lettersLeft)){RQ=rq0;UND=un0;continue;} } struct Rs{u32 a;int b;~Rs(){RQ=a;UND=b;}} rs{rq0,un0}; M mm=m; int r=ex1(mm,k,*T); if(r==3)continue; if(r==4){ c.ops=1u<<k; c.v=save.v&-save.v; det(z); int t2=ti+1; if(t2>=NT){ if(onFound())stop_=true; } else go(M{},0,2,LIMT[t2],t2); c=save;o1[z]=so;v1[z]=sv; continue; } exits(mm,1u<<k,r!=1); if(stop_)return; }
  if(fail){ if(und&&!(fail&(fail-1))){ RQ=rq0&~fail; UND=un0-1; } exits(m,fail,1); RQ=rq0; UND=un0; }
  return; } }
int main(int ac,char**av){ initLay(); jd::init(); mkTests(); ::mode=3; TT=mkT(); NT=14; double SEC=atof(av[2]); mt19937 r(atoi(av[3])); int K=atoi(av[4]),MB=atoi(av[5]); cap=atoll(av[6]); ofstream fo(av[7],ios::app); bool sys=ac>8&&atoi(av[8]);
 for(int e=0;e<8;e++)for(int x=0;x<8;x++){ u16 k=0; for(int v=0;v<12;v++)if(exitOf(v,e)==x)k|=1<<v; PART[e][x]=k; }
 vector<gp::Chain> P; for(auto&s:readSols(av[1])){ gp::Chain c; gp::u32 a=0,b=0; if(toChain(s,c,1)&&gp::runAll(c.op,c.yes,c.no,TT.data(),TT.size(),a,b))P.push_back(c); } printf("%zu codes\n",P.size()); fflush(stdout); if(P.empty())return 1;
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}; double T0=now(),nr=T0+30; long long jobs=0,capped=0,found=0,tn=0; set<string> out; int best=999; vector<int> comb; size_t pi=0; bool fin=false;
 while(now()-T0<SEC&&!fin){ const gp::Chain&c=sys?P[pi]:P[r()%P.size()]; vector<int> R(c.R,c.R+c.H); int N=0; for(int v:R)N+=v; vector<vector<int>> grp(N); for(int i=0;i<c.n;i++)grp[(int)c.pos[i]].push_back(i); vector<int> let; for(int z=0;z<N;z++)if(grp[z].size())let.push_back(z); int L=let.size();
  vector<int> S; if(sys){ if(comb.empty()){comb.resize(K);iota(comb.begin(),comb.end(),0);} for(int i:comb)S.push_back(let[i]); int i=K-1; while(i>=0&&comb[i]==L-K+i)i--; if(i<0){comb.clear(); if(++pi>=P.size())fin=true;} else { comb[i]++; for(int j=i+1;j<K;j++)comb[j]=comb[j-1]+1; } }
  else { shuffle(let.begin(),let.end(),r); S.assign(let.begin(),let.begin()+K); sort(S.begin(),S.end()); }
  // letters keep their place; one letter fewer
  USE=0; for(int o=0;o<gp::S0;o++)USE|=1u<<o; for(int i=0;i<c.n;i++){ int o=c.op[i]; if(o>=gp::M0)USE|=1u<<o|1u<<(o-gp::M0+gp::S0); else if(o>=gp::S0)USE|=1u<<o|1u<<(o-gp::S0+gp::M0); }
  vector<int> del; // last cells of rows among the removed ones: may be cut off instead of left blank
  int before=gp::bytesOf(c); { int z=0; for(int a=0;a<c.H;a++){ z+=c.R[a]; if(find(S.begin(),S.end(),z-1)!=S.end())del.push_back(a); } } del.push_back(-1);
  for(int cut:del){ vector<int> R2=R; if(cut>=0){ if(R[cut]<2)continue; R2[cut]--; } if(cut<0&&before-2>MB&&!getenv("KEEP"))continue; if(cut>=0&&before-3>MB)continue; int Z=0; vector<int> mp(N,-1); { int z=0,y=0; for(int a=0;a<(int)R.size();a++){ for(int k=0;k<R[a];k++,z++)if(k<R2[a])mp[z]=y++; } Z=y; } 
   Shape Sh; mkShape(Sh,R2); gp::Grid G; i8 rr[gp::HM]={0}; for(size_t a=0;a<R2.size();a++)rr[a]=R2[a]; gp::mkGrid(G,rr,c.H); for(int z=0;z<Z;z++)for(int e=0;e<8;e++)nx[z][e]=G.st[z][e]; for(int z=0;z<Z;z++){C[z]={BL,1};} for(int z=0;z<N;z++){ int y=mp[z]; if(y<0||grp[z].empty())continue; int i=grp[z][0]; if(find(S.begin(),S.end(),z)!=S.end()){ C[y]={USE|BL,0xFFF}; continue; } C[y].ops=1u<<c.op[i]; C[y].v=1<<(c.nv[i]>=0?8+c.nv[i]:c.op[i]==gp::HLT?0:c.ex[i]); }
   if(S[0]==0)C[0].ops&=~BL; for(int z=0;z<Z;z++)det(z); NCELL=Z; { static int KEEP=getenv("KEEP")?1:0; lettersLeft=K-1-(S[0]==0)+KEEP; if(KEEP&&cut>=0)continue; } blanksLeft=cut>=0?0:1; nodes=0; stop_=false; jobs++; RQ=(1u<<gp::RD|1u<<gp::PRN|1u<<gp::PRC|1u<<gp::HLT|1u<<gp::K5|1u<<gp::ADD|1u<<gp::BR|1u<<gp::CMP|1u<<gp::SUB|1u<<gp::DUP); UND=0; for(int z=0;z<Z;z++)if(!(C[z].ops&BL)&&!(C[z].ops&(C[z].ops-1)))RQ&=~C[z].ops; if(S[0]==0)UND=1; if(!room(RQ,UND+lettersLeft))continue;
   for(int t=0;t<NT;t++){ M m{}; int i=0,k=0; for(;k<20000;k++){ int rr=ex1(m,c.op[i],TT[t]); if(rr>=3)break; i=rr==1?c.yes[i]:c.no[i]; } LIMT[t]=(k*13/10+12)*5/4+20; }
   onFound=[&]{ string t; for(int a=0,z=0;a<(int)R2.size();a++){ if(a)t+="\n"; for(int k=0;k<R2[a];k++,z++){ Cell q=C[z]; if(q.ops&BL){t+=" ";continue;} int o=__builtin_ctz(q.ops),v=__builtin_ctz(q.v); int cp=aheui::letters(NAME[OPM[o]])[0][0]; t+=aheui::utf8(cp+28*VI_[v]); } } string u; { istringstream s(t); string l; bool f=true; while(getline(s,l)){ if(!f)u+="\n"; if(l.find_first_not_of(' ')==string::npos&&!f)l=""; u+=l; f=false; } } if(out.count(u))return false; out.insert(u); bool j=jd::gridOK(t,SM)&&jd::gridOK(t,FULL,2,2); found++; if(j){ int b=u.size(); fo<<t<<"\n\n"; fo.flush(); if(b<best){best=b; printf("%.0fs %d bytes\n%s\n\n",now()-T0,b,u.c_str()); fflush(stdout);} } return false; };
   go(M{},0,2,LIMT[0],0); tn+=nodes; if(nodes>cap)capped++; }
  if(now()>nr){ nr+=30; printf("t %.0f jobs %lld capped %lld nodes %.2e steps %.2e found %lld judge-ok-best %d%s\n",now()-T0,jobs,capped,(double)tn,(double)steps,found,best,sys?(" code "+to_string(pi)).c_str():""); fflush(stdout); } }
 printf("end t %.0f jobs %lld capped %lld nodes %.2e found %lld best %d %s\n",now()-T0,jobs,capped,(double)tn,found,best,fin?"complete":""); }
