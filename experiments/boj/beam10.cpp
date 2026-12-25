// population search over flow charts valid on BOTH rpaheui 1.2.5 and 1.2.2-24-gb66f488 (mode 1), or only the latter (mode 2), or without self moves (mode 3), or 1.2.5 only (mode 0)
// energy = fewest unplaced nodes over the target grids; shared cells allowed
#include "../three/mf.h"
#include "mfa.h"
#include "frunbu.h"
#include "fruns.h"
#include "cplx.h"
static bool QUAD=false;
#include <unordered_set>
struct xo{u64 s;u64 operator()(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}} rg; static inline int rnd(int n){return ((rg()>>20)*(u64)n)>>44;}
static inline double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
static int MODE=1; static vector<FT> allT;
struct G{int n; unsigned char o[34],f[34],r[34],lf[34],lr[34];};
struct C{signed char n; signed char o[26],f[26],r[26]; signed char bt[4]={-1,-1,-1,-1},bs[4]={0,0,0,0};};
static u64 hashC(const C&c){ u64 hh=1469598103934665603ull; for(int i=0;i<c.n;i++)for(int x:{(int)c.o[i],(int)c.f[i],(int)c.r[i]}){hh^=(u64)(x+2);hh*=1099511628211ull;hh^=hh>>29;} return hh; }
// 1.2.5 evaluator recording used edges
static bool usedA(const FP&h,unsigned char ue[64][2]){ Pg pg; pg.n=h.n; for(int i=0;i<h.n;i++)pg.a[i]={h.o[i],h.f[i],h.r[i]}; for(size_t i=0;i<tests.size();i++)if(!runCfg(pg,0,tests[i],sorted_[i],ue))return false; return true; }
static bool usedB(const FP&h,unsigned char ue[64][2]){ for(auto&t:smallB)if(!frunBu(h,t,flim(t.N),ue))return false; for(auto&t:fullB)if(!frunBu(h,t,flim(t.N),ue))return false; return true; }
static bool okBfast(const FP&g,u32 rr){ for(size_t i=0;i<smallB.size();i++)if(!frunB(g,smallB[i],flim(smallB[i].N))){ if(i>0&&!(rr&7))swap(smallB[i],smallB[i-1]); return false;} for(auto&t:fullB)if(!frunB(g,t,flim(t.N)))return false; return true; }
static inline bool valid(const FP&h){ u32 rr=rg()>>40; if(MODE==0)return okSmall(h,rr)&&okFull(h); if(MODE==1)return okSmall(h,rr)&&okBfast(h,rr>>8)&&okFull(h); if(MODE==2)return okBfast(h,rr); return okSmall(h,rr)&&okS(h); }
static bool canon(const FP&h,G&g,int cap){ unsigned char ue[64][2]; memset(ue,0,sizeof ue); if(MODE!=2&&!usedA(h,ue))return false; if((MODE==1||MODE==2)&&!usedB(h,ue))return false; int id[64]; memset(id,-1,sizeof id); int q[64],qn=0,hd=0; q[qn++]=0;id[0]=0; while(hd<qn){int x=q[hd++]; if(h.o[x]==HLT)continue; if(ue[x][0]&&id[h.f[x]]<0){id[h.f[x]]=qn;q[qn++]=h.f[x];} if(ue[x][1]&&id[h.r[x]]<0){id[h.r[x]]=qn;q[qn++]=h.r[x];}} if(qn>cap)return false; g.n=qn; for(int i=0;i<qn;i++){int x=q[i]; g.o[i]=h.o[x]; bool hl=h.o[x]==HLT; g.lf[i]=!hl&&ue[x][0]; g.lr[i]=!hl&&ue[x][1]; g.f[i]=g.lf[i]?id[h.f[x]]:(id[h.f[x]]>=0?id[h.f[x]]:rnd(qn)); g.r[i]=g.lr[i]?id[h.r[x]]:(id[h.r[x]]>=0?id[h.r[x]]:rnd(qn)); } return true; }
static C toC(const G&g){ C c; c.n=g.n; for(int i=0;i<g.n;i++){c.o[i]=g.o[i];c.f[i]=g.lf[i]?g.f[i]:-1;c.r[i]=g.lr[i]?g.r[i]:-1;} return c; }
struct Tg{int cells,rows; vector<Sh> sh;}; static vector<Tg> TG;
int main(int ac,char**av){ // beam2 mode pool.txt secs seed out popfile lim maxm maxn spec...   spec = cells:rows:maxdiff
 MODE=atoi(av[1]); if(MODE>=10){MODE-=10;QUAD=true;} initFastB(); initBig(100); stdTests(); initRel(); double secs=atof(av[3]); rg.s=atoll(av[4])*7919ull+12345; for(int i=0;i<20;i++)rg(); u64 L=atoll(av[7]); int maxm=atoi(av[8]),maxn=atoi(av[9]);
 for(int a=10;a<ac;a++){ int c,h,md; sscanf(av[a],"%d:%d:%d",&c,&h,&md); SHP.clear(); vector<int> R(h); function<void(int,int)> rec=[&](int i,int left){ if(i==h-1){R[i]=left; int x=*min_element(R.begin(),R.end()),y=*max_element(R.begin(),R.end()); if(R[0]>0&&y-x<=md)addShape(R);return;} for(int x=0;x<=left;x++){R[i]=x;rec(i+1,left-x);} }; rec(0,c); Tg t; t.cells=c;t.rows=h;t.sh=SHP; TG.push_back(t); printf("target %d cells %d rows: %zu shapes\n",c,h,SHP.size()); }
 u64 nsol=0; double T0=now(); set<string> seen; ofstream fpop(av[6],ios::app); map<int,int> ncount;
 vector<vector<int>> EF; u64 nfull=0,ncub=0,ndeep=0,nguide=0; const int NG=getenv("NG")?atoi(getenv("NG")):1; /* first NG targets are goals, the rest guides */ const u64 DL=getenv("DL")?atoll(getenv("DL")):20000;
 vector<vector<C>> B(64); unordered_set<u64> memo; u64 nch=0; int minn=99; ofstream fguide(string(av[6])+".guide",ios::app);
 bool newg=false; auto solved=[&](const string&s,int n,int ti,const char*tag){ if(!seen.insert(s).second)return; newg=true; if(ti<NG){ nsol++; ofstream fo(av[5],ios::app); fo<<s<<"\n\n"; printf("t %.0f %s n %d cells %d rows %d\n%s\n",now()-T0,tag,n,TG[ti].cells,TG[ti].rows,s.c_str()); fflush(stdout);} else { nguide++; if(nguide<20000){fguide<<s<<"\n\n"; fguide.flush();} } };
 // returns key
 auto energy=[&](C&c,const C*par)->int{ newg=false; MF q; EF.assign(TG.size(),{}); vector<int> best(TG.size(),60); for(size_t ti=0;ti<TG.size();ti++)EF[ti].assign(TG[ti].sh.size(),60);
  auto one=[&](int ti,int k){ auto&t=TG[ti]; int m=c.n-t.cells; if(m<0||m>maxm||EF[ti][k]<60)return; int f=q.fit(c.n,c.o,c.f,c.r,t.sh[k],m,L); EF[ti][k]=f; best[ti]=min(best[ti],f); if(f==0)solved(q.show(),c.n,ti,"SOL"); };
  int b=60; auto upd=[&]{ b=60; for(size_t ti=0;ti<TG.size();ti++)b=min(b,(int)ti>=NG?(best[ti]==0?(newg?1:3):best[ti]+1):(best[ti]==0?(newg?0:1):best[ti]+1)); };
  if(par){ for(int i=0;i<4;i++)if(par->bt[i]>=0)one(par->bt[i],par->bs[i]); for(int i=0;i<5;i++){int ti=rnd(TG.size()); one(ti,rnd(TG[ti].sh.size()));} upd(); }
  if(!par||b<=4){ nfull++; for(size_t ti=0;ti<TG.size();ti++)for(size_t k=0;k<TG[ti].sh.size();k++)one(ti,k); upd(); }
  vector<array<int,3>> v; for(size_t ti=0;ti<TG.size();ti++)for(size_t k=0;k<TG[ti].sh.size();k++)if(EF[ti][k]<60)v.push_back({EF[ti][k]+((int)ti>=NG),(int)ti,(int)k}); sort(v.begin(),v.end()); for(int i=0;i<4;i++){ if(i<(int)v.size()){c.bt[i]=v[i][1];c.bs[i]=v[i][2];} else c.bt[i]=-1; }
  bool dg=false; for(size_t ti=0;ti<TG.size();ti++)if(best[ti]>0&&best[ti]<=((int)ti<NG?3:2))dg=true; if(!dg)return b>4?min(60,b+1):b;
  // deep step with alternative targets
  ndeep++; int n=c.n; FP g; g.n=n; MFA d; d.n=n; d.O=c.o; for(int i=0;i<n;i++){g.o[i]=c.o[i];g.f[i]=c.f[i]<0?0:c.f[i];g.r[i]=c.r[i]<0?0:c.r[i];d.hT[i]=c.f[i]>=0&&c.o[i]!=HLT;d.hF[i]=c.r[i]>=0&&c.o[i]!=HLT;}
  for(int i=0;i<n;i++){ d.AT[i]=d.AF[i]=0; FP h=g; if(d.hT[i]){ for(int x=0;x<n;x++){ h.f[i]=x; if(x==g.f[i]||valid(h))d.AT[i]|=1u<<x; } h.f[i]=g.f[i]; } if(d.hF[i]){ for(int x=0;x<n;x++){ h.r[i]=x; if(x==g.r[i]||valid(h))d.AF[i]|=1u<<x; } h.r[i]=g.r[i]; } }
  d.check=[&](const MFA&m){ FP h=g; for(int i=0;i<n;i++){ if(m.pos[i]<0)continue; if(m.hT[i])h.f[i]=m.cT[i]; if(m.hF[i])h.r[i]=m.cF[i]; } if(!valid(h))return false; if(QUAD&&cplx(h)>=60)return false; return true; };
  for(size_t ti=0;ti<TG.size();ti++){ if(best[ti]==0||best[ti]>((int)ti<NG?3:2)||n-TG[ti].cells>maxm)continue; int eb=best[ti]; for(size_t k=0;k<TG[ti].sh.size();k++){ if(EF[ti][k]>eb+1)continue; int f=d.fit(TG[ti].sh[k],maxm,DL); best[ti]=min(best[ti],f); if(!f)solved(d.show(),n,ti,"SOLD"); } } upd(); return b; };
 auto add=[&](C c,bool save,const C*par){ if(!memo.insert(hashC(c)).second)return 99; if(QUAD){ FP g; g.n=c.n; for(int i=0;i<c.n;i++){g.o[i]=c.o[i];g.f[i]=c.f[i]<0?0:c.f[i];g.r[i]=c.r[i]<0?0:c.r[i];} if(cplx(g)>=60){ncub++;return 99;} } int e=energy(c,par); nch++; ncount[c.n]++; B[e].push_back(c); if(c.n<minn){ minn=c.n; printf("t %.0f new smallest chart n %d:",now()-T0,c.n); for(int i=0;i<c.n;i++)printf(" %d %d %d",c.o[i],c.f[i],c.r[i]); puts(""); fflush(stdout);} if(save&&(e<=1||c.n<=22)){ fpop<<(int)c.n; for(int i=0;i<c.n;i++)fpop<<" "<<(int)c.o[i]<<" "<<(int)c.f[i]<<" "<<(int)c.r[i]; fpop<<"\n"; fpop.flush(); } return e; };
 { ifstream f(av[2]); string l; double lim0=secs*0.25; while(getline(f,l)){ if(now()-T0>lim0)break; stringstream s(l); int k; if(!(s>>k)||k>min(maxn,26))continue; C c; c.n=k; FP h; h.n=k; for(int i=0;i<k;i++){int a,b,d; s>>a>>b>>d; c.o[i]=a;c.f[i]=a==HLT?-1:b;c.r[i]=a==HLT?-1:d; h.o[i]=a;h.f[i]=b<0?0:b;h.r[i]=d<0?0:d;} if(!valid(h))continue; add(c,false,nullptr); } }
 u64 ev=0,sk=0,vl=0; auto rep=[&](){ printf("t %.0f ev %.1fM valid %llu cubic %llu charts %llu deep %llu guide %llu sols %llu n",now()-T0,ev/1e6,vl,ncub,nch,ndeep,nguide,nsol); for(auto&x:ncount)printf(" %d=%d",x.first,x.second); printf(" |"); int k9=0; for(int e=0;e<=60;e++)if(B[e].size()){printf(" %d:%zu",e,B[e].size()); if(++k9>7)break;} puts(""); fflush(stdout); }; rep();
 double nr=now()-T0+60; if(!nch){puts("no valid start");return 1;}
 while(now()-T0<secs){ if(now()-T0>nr){rep();nr+=60;} int e=0; while(true){ for(e=0;e<60;e++)if(B[e].size()&&rnd(100)<40)break; if(B[e].size())break; } const C c=B[e][rnd(2)?rnd(B[e].size()):(int)B[e].size()-1-rnd(min<int>(B[e].size(),50))]; G g; g.n=c.n; for(int i=0;i<c.n;i++){g.o[i]=c.o[i];g.lf[i]=c.f[i]>=0;g.lr[i]=c.r[i]>=0;g.f[i]=c.f[i]<0?rnd(c.n):c.f[i];g.r[i]=c.r[i]<0?rnd(c.n):c.r[i];} int cap=min(maxn+1,max<int>(c.n+1,maxn)); int W=e==0?(rnd(4)==0?1500:400):rnd(5)==0?6000:rnd(5)<2?2000:500;
  for(int it=0;it<W;it++){ FP h; h.n=g.n; memcpy(h.o,g.o,g.n);memcpy(h.f,g.f,g.n);memcpy(h.r,g.r,g.n); bool chg=false; int m=1+(rnd(2)?0:1+rnd(2)); 
   auto setF=[&](int i,int t){ if(i<g.n&&h.f[i]!=t&&g.lf[i])chg=true; h.f[i]=t; }; auto setR=[&](int i,int t){ if(i<g.n&&h.r[i]!=t&&g.lr[i])chg=true; h.r[i]=t; }; auto setO=[&](int i,int o){ if(i<g.n&&h.o[i]!=o)chg=true; h.o[i]=o; };
   for(int k=0;k<m;k++){ int i=rnd(h.n); switch(rnd(10)){ case 0:setO(i,rnd(NO));break; case 1:setF(i,rnd(h.n));break; case 2:setR(i,rnd(h.n));break; case 3:case 9: if(h.n<34){ int z=h.n++; h.o[z]=rnd(NO); bool w=i<g.n&&g.lr[i]&&rnd(2); int t=w?h.r[i]:h.f[i]; h.f[z]=t; h.r[z]=rnd(2)?t:rnd(z); if(w)setR(i,z); else setF(i,z);} break; case 4:{int j=rnd(h.n); if(rnd(2))setF(i,h.f[j]); else setR(i,h.f[j]);break;} case 5:setF(i,h.f[h.f[i]]);break; case 6:setR(i,rnd(2)?h.f[h.r[i]]:h.r[h.r[i]]);break; case 7:{int j=rnd(h.n);int a=h.o[i],b=h.o[j];setO(i,b);setO(j,a);break;} case 8: if(h.n<34){ int j=rnd(h.n),z=h.n++; h.o[z]=h.o[j];h.f[z]=h.f[j];h.r[z]=h.r[j]; int s=rnd(z); for(int q=0;q<z;q++){int u=(s+q)%z; if(h.f[u]==j&&rnd(2)){setF(u,z);break;} if(h.r[u]==j&&rnd(2)){setR(u,z);break;}} } break; } }
   if(!chg){ sk++; if(h.n==g.n){memcpy(g.o,h.o,g.n);memcpy(g.f,h.f,g.n);memcpy(g.r,h.r,g.n);} continue; }
   ev++; if(!valid(h))continue; vl++; G x; if(!canon(h,x,cap))continue; g=x; if(g.n<=maxn){ int q=add(toC(g),true,&c); if(q<e)it=0; } } }
 rep(); }
