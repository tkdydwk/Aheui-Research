// exhaustive search: does any program text with the given row lengths implement the chart (up to unfolding)?
// forward checking + fewest-options-first + decisive host sets.
#include "../vm.h"
struct CN{int op,f,r;}; static CN CH[64]; static int NN; static unsigned opN[64]; static u64 needAll=0;
static unsigned char EX[12][8]; static int H_,mc_,nc,L_[40],base_[40],rowOf[40],colOf[40];
static int NX[32][8]; static vector<int> PR[32][8]; static vector<pair<int,int>> PD[64];
static const int NEUT=0xF00;
struct S{ signed char op[26]; signed char seen[26][8]; unsigned char pend[26]; short mk[26]; unsigned hs[26]; unsigned hosted; int U; };
static u64 nodes=0,maxNodes=~0ull; static bool abortF=false; static S solS;
static inline void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
static inline int LB(unsigned hosted){ int m=0; for(u64 x=needAll;x;x&=x-1)if(opN[__builtin_ctzll(x)]&~hosted)m++; return m; }
// can control state (T,e) take node p right now?
static inline bool accept(const S&s,int T,int e,int p,bool nopOK){ if(T<0)return false; int q=s.seen[T][e]; if(q>=0)return q==p; if(s.op[T]>=0){ if(s.op[T]==NOP)return true; return s.op[T]==CH[p].op&&(s.hs[T]>>p&1); }
  if(nopOK)return true; for(int d=0;d<8;d++)if((s.pend[T]>>d&1)&&CH[(int)s.seen[T][d]].op!=CH[p].op)return false; return true; }
static bool canNeut(const S&s,int Z,int d,int p,int v,bool nopOK){ if(Z==0&&d==2&&p==0)return true; int e=EX[v][d]; int T=NX[Z][e],T2=NX[Z][e^4]; for(int Y:PR[Z][d]){ if(nopOK||s.op[Y]==NOP)return true; for(auto[q,f]:PD[p]){ if(s.op[Y]>=0&&s.op[Y]!=CH[q].op)continue; if(T==Y&&CH[p].f>=0&&CH[CH[p].f].op!=CH[q].op)continue; if(T2==Y&&CH[p].r>=0&&CH[CH[p].r].op!=CH[q].op)continue; return true; } } return false; }
static bool solve(S&s);
static bool setSt(S&s,int T,int e,int p,int fromNop){ // register obligation
  if(T<0)return false; int q=s.seen[T][e]; if(q>=0){ if(q!=p)return false; if(fromNop&&s.op[T]==NOP&&!(s.pend[T]>>e&1)){ int z=T,d=e; for(int it=0;it<230;it++){ if(s.op[z]!=NOP||(s.pend[z]>>d&1))return true; int e2=EX[__builtin_ctz(s.mk[z])][d]; z=NX[z][e2]; d=e2; if(z<0||s.seen[z][d]<0)return true; } return false; } return true; }
  if(s.op[T]>=0&&s.op[T]!=NOP&&(s.op[T]!=CH[p].op||!(s.hs[T]>>p&1)))return false; s.seen[T][e]=p; s.pend[T]|=1<<e; return true; }
static bool prop(S&s){ // resolve all pending states of known cells whose exit is determined
  bool ch=true; while(ch){ ch=false; for(int Z=0;Z<nc;Z++)if(s.op[Z]>=0&&s.pend[Z])for(int d=0;d<8;d++)if(s.pend[Z]>>d&1){ int p=s.seen[Z][d]; if(s.op[Z]==HLT){s.pend[Z]&=~(1<<d);ch=true;continue;} int M=s.mk[Z],e=-1; bool uq=true; for(int x=M;x;x&=x-1){int ee=EX[__builtin_ctz(x)][d]; if(e<0)e=ee; else if(e!=ee){uq=false;break;}} if(!uq)continue; s.pend[Z]&=~(1<<d); ch=true;
      if(s.op[Z]==NOP){ if(!setSt(s,NX[Z][e],e,p,1))return false; } else { if(CH[p].f>=0&&!setSt(s,NX[Z][e],e,CH[p].f,0))return false; if(CH[p].r>=0&&!setSt(s,NX[Z][e^4],e^4,CH[p].r,0))return false; } } } return true; }
// feasible exits of an op cell / nop cell for state (Z,d)->p
static inline bool okExit(const S&s,int Z,int e,int p,bool nop,bool nopOK){ if(nop)return accept(s,NX[Z][e],e,p,nopOK); if(CH[p].f>=0&&!accept(s,NX[Z][e],e,CH[p].f,nopOK))return false; if(CH[p].r>=0&&!accept(s,NX[Z][e^4],e^4,CH[p].r,nopOK))return false; return true; }
static bool mergeRec(S&s,int Z,int v,unsigned rest,bool nopOK){ if(!rest)return solve(s); int p=__builtin_ctz(rest); for(int d=0;d<8;d++){ if(s.seen[Z][d]>=0)continue; int e=EX[v][d]; if(!okExit(s,Z,e,p,false,nopOK)||!canNeut(s,Z,d,p,v,nopOK))continue; S t=s; t.seen[Z][d]=p; t.pend[Z]|=1<<d; ++nodes; if(mergeRec(t,Z,v,rest&(rest-1),nopOK))return true; if(abortF)return false; } return false; }
static bool solve(S&s){ if(++nodes>maxNodes){abortF=true;return false;}
  if(!prop(s))return false; int lb=LB(s.hosted); if(s.U<lb)return false; bool nopOK=s.U-1>=lb; // one extra cell available
  int bz=-1,bcnt=1000; bool any=false;
  for(int Z=0;Z<nc;Z++)if(s.pend[Z]){ any=true; int d0=__builtin_ctz(s.pend[Z]); int p0=s.seen[Z][d0]; int cnt=0;
    if(s.op[Z]>=0){ int g=0; for(int x=s.mk[Z];x;x&=x-1)g|=1<<EX[__builtin_ctz(x)][d0]; for(;g;g&=g-1)if(okExit(s,Z,__builtin_ctz(g),p0,s.op[Z]==NOP,nopOK))cnt++; }
    else { bool same=true; for(int d=0;d<8;d++)if((s.pend[Z]>>d&1)&&CH[(int)s.seen[Z][d]].op!=CH[p0].op)same=false; if(same){ if(CH[p0].op==HLT)cnt=1; else for(int e=0;e<8;e++)if(okExit(s,Z,e,p0,false,nopOK))cnt++; if((opN[CH[p0].op]&(opN[CH[p0].op]-1))&&(opN[CH[p0].op]&~s.hosted))cnt+=2; } if(nopOK)cnt+=8; }
    if(cnt<bcnt){bcnt=cnt;bz=Z;if(!cnt)return false;} }
  if(!any){ if(LB(s.hosted))return false; solS=s; return true; }
  int Z=bz,d0=__builtin_ctz(s.pend[Z]),p0=s.seen[Z][d0];
  if(s.op[Z]>=0){ int g[8]={0}; for(int x=s.mk[Z];x;x&=x-1){int w=__builtin_ctz(x);g[EX[w][d0]]|=1<<w;} for(int e=0;e<8;e++)if(g[e]&&okExit(s,Z,e,p0,s.op[Z]==NOP,nopOK)){ S t=s; t.mk[Z]=g[e]; if(solve(t))return true; if(abortF)return false; } return false; }
  bool same=true; unsigned P=0; for(int d=0;d<8;d++)if(s.pend[Z]>>d&1){ if(CH[(int)s.seen[Z][d]].op!=CH[p0].op)same=false; P|=1u<<s.seen[Z][d]; }
  if(same){ int o=CH[p0].op; unsigned all=opN[o]; 
    if(!(P&(P-1))){ // single host
      unsigned h2=s.hosted|P; if(s.U-1>=LB(h2)){ S b=s; b.op[Z]=o; b.hs[Z]=P; b.hosted=h2; b.U--; bool nk=b.U-1>=LB(h2);
        if(o==HLT){ b.mk[Z]=1; if(solve(b))return true; if(abortF)return false; }
        else for(int e=0;e<8;e++){ if(!okExit(s,Z,e,p0,false,nk||nopOK))continue; int m=1<<e; for(int v=8;v<12;v++)if(EX[v][d0]==e&&canNeut(s,Z,d0,p0,v,nopOK))m|=1<<v; S t=b; t.mk[Z]=m; if(solve(t))return true; if(abortF)return false; } } }
    if(all&(all-1)){ // merged hosts: neutral vowel
      for(unsigned sub=all;sub;sub=(sub-1)&all){ if((sub&P)!=P||!(sub&(sub-1)))continue; unsigned h2=s.hosted|sub; if(s.U-1<LB(h2))continue; bool nk=s.U-2>=LB(h2);
        for(int v=8;v<12;v++){ bool ok=true; for(int d=0;d<8&&ok;d++)if(s.pend[Z]>>d&1){ int p=s.seen[Z][d]; if(!okExit(s,Z,EX[v][d],p,false,nk||nopOK)||!canNeut(s,Z,d,p,v,nk||nopOK))ok=false; } if(!ok)continue; S t=s; t.op[Z]=o; t.hs[Z]=sub; t.hosted=h2; t.U--; t.mk[Z]=1<<v; if(mergeRec(t,Z,v,sub&~P,nk||nopOK))return true; if(abortF)return false; } } } }
  if(nopOK){ for(int e=0;e<8;e++){ if(!okExit(s,Z,e,p0,true,true))continue; int m=1<<e; for(int v=8;v<12;v++)if(EX[v][d0]==e)m|=1<<v; S t=s; t.op[Z]=NOP; t.hs[Z]=~0u; t.U--; t.mk[Z]=m; if(solve(t))return true; if(abortF)return false; } }
  return false; }
static int ROOT=3;
static bool fire(S&s,int Z,int w,int p){ if(CH[p].f>=0&&!setSt(s,NX[Z][w],w,CH[p].f,0))return false; if(CH[p].r>=0&&!setSt(s,NX[Z][w^4],w^4,CH[p].r,0))return false; return true; }
static bool t_skip(const S&s,int Z,int d,int p){ int q=s.seen[Z][d]; return q>=0&&q!=p; }
static bool rootSolve(const S&s0){ int p=ROOT; int o=CH[p].op; unsigned all=opN[o]; int pend0=s0.seen[0][2];
  for(int Z=0;Z<nc;Z++){ if(Z==0&&pend0>=0&&CH[pend0].op!=o)continue;
    { S b=s0; b.op[Z]=o; b.hs[Z]=1u<<p; b.hosted|=1u<<p; b.U--; if(b.U>=LB(b.hosted)&&!(Z==0&&pend0>=0&&pend0!=p)){ for(int w=0;w<8;w++){ S t=b; t.mk[Z]=1<<w; if(!fire(t,Z,w,p))continue; if(solve(t))return true; if(abortF)return false; }
        for(int v=8;v<12;v++)for(int d=0;d<8;d++){ if(t_skip(s0,Z,d,p))continue; S t=b; if(t.seen[Z][d]<0){t.seen[Z][d]=p;t.pend[Z]|=1<<d;} t.mk[Z]=1<<v; bool nk=b.U-1>=LB(b.hosted); if(!okExit(t,Z,EX[v][d],p,false,nk)||!canNeut(t,Z,d,p,v,nk))continue; if(solve(t))return true; if(abortF)return false; } } }
    if(all&(all-1))for(unsigned sub=all;sub;sub=(sub-1)&all){ if(!(sub>>p&1)||!(sub&(sub-1)))continue; S b=s0; b.op[Z]=o; b.hs[Z]=sub; b.hosted|=sub; b.U--; if(b.U<LB(b.hosted))continue; if(Z==0&&pend0>=0&&!(sub>>pend0&1))continue; bool nk=b.U-1>=LB(b.hosted); for(int v=8;v<12;v++){ S t=b; t.mk[Z]=1<<v; unsigned rest=sub; if(Z==0&&pend0>=0)rest&=~(1u<<pend0); if(mergeRec(t,Z,v,rest,nk))return true; if(abortF)return false; } }
  } return false; }
static string show(const S&s){ string r; for(int y=0;y<H_;y++){ if(y)r+="\n"; for(int x=0;x<L_[y];x++){int id=base_[y]+x; if(s.op[id]<0)r+="?"; else r+=enc(s.op[id],__builtin_ctz(s.mk[id])); } } return r; }
static int runShape(const vector<int>&R,bool verbose){ H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);}
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; PR[i][ds].clear(); }
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++)if(NX[i][ds]>=0)PR[NX[i][ds]][ds].push_back(i);
 u64 n0=nodes; auto t0=chrono::steady_clock::now(); S s; memset(&s,0,sizeof s); memset(s.op,-1,sizeof s.op); memset(s.seen,-1,sizeof s.seen); s.U=nc; s.seen[0][2]=0; s.pend[0]=4; bool ok=ROOT>=0?rootSolve(s):solve(s); double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 if(ok||verbose||abortF){ for(int x:R)printf("%d,",x); printf(" cells %d nodes %llu %s%s %.2fs\n",nc,nodes-n0,ok?"FOUND":"none",abortF?" ABORT":"",el); if(ok)printf("%s\n",show(solS).c_str()); fflush(stdout);} bool a=abortF; abortF=false; return ok?1:a?2:0; }
static bool load(Pg g){ NN=g.n; needAll=0; memset(opN,0,sizeof opN); for(auto&v:PD)v.clear(); unsigned char u[64][2]={}; for(size_t i=0;i<tests.size();i++)if(!runCfg(g,0,tests[i],sorted_[i],u))return false; int e=0; for(int i=0;i<NN;i++){ CH[i]={g.a[i].op,u[i][0]?g.a[i].f:-1,u[i][1]?g.a[i].r:-1}; e+=u[i][0]+u[i][1]; needAll|=1ull<<CH[i].op; opN[CH[i].op]|=1u<<i; } for(int i=0;i<NN;i++){ if(CH[i].f>=0)PD[CH[i].f].push_back({i,1}); if(CH[i].r>=0)PD[CH[i].r].push_back({i,0}); } fprintf(stderr,"nodes %d live edges %d\n",NN,e); return true; }
int main(int ac,char**av){ for(int w=0;w<12;w++)for(int d=0;d<8;d++)EX[w][d]=VF_(w,d);
  for(auto t:vector<vector<int>>{{3,1,2},{2,1,0,-3},{-1,-2,5,4,7}})addt(t); stdTests(); if(!load(loadCfg(av[1]))){puts("bad chart");return 1;}
  if(getenv("ROOT"))ROOT=atoi(getenv("ROOT")); string mode=av[2]; if(mode=="shapes"){ for(int a=3;a<ac;a++){ vector<int> R; stringstream s2(av[a]); string b; while(getline(s2,b,','))R.push_back(stoi(b)); runShape(R,true);} }
  else { int H=atoi(av[3]),n=atoi(av[4]); int part=ac>5?atoi(av[5]):0,parts=ac>6?atoi(av[6]):1; vector<int> R(H); u64 cnt=0,fnd=0,done=0; auto t0=chrono::steady_clock::now(),tl=t0; function<void(int,int)> rec=[&](int i,int left){ if(i==H-1){ R[i]=left; if(R[0]>=1){ if((int)(cnt++%parts)==part){ done++; fnd+=runShape(R,false)!=0; auto t=chrono::steady_clock::now(); if(chrono::duration<double>(t-tl).count()>30){tl=t; fprintf(stderr,"H %d n %d at %llu done %llu found %llu nodes %llu %.0fs\n",H,n,cnt,done,fnd,nodes,chrono::duration<double>(t-t0).count());} } } return; } for(int x=0;x<=left;x++){R[i]=x;rec(i+1,left-x);} }; rec(0,n); printf("H %d n %d part %d/%d shapes %llu of %llu found %llu nodes %llu %.1fs\n",H,n,part,parts,done,cnt,fnd,nodes,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); }
}
