// exhaustive search: does any program text with the given row lengths implement the chart (up to unfolding)?
// forward checking + fewest-options-first + decisive host sets.
#include "../vm.h"
struct CN{int op,f,r;}; static CN CH[64]; static int NN; static unsigned opN[64]; static u64 needAll=0;
static unsigned char EX[12][8]; static int H_,mc_,nc,L_[40],base_[40],rowOf[40],colOf[40];
static int NX[32][8]; static vector<int> PR[32][8]; static vector<pair<int,int>> PD[64];
static const int NEUT=0xF00;
struct S{ signed char op[26]; signed char seen[26][8]; unsigned char pend[26]; short mk[26]; unsigned hs[26]; unsigned hosted; int U; };
static int WM=2; static u64 nodes=0,maxNodes=~0ull; static bool abortF=false; static S solS;
static inline void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
static inline int LB(unsigned hosted){ int m=0; for(u64 x=needAll;x;x&=x-1)if(opN[__builtin_ctzll(x)]&~hosted)m++; return m; }
static inline int LBK(const S&s){ int k[64]={0}; int mixed=0; for(int Z=0;Z<nc;Z++)if(s.op[Z]<0&&s.pend[Z]){ int o=-1; bool mx=false; for(int d=0;d<8;d++)if(s.pend[Z]>>d&1){int q=CH[(int)s.seen[Z][d]].op; if(o<0)o=q; else if(o!=q)mx=true;} if(mx)mixed++; else k[o]++; } int m=mixed; for(u64 x=needAll;x;x&=x-1){int o=__builtin_ctzll(x); int need=(opN[o]&~s.hosted)?1:0; m+=max(need,k[o]); } return m; }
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
  if(!prop(s))return false; int lb=LB(s.hosted); if(s.U<lb||s.U<LBK(s))return false; bool nopOK=s.U-1>=lb; // one extra cell available
  int bz=-1,bcnt=1000; bool any=false;
  for(int Z=0;Z<nc;Z++)if(s.pend[Z]){ any=true; int d0=__builtin_ctz(s.pend[Z]); int p0=s.seen[Z][d0]; int cnt=0;
    if(s.op[Z]>=0){ int g=0; for(int x=s.mk[Z];x;x&=x-1)g|=1<<EX[__builtin_ctz(x)][d0]; for(;g;g&=g-1)if(okExit(s,Z,__builtin_ctz(g),p0,s.op[Z]==NOP,nopOK))cnt++; }
    else { bool same=true; for(int d=0;d<8;d++)if((s.pend[Z]>>d&1)&&CH[(int)s.seen[Z][d]].op!=CH[p0].op)same=false; if(same){ if(CH[p0].op==HLT)cnt=1; else for(int e=0;e<8;e++)if(okExit(s,Z,e,p0,false,nopOK))cnt++; { unsigned u=opN[CH[p0].op]&~s.hosted; if(u&(u-1))cnt+=WM; else if((opN[CH[p0].op]&(opN[CH[p0].op]-1))&&u)cnt+=2; } } if(nopOK)cnt+=8; }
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
static string show(const S&s){ string r; for(int y=0;y<H_;y++){ if(y)r+="\n"; for(int x=0;x<L_[y];x++){int id=base_[y]+x; if(s.op[id]<0)r+="?"; else r+=enc(s.op[id],__builtin_ctz(s.mk[id])); } } return r; }
static int runShape(const vector<int>&R,bool verbose){ H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);}
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; PR[i][ds].clear(); }
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++)if(NX[i][ds]>=0)PR[NX[i][ds]][ds].push_back(i);
 u64 n0=nodes; auto t0=chrono::steady_clock::now(); S s; memset(&s,0,sizeof s); memset(s.op,-1,sizeof s.op); memset(s.seen,-1,sizeof s.seen); s.U=nc; s.seen[0][2]=0; s.pend[0]=4; bool ok=solve(s); double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 if(verbose){ for(int x:R)printf("%d,",x); printf(" cells %d nodes %llu %s%s %.2fs\n",nc,nodes-n0,ok?"FOUND":"none",abortF?" ABORT":"",el); if(ok)printf("%s\n",show(solS).c_str()); fflush(stdout);} bool a=abortF; abortF=false; return ok?1:a?2:0; }
static bool load(Pg g){ NN=g.n; needAll=0; memset(opN,0,sizeof opN); for(auto&v:PD)v.clear(); unsigned char u[64][2]={}; for(size_t i=0;i<tests.size();i++)if(!runCfg(g,0,tests[i],sorted_[i],u))return false; int e=0; for(int i=0;i<NN;i++){ CH[i]={g.a[i].op,u[i][0]?g.a[i].f:-1,u[i][1]?g.a[i].r:-1}; e+=u[i][0]+u[i][1]; needAll|=1ull<<CH[i].op; opN[CH[i].op]|=1u<<i; } for(int i=0;i<NN;i++){ if(CH[i].f>=0)PD[CH[i].f].push_back({i,1}); if(CH[i].r>=0)PD[CH[i].r].push_back({i,0}); } fprintf(stderr,"nodes %d live edges %d\n",NN,e); return true; }

// completeness test: random grids -> chart (minimised control-state graph) -> the search must find a layout on the same shape
int main(int ac,char**av){ for(int w=0;w<12;w++)for(int d=0;d<8;d++)EX[w][d]=VF_(w,d); mt19937 g(atoi(av[1])); int want=atoi(av[2]); double neutP=atof(av[3]); int nmin=atoi(av[4]),nmax=atoi(av[5]); int done=0,bad=0,shared=0,withnop=0; u64 tn=0; int ab=0;
 while(done<want){ int H=1+g()%4; int n=nmin+g()%(nmax-nmin+1); vector<int> R(H,0); R[0]=1; for(int i=1;i<n;i++)R[g()%H]++; 
  H_=H; mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);}
  for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; }
  static const int pool[]={DUP,SUB,CMP,BR,ADD,SWP,M0,M1,S0,S1,RD,PRN}; int K=4+g()%8; vector<int> op(nc),w(nc); for(int i=0;i<nc;i++){ op[i]=(g()%100<12)?NOP:pool[g()%K]; w[i]=(g()%1000<neutP*1000)?8+g()%4:g()%8; }
  // reachable control states of op cells
  map<pair<int,int>,int> id; vector<pair<int,int>> st; bool okk=true; auto land=[&](int z,int d)->int{ int it=0; while(op[z]==NOP){ if(++it>200){okk=false;return -1;} int e=EX[w[z]][d]; z=NX[z][e]; d=e; } auto k=make_pair(z,d); if(!id.count(k)){id[k]=st.size();st.push_back(k);} return id[k]; };
  land(0,2); if(!okk)continue; vector<array<int,2>> E; for(size_t i=0;i<st.size()&&okk;i++){ auto[z,d]=st[i]; int e=EX[w[z]][d]; int a=land(NX[z][e],e); int b=okk?land(NX[z][e^4],e^4):-1; E.push_back({a,b}); } if(!okk)continue;
  int m=st.size(); if(m<5)continue; vector<int> cl(m); for(int i=0;i<m;i++)cl[i]=op[st[i].first]; int nk=0; for(int rep=0;rep<m+2;rep++){ map<array<int,3>,int> mp; vector<int> c2(m); for(int i=0;i<m;i++){array<int,3> key={cl[i],cl[E[i][0]],cl[E[i][1]]}; if(!mp.count(key)){int q=mp.size();mp[key]=q;} c2[i]=mp[key];} cl=c2; nk=mp.size(); }
  if(nk>30||nk<5)continue; vector<int> ren(nk,-1); int q=0; vector<int> rep; for(int i=0;i<m;i++)if(ren[cl[i]]<0){ren[cl[i]]=q++;rep.push_back(i);} // start = 0
  NN=nk; needAll=0; memset(opN,0,sizeof opN); for(auto&v:PD)v.clear(); for(int k=0;k<nk;k++){ int i=rep[k]; CH[k]={op[st[i].first],ren[cl[E[i][0]]],ren[cl[E[i][1]]]}; needAll|=1ull<<CH[k].op; opN[CH[k].op]|=1u<<k; } for(int i=0;i<NN;i++){PD[CH[i].f].push_back({i,1});PD[CH[i].r].push_back({i,0});}
  // drop random edges that are not needed? keep all live
  set<int> usedc; for(auto&x:st)usedc.insert(x.first); map<int,set<int>> hc; for(int i=0;i<m;i++)hc[st[i].first].insert(ren[cl[i]]); int sh=0; for(auto&x:hc)if(x.second.size()>1)sh=1; shared+=sh; bool nn=false; for(int i=0;i<nc;i++)if(op[i]==NOP)nn=true; withnop+=nn;
  maxNodes=nodes+20000000; u64 a=nodes; int r=runShape(R,false); tn+=nodes-a; done++; if(r==2){ab++;} else if(r!=1){ bad++; printf("MISSED: "); for(int x:R)printf("%d,",x); puts(""); int k=0; for(int y=0;y<H;y++){for(int x=0;x<R[y];x++){printf("%s",enc(op[k],w[k]).c_str());k++;}puts("");} if(bad>5)return 1; } }
 printf("instances %d shared-cell %d with-nop %d missed %d aborted %d nodes %llu\n",done,shared,withnop,bad,ab,tn); }
