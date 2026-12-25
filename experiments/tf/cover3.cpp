// plan-first exhaustive search. For every partition of the chart nodes into same-op groups (primary cells).
#include "../vm.h"
struct CN{int op,f,r;}; static vector<CN> CH; static int NN;
static unsigned char EX[12][8]; static int H_,mc_,nc,L_[40],base_[40],rowOf[40],colOf[40];
struct Ob{signed char id,ds,p;}; // landed on an existing character cell
struct S{ signed char op[26]; short mk[26]; signed char seen[26][8]; int U; int slack; unsigned long long placedG; int nt; Ob todo[64]; };
static u64 nodes=0,maxNodes=~0ull,sols=0; static bool abortF=false; static S solS; static int slackMax=99;
static int NX[40][8]; // landing cell or -1
static int PRn[40][8],PR[40][8][40]; static vector<pair<int,int>> PD[64]; static bool useBack=true;
static inline void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
static int grp[64]; static unsigned gmem[64]; static int NG;
static const int NEUT=0xF00;
static bool add(S&s,int id,int ds,int p,bool fromNop){ // returns false on conflict
  if(id<0)return false; if(s.op[id]>=0){ int sn=s.seen[id][ds]; if(sn>=0&&sn!=p)return false; if(s.op[id]!=NOP&&s.op[id]!=CH[p].op)return false; if(sn==p){ if(!fromNop||s.op[id]!=NOP)return true; int q=id,d=ds; for(int it=0;it<230;it++){ if(s.op[q]!=NOP||s.seen[q][d]<0)return true; int e=EX[__builtin_ctz(s.mk[q])][d]; q=NX[q][e]; d=e; if(q<0)return false; } return false; } }
  for(int i=0;i<s.nt;i++)if(s.todo[i].id==id&&s.todo[i].ds==ds)return s.todo[i].p==p; s.todo[s.nt++]={(signed char)id,(signed char)ds,(signed char)p}; return true; }
static bool solve(S&s);
struct Bk{int z,d,p;};
// every (z,d)->p must have a predecessor control state: necessary condition, branched
static bool back(S&s,const vector<Bk>&L,size_t k);
static bool mkMulti(S&t,int id,int g,const vector<Bk>&L,size_t k); // choose incoming directions of the remaining members of group g at cell id, then continue
static bool back(S&s,const vector<Bk>&L,size_t k){
  if(k==L.size())return solve(s); if(abortF)return false; ++nodes; Bk b=L[k]; if(b.p==0&&b.z==0&&b.d==2){ if(back(s,L,k+1))return true; } // start state itself
  for(int i=0;i<PRn[b.z][b.d];i++){ int Y=PR[b.z][b.d][i];
    if(s.op[Y]>=0){ bool okk=false; int M=s.mk[Y]; if(s.op[Y]==NOP)okk=(M>>b.d&1)||(M&NEUT); else for(auto[q,f]:PD[b.p])if(CH[q].op==s.op[Y]&&((M>>(f?b.d:b.d^4)&1)||(M&NEUT)))okk=true; if(okk){ S t=s; if(back(t,L,k+1))return true; } continue; }
    if(s.U<1)continue;
    for(auto[q,f]:PD[b.p]){ int w=f?b.d:(b.d^4); int g=grp[q]; bool multi=gmem[g]&(gmem[g]-1); bool placed=s.placedG>>g&1; bool clash=false; for(int j=0;j<s.nt;j++)if(s.todo[j].id==Y&&CH[s.todo[j].p].op!=CH[q].op)clash=true; if(clash)continue;
      // set vowel
      for(int prim=0;prim<2;prim++){ if(prim&&(placed||multi))continue; if(!prim&&s.slack<1)continue; S t=s; t.op[Y]=CH[q].op; t.mk[Y]=1<<w; t.U--; if(prim)t.placedG|=1ull<<g; else t.slack--; if(CH[q].f>=0&&!add(t,NX[Y][w],w,CH[q].f,false))continue; if(CH[q].r>=0&&!add(t,NX[Y][w^4],w^4,CH[q].r,false))continue; if(back(t,L,k+1))return true; }
      // neutral vowel, incoming along the same axis
      for(int inv=0;inv<2;inv++){ int d0=inv?b.d^4:b.d; int m=0; for(int v=8;v<12;v++)if(EX[v][d0]==w)m|=1<<v; if(!m)continue;
        for(int prim=0;prim<2;prim++){ if(prim&&placed)continue; if(!prim&&s.slack<1)continue; S t=s; t.op[Y]=CH[q].op; t.mk[Y]=m; t.U--; if(prim)t.placedG|=1ull<<g; else t.slack--; if(!add(t,Y,d0,q,false))continue; vector<Bk> L2(L.begin()+k+1,L.end()); if(prim&&multi){ if(mkMulti(t,Y,g,L2,0))return true; } else if(back(t,L2,0))return true; } } }
    if(s.slack>=1){ // nop
      { S t=s; t.op[Y]=NOP; t.mk[Y]=1<<b.d; t.U--; t.slack--; if(back(t,L,k+1))return true; }
      for(int inv=0;inv<2;inv++){ int d0=inv?b.d^4:b.d; int m=0; for(int v=8;v<12;v++)if(EX[v][d0]==b.d)m|=1<<v; if(!m)continue; S t=s; t.op[Y]=NOP; t.mk[Y]=m; t.U--; t.slack--; if(!add(t,Y,d0,b.p,false))continue; if(back(t,L,k+1))return true; } }
  } return false; }
static bool mkMulti(S&t,int id,int g,const vector<Bk>&L,size_t k0){
  vector<int> rest; for(unsigned x=gmem[g];x;x&=x-1){int p=__builtin_ctz(x); bool has=false; for(int k=0;k<t.nt;k++)if(t.todo[k].id==id&&t.todo[k].p==p)has=true; if(!has)rest.push_back(p);}
  vector<Bk> L2(L.begin()+k0,L.end());
  function<bool(S&,size_t,vector<Bk>&)> rec=[&](S&u,size_t k,vector<Bk>&LL)->bool{ if(k==rest.size())return back(u,LL,0); for(int d=0;d<8;d++){ bool used=false; for(int q=0;q<u.nt;q++)if(u.todo[q].id==id&&u.todo[q].ds==d)used=true; if(used)continue; S v=u; v.todo[v.nt++]={(signed char)id,(signed char)d,(signed char)rest[k]}; LL.push_back({id,d,rest[k]}); bool r=rec(v,k+1,LL); LL.pop_back(); if(r)return true; if(abortF)return false; } return false; };
  return rec(t,0,L2); }
static bool solve(S&s){
  if(++nodes>maxNodes){abortF=true;return false;}
  while(true){ int pick=-1; bool prog=false;
    for(int i=0;i<s.nt;i++){ Ob o=s.todo[i]; int id=o.id; if(s.op[id]<0)continue;
      int sn=s.seen[id][o.ds]; if(sn>=0){ if(sn!=o.p)return false; s.todo[i]=s.todo[--s.nt]; prog=true; break; }
      bool nop=s.op[id]==NOP; if(!nop&&s.op[id]!=CH[o.p].op)return false;
      if(!nop&&CH[o.p].op==HLT){ s.seen[id][o.ds]=o.p; s.todo[i]=s.todo[--s.nt]; prog=true; break; }
      int M=s.mk[id],e=-1; bool uniq=true; for(int x=M;x;x&=x-1){int w=__builtin_ctz(x); int ee=EX[w][o.ds]; if(e<0)e=ee; else if(ee!=e){uniq=false;break;}}
      if(!uniq){ if(pick<0)pick=i; continue; }
      s.seen[id][o.ds]=o.p; s.todo[i]=s.todo[--s.nt];
      if(nop){ if(!add(s,NX[id][e],e,o.p,true))return false; } else { if(CH[o.p].f>=0&&!add(s,NX[id][e],e,CH[o.p].f,false))return false; if(CH[o.p].r>=0&&!add(s,NX[id][e^4],e^4,CH[o.p].r,false))return false; }
      prog=true; break; }
    if(prog)continue;
    if(!s.nt){ if(__builtin_popcountll(s.placedG)<NG){ /* group never reached: cannot happen for connected charts */ return false;} sols++; solS=s; return true; }
    if(pick>=0){ Ob o=s.todo[pick]; int id=o.id; int g[8]={0}; for(int x=s.mk[id];x;x&=x-1){int w=__builtin_ctz(x); g[EX[w][o.ds]]|=1<<w;}
      for(int e=0;e<8;e++)if(g[e]){ S t=s; t.mk[id]=g[e]; if(solve(t))return true; if(abortF)return false; } return false; }
    // unknown cells only: choose cell with most obligations, prefer merged groups
    int best=0,bc=-1; for(int i=0;i<s.nt;i++){int k=0; for(int j=0;j<s.nt;j++)if(s.todo[j].id==s.todo[i].id)k+=4; int g=grp[s.todo[i].p]; if(!(s.placedG>>g&1)&&(gmem[g]&(gmem[g]-1)))k+=2; if(k>bc){bc=k;best=i;}}
    Ob o=s.todo[best]; int id=o.id,opn=CH[o.p].op; bool same=true; for(int j=0;j<s.nt;j++)if(s.todo[j].id==id&&CH[s.todo[j].p].op!=opn)same=false;
    if(same){
      // (i) primary cell for one of the unplaced groups among the obligations of this cell
      unsigned long long tried=0; for(int j=0;j<s.nt;j++)if(s.todo[j].id==id){ int g=grp[s.todo[j].p]; if((s.placedG>>g&1)||(tried>>g&1))continue; tried|=1ull<<g; if(s.U<1)continue;
        S t=s; t.op[id]=opn; t.U--; t.placedG|=1ull<<g; bool multi=gmem[g]&(gmem[g]-1); t.mk[id]=opn==HLT?1:(multi?NEUT:0xFFF);
        if(!multi){ if(solve(t))return true; if(abortF)return false; }
        else { vector<Bk> L; if(mkMulti(t,id,g,L,0))return true; if(abortF)return false; } }
      // (ii) non-primary copy
      if(s.slack>=1){ S t=s; t.op[id]=opn; t.U--; t.slack--; t.mk[id]=opn==HLT?1:0xFFF; if(solve(t))return true; if(abortF)return false; }
    }
    if(s.slack>=1){ S t=s; t.op[id]=NOP; t.U--; t.slack--; t.mk[id]=0xFFF; if(solve(t))return true; }
    return false;
  } }
static string show(const S&s){ string r; for(int y=0;y<H_;y++){ if(y)r+="\n"; for(int x=0;x<L_[y];x++){int id=base_[y]+x; if(s.op[id]<0)r+="?"; else r+=enc(s.op[id],__builtin_ctz(s.mk[id])); } } return r; }
static vector<vector<unsigned>> plans; static map<string,u64> planNodes;
static bool runShape(const vector<int>&R,bool verbose,int minX,int maxX){ H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);}
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; }
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++)PRn[i][ds]=0; for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++)if(NX[i][ds]>=0){int z=NX[i][ds]; PR[z][ds][PRn[z][ds]++]=i;}
 u64 n0=nodes; auto t0=chrono::steady_clock::now(); bool any=false;
 for(auto&pl:plans){ NG=pl.size(); int X=NN-NG; if(X<minX||X>maxX)continue; if(nc<NG)continue; for(int g=0;g<NG;g++){gmem[g]=pl[g]; for(unsigned x=pl[g];x;x&=x-1)grp[__builtin_ctz(x)]=g;}
  S s; memset(s.op,-1,sizeof s.op); memset(s.seen,-1,sizeof s.seen); memset(s.mk,0,sizeof s.mk); s.U=nc; s.slack=min(slackMax,nc-NG); s.placedG=0; s.nt=1; s.todo[0]={0,2,0}; u64 a=nodes; bool ok=false; int g0=-1,bs=-1; for(int g=0;g<NG;g++)if(gmem[g]&(gmem[g]-1)){ int o=CH[__builtin_ctz(gmem[g])].op; int sc=__builtin_popcount(gmem[g])*10+(o==DUP?5:o==M0?4:o==S0?3:o==M1?2:1); if(sc>bs){bs=sc;g0=g;} }
  if(g0<0)ok=solve(s); else { int o=CH[__builtin_ctz(gmem[g0])].op; for(int Z=0;Z<nc&&!ok;Z++){ S t=s; t.op[Z]=o; t.mk[Z]=NEUT; t.U--; t.placedG|=1ull<<g0; if(Z==0&&CH[0].op!=o)continue; vector<Bk> L; ok=mkMulti(t,Z,g0,L,0); } }
  planNodes[to_string(X)]+=nodes-a; if(ok){ any=true; for(int x:R)printf("%d,",x); printf(" X=%d FOUND\n%s\n",X,show(solS).c_str()); fflush(stdout);} if(abortF){printf("ABORT\n");abortF=false;} }
 double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(verbose){ for(int x:R)printf("%d,",x); printf(" cells %d nodes %llu %s %.2fs\n",nc,nodes-n0,any?"FOUND":"none",el); for(auto&k:planNodes)printf(" X%s:%llu",k.first.c_str(),k.second); puts(""); fflush(stdout);} return any; }
int main(int ac,char**av){ for(int w=0;w<12;w++)for(int d=0;d<8;d++)EX[w][d]=VF_(w,d);
  Pg g=loadCfg(av[1]); NN=g.n; for(auto t:vector<vector<int>>{{3,1,2},{2,1,0,-3},{-1,-2,5,4,7}})addt(t); stdTests(); { unsigned char u[64][2]={}; for(size_t i=0;i<tests.size();i++)if(!runCfg(g,0,tests[i],sorted_[i],u)){printf("bad cfg\n");return 1;} int e=0; for(int i=0;i<NN;i++){ CH.push_back({g.a[i].op,u[i][0]?g.a[i].f:-1,u[i][1]?g.a[i].r:-1}); e+=u[i][0]+u[i][1]; } for(int i=0;i<NN;i++){ if(CH[i].f>=0)PD[CH[i].f].push_back({i,1}); if(CH[i].r>=0)PD[CH[i].r].push_back({i,0}); } fprintf(stderr,"nodes %d live edges %d\n",NN,e); }
  // partitions
  { vector<unsigned> cur; function<void(int)> rec=[&](int i){ if(i==NN){plans.push_back(cur);return;} for(size_t k=0;k<cur.size();k++)if(CH[__builtin_ctz(cur[k])].op==CH[i].op){cur[k]|=1u<<i;rec(i+1);cur[k]&=~(1u<<i);} cur.push_back(1u<<i);rec(i+1);cur.pop_back(); }; rec(0); sort(plans.begin(),plans.end(),[](auto&a,auto&b){return a.size()>b.size();}); fprintf(stderr,"plans %zu\n",plans.size()); }
  string mode=av[2]; if(mode=="shapes"){ int a0=atoi(av[3]),a1=atoi(av[4]); for(int a=5;a<ac;a++){ vector<int> R; stringstream s2(av[a]); string b; while(getline(s2,b,','))R.push_back(stoi(b)); runShape(R,true,a0,a1);} }
  else { int H=atoi(av[3]),n=atoi(av[4]),a0=atoi(av[5]),a1=atoi(av[6]); vector<int> R(H); u64 cnt=0,fnd=0; auto t0=chrono::steady_clock::now(); function<void(int,int)> rec=[&](int i,int left){ if(i==H-1){ R[i]=left; if(R[0]>=1){cnt++; fnd+=runShape(R,false,a0,a1);} return; } for(int x=0;x<=left;x++){R[i]=x;rec(i+1,left-x);} }; rec(0,n); printf("H %d n %d X %d..%d shapes %llu found %llu nodes %llu %.1fs\n",H,n,a0,a1,cnt,fnd,nodes,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); }
}
