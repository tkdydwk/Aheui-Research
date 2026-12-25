// exhaustive: does any program text with given row lengths implement the flow chart (live edges only), up to unfolding?
// obligations (r,c,ds,p): control state must implement chart node p. Lazy cells, vowel masks, nop cells and blanks allowed.
#include "../vm.h"
struct CN{int op,f,r;}; static vector<CN> CH; static int NN; // f/r = -1 dead
static unsigned char EX[12][8];
static int H_,mc_,nc,L_[40],base_[40];
struct Ob{signed char r,c,ds,p;};
struct S{ signed char op[26]; short mk[26]; signed char seen[26][8]; int U; u64 placed; vector<Ob> todo; };
static u64 nodes=0,maxNodes=~0ull,sols=0; static bool stopFirst=true,abortF=false; static S solS;
static inline void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
static u64 needAll=0;
static int cntNodes[64];
// skip blanks beyond row end; returns false if stuck
static bool land(int&r,int&c,int ds){ int it=0; while(c>=L_[r]){ if(++it>100)return false; mv(r,c,ds);} return true; }
static u64 opNodes[64]; // chart nodes by op
static const int NEUT=0xF00;
static int needCells(const S&s){ // lower bound on further op cells
  unsigned hosted=0; u64 neut=0; for(int i=0;i<nc;i++)if(s.op[i]>=0&&s.op[i]!=NOP){ for(int d=0;d<8;d++)if(s.seen[i][d]>=0)hosted|=1u<<s.seen[i][d]; if(s.mk[i]&NEUT)neut|=1ull<<s.op[i]; }
  int m=0; for(u64 x=needAll;x;x&=x-1){int o=__builtin_ctzll(x); if((opNodes[o]&~hosted)&&!(neut>>o&1))m++;} return m; }
static bool solve(S&s){
  if(++nodes>maxNodes){abortF=true;return false;}
  // propagate
  while(true){
    int pick=-1; bool prog=false;
    for(size_t i=0;i<s.todo.size();i++){ Ob o=s.todo[i]; int id=base_[o.r]+o.c;
      if(s.op[id]<0)continue;
      int sn=s.seen[id][o.ds];
      if(sn>=0){ if(sn!=o.p)return false; s.todo[i]=s.todo.back(); s.todo.pop_back(); prog=true; break; }
      bool nop=s.op[id]==NOP; if(!nop&&s.op[id]!=CH[o.p].op)return false;
      if(!nop&&CH[o.p].op==HLT){ s.seen[id][o.ds]=o.p; s.todo[i]=s.todo.back(); s.todo.pop_back(); prog=true; break; }
      // exit determined?
      int M=s.mk[id],e=-1; bool uniq=true; for(int x=M;x;x&=x-1){int w=__builtin_ctz(x); int ee=EX[w][o.ds]; if(e<0)e=ee; else if(ee!=e){uniq=false;break;}}
      if(!uniq){ if(pick<0)pick=i; continue; }
      s.seen[id][o.ds]=o.p; s.todo[i]=s.todo.back(); s.todo.pop_back();
      auto go=[&](int ex,int p)->bool{ int r=o.r,c=o.c; mv(r,c,ex); if(!land(r,c,ex))return false; int j=base_[r]+c; if(s.op[j]>=0){ int sn=s.seen[j][ex]; if(sn>=0&&sn!=p)return false; if(s.op[j]!=NOP&&s.op[j]!=CH[p].op)return false; if(sn==p){ if(!nop||s.op[j]!=NOP)return true; int a=r,b=c,d=ex; for(int it=0;it<230;it++){ int q=base_[a]+b; if(s.op[q]!=NOP||s.seen[q][d]<0)return true; int e2=EX[__builtin_ctz(s.mk[q])][d]; mv(a,b,e2); if(!land(a,b,e2))return false; d=e2; } return false; } } for(auto&q:s.todo)if(q.r==r&&q.c==c&&q.ds==ex){ return q.p==p; } s.todo.push_back({(signed char)r,(signed char)c,(signed char)ex,(signed char)p}); return true; };
      if(nop){ if(!go(e,o.p))return false; } else { if(CH[o.p].f>=0&&!go(e,CH[o.p].f))return false; if(CH[o.p].r>=0&&!go(e^4,CH[o.p].r))return false; }
      prog=true; break; }
    if(prog)continue;
    if(s.todo.empty()){ sols++; solS=s; return true; }
    if(pick>=0){ // split mask by exit
      Ob o=s.todo[pick]; int id=base_[o.r]+o.c; int g[8]={0}; for(int x=s.mk[id];x;x&=x-1){int w=__builtin_ctz(x); g[EX[w][o.ds]]|=1<<w;}
      for(int e=0;e<8;e++)if(g[e]){ S t=s; t.mk[id]=g[e]; if(solve(t)&&stopFirst)return true; if(abortF)return false; } return false; }
    // all todo cells unknown: conflicts among same-cell obligations; choose the cell with most obligations
    int m=needCells(s); if(s.U<m)return false;
    int best=0,bc=-1; for(size_t i=0;i<s.todo.size();i++){int id=base_[s.todo[i].r]+s.todo[i].c,k=0; for(auto&q:s.todo)if(base_[q.r]+q.c==id)k++; if(k>bc){bc=k;best=i;}}
    Ob o=s.todo[best]; int id=base_[o.r]+o.c; int opn=CH[o.p].op;
     bool same=true; for(auto&q:s.todo)if(base_[q.r]+q.c==id&&CH[q.p].op!=opn)same=false;
    if(same&&s.U>=m){ S t=s; t.op[id]=opn; t.mk[id]=opn==HLT?1:0xFFF; t.U--; t.placed|=1ull<<opn; if(solve(t)&&stopFirst)return true; if(abortF)return false; }
    if(s.U-1>=m){ S t=s; t.op[id]=NOP; t.mk[id]=0xFFF; t.U--; if(solve(t)&&stopFirst)return true; }
    return false;
  } }
static string show(const S&s){ string r; for(int y=0;y<H_;y++){ if(y)r+="\n"; for(int x=0;x<L_[y];x++){int id=base_[y]+x; if(s.op[id]<0)r+="?"; else r+=enc(s.op[id],__builtin_ctz(s.mk[id])); } } return r; }
static void runShape(const vector<int>&R,bool verbose){ H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;nc+=R[i];mc_=max(mc_,R[i]);} S s; memset(s.op,-1,sizeof s.op); memset(s.seen,-1,sizeof s.seen); memset(s.mk,0,sizeof s.mk); s.U=nc; s.placed=0; s.todo={{0,0,2,0}}; u64 n0=nodes; auto t0=chrono::steady_clock::now(); bool ok=solve(s); double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); if(verbose||ok){ for(int x:R)printf("%d,",x); printf(" cells %d nodes %llu %s%s %.2fs\n",nc,nodes-n0,ok?"FOUND":"none",abortF?" ABORT":"",el); if(ok)printf("%s\n",show(solS).c_str()); fflush(stdout);} abortF=false; }
int main(int ac,char**av){ // cover chart.cfg  mode args
  for(int w=0;w<12;w++)for(int d=0;d<8;d++)EX[w][d]=VF_(w,d);
  Pg g=loadCfg(av[1]); NN=g.n; vector<array<bool,2>> live(NN,{false,false}); for(auto t:vector<vector<int>>{{3,1,2},{2,1,0,-3},{-1,-2,5,4,7}})addt(t); stdTests(); { unsigned char u[64][2]={}; for(size_t i=0;i<tests.size();i++)if(!runCfg(g,0,tests[i],sorted_[i],u)){printf("bad cfg\n");return 1;} int e=0; for(int i=0;i<NN;i++){ CH.push_back({g.a[i].op,u[i][0]?g.a[i].f:-1,u[i][1]?g.a[i].r:-1}); e+=u[i][0]+u[i][1]; needAll|=1ull<<g.a[i].op; opNodes[g.a[i].op]|=1ull<<i; } fprintf(stderr,"nodes %d live edges %d ops %d\n",NN,e,__builtin_popcountll(needAll)); }
  string mode=av[2]; if(mode=="shapes"){ for(int a=3;a<ac;a++){ vector<int> R; stringstream s2(av[a]); string b; while(getline(s2,b,','))R.push_back(stoi(b)); runShape(R,true);} }
  else { // all H n [maxSecs]
    int H=atoi(av[3]),n=atoi(av[4]); vector<int> R(H); u64 cnt=0; auto t0=chrono::steady_clock::now(); function<void(int,int)> rec=[&](int i,int left){ if(i==H-1){ R[i]=left; if(R[0]>=1){cnt++; runShape(R,false);} return; } for(int x=0;x<=left;x++){R[i]=x;rec(i+1,left-x);} }; rec(0,n); printf("H %d n %d shapes %llu nodes %llu sols %llu %.1fs\n",H,n,cnt,nodes,sols,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); }
}
