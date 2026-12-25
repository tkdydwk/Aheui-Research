// exhaustive: every program text with the given row lengths whose command trace (ops + success/fail, nops removed)
// equals that of the reference program on the given inputs.  lazy cell filling, lazy vowel classes.
#include "../vm.h"
static vector<vector<pair<int,int>>> TR; // (op,ok) ; ends with HLT
static unsigned needMask0=0; // bitmask of ops used (NO<=34 -> use u64)
static u64 needAll=0;
static bool traceOf(const string&txt,const vector<int>&t,vector<pair<int,int>>&out){
  // parse text -> grid
  vector<vector<int>> cp(1); for(size_t i=0;i<txt.size();){unsigned char c=txt[i]; if(c=='\n'){cp.push_back({});i++;continue;} if(c<0x80){cp.back().push_back(c);i++;} else if((c>>5)==6){cp.back().push_back(((c&31)<<6)|(txt[i+1]&63));i+=2;} else {cp.back().push_back(((c&15)<<12)|((txt[i+1]&63)<<6)|(txt[i+2]&63));i+=3;}}
  int H=cp.size(),mc=0; for(auto&r:cp)mc=max(mc,(int)r.size());
  auto so=t; sort(so.begin(),so.end()); resetVM(); int r=0,c=0,ds=2; out.clear();
  map<int,int> vm; static const int vi[]={0,2,13,17,4,6,8,12,1,18,20,19}; for(int w=0;w<12;w++)vm[vi[w]]=w;
  for(int k=0;k<2000000;k++){
    int op=NOP,w=8; if(c<(int)cp[r].size()){int x=cp[r][c]; if(x>=0xAC00&&x<=0xD7A3){int b=x-0xAC00; int l=b/588,v=b/28%21,tt=b%28; w=vm.count(v)?vm[v]:8; for(int o=0;o<NO;o++){const char*z=ON[o]; int q=((z[0]&15)<<12)|((z[1]&63)<<6)|(z[2]&63); q-=0xAC00; if(q/588==l&&q%28==tt){op=o;break;}} }}
    ds=VF_(w,ds); int res=op==NOP?1:doOp(op,t,so); if(res==2)return false; if(op!=NOP)out.push_back({op,res?1:0}); if(res==3)return true; if(!res)ds^=4;
    int d=ds/2,s=ds%2+1; if(d==0){c+=s;if(c>mc)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,(int)cp[r].size()-1);}else if(d==1){r+=s;if(r>=H){r=0;while(r<H&&c>=(int)cp[r].size())r++; if(r>=H)return false;}}else{r-=s;if(r<0){r=H-1;while(r>=0&&c>=(int)cp[r].size())r--; if(r<0)return false;}}
  } return false; }
static int H_,mc_; static int L_[32]; static int base_[32]; static int nc;
static int opc[64]; static int mk[64]; static u64 nodes=0,maxNodes=~0ull; static u64 placed=0; static int U_; static u64 sols=0; static bool stopFirst=true; static bool abortF=false;
static inline void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=H_-1;/*unreachable*/}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
static unsigned char EX[12][8];
static bool dfs(int ti,int k,int r,int c,int ds,int nr){
  while(true){
    if(c>=L_[r]){ if(++nr>120)return false; mv(r,c,ds); continue; }
    int id=base_[r]+c;
    if(opc[id]<0){
      if(++nodes>maxNodes){abortF=true;return false;}
      int o=TR[ti][k].first; int m=__builtin_popcountll(needAll&~placed); bool isNew=!(placed>>o&1);
      // op cell
      if(U_-1>=m-(isNew?1:0)){ opc[id]=o; u64 sp=placed; placed|=1ull<<o; U_--; mk[id]=o==HLT?1:0xFFF; if(dfs(ti,k,r,c,ds,nr)&&stopFirst)return true; U_++; placed=sp; opc[id]=-1; if(abortF)return false; }
      if(U_-1>=m){ opc[id]=NOP; U_--; mk[id]=0xFFF; if(dfs(ti,k,r,c,ds,nr)&&stopFirst)return true; U_++; opc[id]=-1; }
      return false;
    }
    int f=1; bool nop=opc[id]==NOP;
    if(nop){ if(++nr>120)return false; }
    else { if(opc[id]!=TR[ti][k].first)return false;
      if(opc[id]==HLT){ if(ti+1==(int)TR.size()){ sols++; return true; } ti++;k=0;r=c=0;ds=2;nr=0; continue; }
      f=TR[ti][k].second; nr=0; }
    // group vowels
    int M=mk[id]; int g[8]={0}; int ng=0,last=0; for(int x=M;x;x&=x-1){int w=__builtin_ctz(x); int e=EX[w][ds]; if(!f)e^=4; if(!g[e]){ng++;last=e;} g[e]|=1<<w;}
    if(ng==1){ ds=last; mv(r,c,ds); if(!nop)k++; continue; }
    for(int e=0;e<8;e++)if(g[e]){ mk[id]=g[e]; int r2=r,c2=c; mv(r2,c2,e); if(dfs(ti,nop?k:k+1,r2,c2,e,nr)&&stopFirst)return true; if(abortF)return false; }
    mk[id]=M; return false;
  } }
static string show(){ string r; for(int y=0;y<H_;y++){ if(y)r+="\n"; for(int x=0;x<L_[y];x++){int id=base_[y]+x; if(opc[id]<0)r+="?"; else r+=enc(opc[id],__builtin_ctz(mk[id])); } } return r; }
int main(int ac,char**av){ // tracefit ref.aheui maxNodes stopFirst inputs("3,1,2;1,2") shapes...
  for(int w=0;w<12;w++)for(int d=0;d<8;d++)EX[w][d]=VF_(w,d);
  ifstream f(av[1]); string txt((istreambuf_iterator<char>(f)),{}); while(txt.size()&&txt.back()=='\n')txt.pop_back(); maxNodes=atoll(av[2]); if(!maxNodes)maxNodes=~0ull; stopFirst=atoi(av[3]);
  { stringstream ss(av[4]); string a; while(getline(ss,a,';')){ vector<int> t; stringstream s2(a); string b; while(getline(s2,b,','))t.push_back(stoi(b)); vector<pair<int,int>> tr; if(!traceOf(txt,t,tr)){fprintf(stderr,"reference fails\n");return 1;} TR.push_back(tr); } }
  size_t tot=0; for(auto&t:TR){tot+=t.size(); for(auto&x:t)needAll|=1ull<<x.first;} fprintf(stderr,"traces %zu steps %zu distinct ops %d\n",TR.size(),tot,__builtin_popcountll(needAll));
  u64 totalN=0; for(int a=5;a<ac;a++){ vector<int> R; stringstream s2(av[a]); string b; while(getline(s2,b,','))R.push_back(stoi(b)); H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;nc+=R[i];mc_=max(mc_,R[i]);} for(int i=0;i<nc;i++)opc[i]=-1; U_=nc; placed=0; nodes=0; sols=0; abortF=false; auto t0=chrono::steady_clock::now(); bool ok=dfs(0,0,0,0,2,0); double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count(); printf("%s cells %d nodes %llu sols %llu %s %.2fs\n",av[a],nc,nodes,sols,abortF?"ABORT":"done",el); if(ok&&stopFirst)printf("%s\n",show().c_str()); fflush(stdout); totalN+=nodes; }
  printf("total nodes %llu\n",totalN); }
