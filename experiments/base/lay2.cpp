// exhaustive no-sharing layout: lay2 cfg shapes(file or list a,b,c;...) [maxsol] ; exact cover: cells == nodes
#include "vm.h"
int n; Pg G; vector<u32> Af,Ar; u32 As; bool useF[64],useR[64]; 
Shape S; u32 N1[32]; long nodes; int nsol; long lim; 
struct Sr{u32 dom[32];};
static inline int pc32(u32 x){return __builtin_popcount(x);}
vector<string> found; set<string> uniq;
bool propagate(Sr&s){ int P=S.P; bool ch=true; while(ch){ ch=false;
  // placed / hidden singles
  u32 placedCells=0; for(int v=0;v<n;v++){ if(!s.dom[v])return false; if(!(s.dom[v]&(s.dom[v]-1))){ if(placedCells&s.dom[v])return false; placedCells|=s.dom[v]; } }
  for(int v=0;v<n;v++)if(s.dom[v]&(s.dom[v]-1)){u32 d=s.dom[v]&~placedCells; if(d!=s.dom[v]){s.dom[v]=d;ch=true; if(!d)return false;}}
  u32 once=0,twice=0; for(int v=0;v<n;v++){twice|=once&s.dom[v];once|=s.dom[v];} if(once!=(P==32?~0u:(1u<<P)-1))return false; u32 single=once&~twice; if(single)for(int v=0;v<n;v++){u32 x=s.dom[v]&single; if(x&&(s.dom[v]!=x)){ if(x&(x-1))return false; s.dom[v]=x;ch=true;}}
  for(int u=0;u<n;u++){ bool f=useF[u],r=useR[u]; if(!f&&!r)continue; u32 UA=0,UB=0; if(f)for(u32 m=Af[u];m;m&=m-1)UA|=s.dom[__builtin_ctz(m)]; if(r)for(u32 m=Ar[u];m;m&=m-1)UB|=s.dom[__builtin_ctz(m)]; u32 nd=0,tf=0,tr=0; bool single=!(s.dom[u]&(s.dom[u]-1));
   for(u32 m=s.dom[u];m;m&=m-1){int p=__builtin_ctz(m); bool any=false; for(int ds=0;ds<8;ds++){int a=S.T[p][ds],b=S.T[p][ds^4]; if(f&&!(UA>>a&1))continue; if(r&&!(UB>>b&1))continue; if(f&&r&&a==b&&!(Af[u]&Ar[u]))continue; any=true; tf|=1u<<a; tr|=1u<<b;} if(any)nd|=1u<<p;}
   if(!nd)return false; if(nd!=s.dom[u]){s.dom[u]=nd;ch=true;}
   if(f){ u32 A=Af[u]; if(!(A&(A-1))){int v=__builtin_ctz(A); u32 d=s.dom[v]&tf; if(d!=s.dom[v]){s.dom[v]=d;ch=true;if(!d)return false;}} else { int c=0,l=-1; for(u32 m=A;m;m&=m-1){int v=__builtin_ctz(m); if(s.dom[v]&tf){c++;l=v;}} if(!c)return false; if(c==1){u32 d=s.dom[l]&tf; if(d!=s.dom[l]){s.dom[l]=d;ch=true;}} } }
   if(r){ u32 A=Ar[u]; if(!(A&(A-1))){int v=__builtin_ctz(A); u32 d=s.dom[v]&tr; if(d!=s.dom[v]){s.dom[v]=d;ch=true;if(!d)return false;}} else { int c=0,l=-1; for(u32 m=A;m;m&=m-1){int v=__builtin_ctz(m); if(s.dom[v]&tr){c++;l=v;}} if(!c)return false; if(c==1){u32 d=s.dom[l]&tr; if(d!=s.dom[l]){s.dom[l]=d;ch=true;}} } }
  } }
 return true; }
void emit(const Sr&s){ // all placed; enumerates vowels combos
 int pos[32],at[32]; for(int v=0;v<n;v++){pos[v]=__builtin_ctz(s.dom[v]);at[pos[v]]=v;} vector<vector<int>> opt(n); for(int u=0;u<n;u++){ int p=pos[u]; for(int ds=0;ds<8;ds++){ if(useF[u]&&!(Af[u]>>at[S.T[p][ds]]&1))continue; if(useR[u]&&!(Ar[u]>>at[S.T[p][ds^4]]&1))continue; opt[u].push_back(ds); if(!useF[u]&&!useR[u])break; } if(opt[u].empty())return; }
 // try combos (distinct targets only)
 vector<int> ix(n,0); long tried=0; while(true){ unsigned char op[64],vw[64]; for(int u=0;u<n;u++){op[pos[u]]=G.a[u].op;vw[pos[u]]=opt[u][ix[u]];} if(okGrid(S,op,vw)){ string r=renderG(S,op,vw); nsol++; if(uniq.insert(r).second){printf("%s\n\n",r.c_str());fflush(stdout);} return; } if(++tried>2000)return; int k=0; while(k<n&&++ix[k]==(int)opt[k].size())ix[k++]=0; if(k==n)return; } }
void dfs(Sr s){ if(nodes++>lim)return; if(!propagate(s))return; int bv=-1,bc=99; for(int v=0;v<n;v++){int c=pc32(s.dom[v]); if(c>1&&c<bc){bc=c;bv=v;}} if(bv<0){emit(s);return;}
 // or a cell with few candidates
 int bp=-1; for(int p=0;p<S.P;p++){int c=0; for(int v=0;v<n;v++)c+=s.dom[v]>>p&1; if(c>1&&c<bc){bc=c;bp=p;}}
 if(bp>=0){ for(int v=0;v<n;v++)if(s.dom[v]>>bp&1){Sr t=s;t.dom[v]=1u<<bp;dfs(t);} } else for(u32 m=s.dom[bv];m;m&=m-1){Sr t=s;t.dom[bv]=m&-m;dfs(t);} }
int main(int c,char**v){ stdTests(); G=loadCfg(v[1]); n=G.n; if(!okCfg(G)){puts("bad cfg");return 1;} unsigned char used[64][2]; memset(used,0,sizeof used); for(size_t i=0;i<tests.size();i++)runCfg(G,0,tests[i],sorted_[i],used);
 Af.assign(n,0);Ar.assign(n,0); As=0; for(int u=0;u<n;u++){useF[u]=used[u][0]&&G.a[u].op!=HLT;useR[u]=used[u][1]; Pg h=G; if(useF[u])for(int t=0;t<n;t++){h.a[u].f=t; if(okCfg(h))Af[u]|=1u<<t;} h=G; if(useR[u])for(int t=0;t<n;t++){h.a[u].r=t; if(okCfg(h))Ar[u]|=1u<<t;} } for(int t=0;t<n;t++)if(okCfg(G,t))As|=1u<<t;
 bool alt=getenv("NOALT")==nullptr; if(!alt)for(int u=0;u<n;u++){Af[u]=1u<<G.a[u].f;Ar[u]=1u<<G.a[u].r;}
 if(getenv("SHOW")){for(int u=0;u<n;u++){printf("%d %s F:",u,ON[G.a[u].op]);if(useF[u])for(int t=0;t<n;t++)if(Af[u]>>t&1)printf(" %d%s",t,t==G.a[u].f?"*":"");printf(" R:");if(useR[u])for(int t=0;t<n;t++)if(Ar[u]>>t&1)printf(" %d%s",t,t==G.a[u].r?"*":"");puts("");}printf("start:");for(int t=0;t<n;t++)if(As>>t&1)printf(" %d",t);puts("");}
 lim=c>3?atol(v[3]):1000000000L; int maxh=c>4?atoi(v[4]):0; stringstream ss(v[2]); string l; auto T0=chrono::steady_clock::now(); long inst=0,totn=0,tots=0,over=0; while(getline(ss,l,';')){ vector<int> R; {stringstream s2(l);string t;while(getline(s2,t,','))R.push_back(stoi(t));} int tot=0;for(int x:R)tot+=x; int h=tot-n; if(h<0||h>maxh)continue; vector<char> hole(tot,0); vector<int> ends; {int k=0;for(int x:R){k+=x;ends.push_back(k-1);}} nsol=0; long sn=0;
  function<void(int,int)> rec=[&](int from,int left){ if(!left){ // trailing holes are equivalent to a smaller shape: skip
     for(int e:ends)if(hole[e])return; if(!mkShape(S,R,hole))return; nodes=0; Sr s; for(int u=0;u<n;u++)s.dom[u]=n==32?~0u:(1u<<n)-1; for(int u=0;u<n;u++)if(!(As>>u&1))s.dom[u]&=~1u; dfs(s); inst++; sn+=nodes; if(nodes>lim)over++; return;} for(int i=from;i<tot;i++){hole[i]=1;rec(i+1,left-1);hole[i]=0;} };
  rec(1,h); totn+=sn; tots+=nsol; if(getenv("VERB")||nsol)fprintf(stderr,"%s nodes %ld sols %d t %.1f\n",l.c_str(),sn,nsol,chrono::duration<double>(chrono::steady_clock::now()-T0).count()); }
 fprintf(stderr,"instances %ld nodes %ld over %ld sols %ld time %.2f\n",inst,totn,over,tots,chrono::duration<double>(chrono::steady_clock::now()-T0).count()); }
