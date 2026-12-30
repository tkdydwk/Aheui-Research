// 7 cells: B R A D S P H. enumerate nz-cycles through B (long queue), then close under zero edges.
#include <bits/stdc++.h>
using namespace std;
typedef signed char i8;
enum{B,R,A,D,S,P,H}; const char*NM="BRADSPH";
struct W{ i8 ty[7]; i8 N[2][2][2][7]; };
struct St{ i8 c,v,s,d; bool operator==(const St&o)const{return c==o.c&&v==o.v&&s==o.s&&d==o.d;} };
static bool sane(const W&w){ // two cells never share both lines
  int lab[2][7];
  for(int v=0;v<2;v++){ for(int i=0;i<7;i++)lab[v][i]=i;
    for(int s=0;s<2;s++)for(int d=0;d<2;d++)for(int x=0;x<7;x++){int y=w.N[v][s][d][x]; if(y>=0&&y<7&&lab[v][x]!=lab[v][y]){int a=lab[v][x],b=lab[v][y]; for(int i=0;i<7;i++)if(lab[v][i]==a)lab[v][i]=b;}}}
  for(int x=0;x<7;x++)for(int y=x+1;y<7;y++) if(lab[0][x]==lab[0][y]&&lab[1][x]==lab[1][y]) return false;
  return true; }
// exact: is the partial next-function on axis v realisable by orders+parities+wraps of lines?
static bool compOK(const i8 N[2][2][7],const vector<int>&c){ int k=c.size(); vector<int> p(c); sort(p.begin(),p.end());
  do{ // speed 1 check
    int pos[7]; for(int i=0;i<k;i++)pos[p[i]]=i; bool ok=true;
    for(int i=0;i<k&&ok;i++){ int x=p[i]; if(N[0][0][x]>=0&&N[0][0][x]!=p[(i+1)%k])ok=false; if(N[0][1][x]>=0&&N[0][1][x]!=p[(i+k-1)%k])ok=false; }
    if(!ok) continue; bool any=false; for(int x:c) if(N[1][0][x]>=0||N[1][1][x]>=0) any=true; if(!any) return true;
    for(int par=0;par<1<<k;par++) for(int pf=0;pf<2;pf++){ bool g=true; for(int i=0;i<k&&g;i++){ int y=N[1][0][p[i]]; if(y<0)continue; int t=-1; for(int j=i+1;j<k;j++) if((par>>j&1)==(par>>i&1)){t=p[j];break;} if(t<0) for(int j=0;j<k;j++) if((par>>j&1)==pf){t=p[j];break;} if(t!=y)g=false; }
      if(!g) continue; for(int pb=0;pb<2;pb++){ bool q=true; for(int i=0;i<k&&q;i++){ int y=N[1][1][p[i]]; if(y<0)continue; int t=-1; for(int j=i-1;j>=0;j--) if((par>>j&1)==(par>>i&1)){t=p[j];break;} if(t<0) for(int j=k-1;j>=0;j--) if((par>>j&1)==pb){t=p[j];break;} if(t!=y)q=false; } if(q) return true; } }
  }while(next_permutation(p.begin(),p.end())); return false; }
static unordered_map<string,bool> memo;
static bool exact(const W&w,int v){ string key((const char*)w.N[v],28); auto it=memo.find(key); if(it!=memo.end()) return it->second;
  int lab[7]; for(int i=0;i<7;i++)lab[i]=i; for(int s=0;s<2;s++)for(int d=0;d<2;d++)for(int x=0;x<7;x++){int y=w.N[v][s][d][x]; if(y>=0&&lab[x]!=lab[y]){int a=lab[x],b=lab[y]; for(int i=0;i<7;i++)if(lab[i]==a)lab[i]=b;}}
  // cells sharing a line for speed 1 cyc must close; components are merged only by links, so extra cells may be added freely: allow a component to be a subset of a line by also trying unions
  bool r=true; for(int l=0;l<7&&r;l++){ vector<int> c; for(int i=0;i<7;i++)if(lab[i]==l)c.push_back(i); if(c.size()>1||(c.size()==1)){ if(c.empty())continue; if(!compOK(w.N[v],c)) r=false; } }
  if(memo.size()>4000000) memo.clear(); return memo[key]=r; }
static bool setN(W&w,int v,int s,int d,int x,int y){
  i8&n=w.N[v][s][d][x]; if(n>=0) return n==y; n=y;
  if(s==0){ i8&m=w.N[v][0][!d][y]; if(m>=0&&m!=x) return false; m=x; 
    // cyclic order: a proper sub-cycle must be the whole line - nothing to check cheaply
  }
  return sane(w)&&exact(w,v); }
struct Seg{ string w; int kind; St to; int lg,lp; string lw; }; // kind 0 ->B state, 1 halt, 2 loop without B
// walk from state st (just executed op with fwd) until B; calls k(W,Seg)
typedef function<void(const W&,const Seg&)> K;
static long nodes=0;
static bool banP,banH;
static void leave(W w,St st,bool fwd,string word,vector<pair<St,int>> vis,const K&k);
static void arrive(const W&w,St st,string word,vector<pair<St,int>> vis,const K&k){
  nodes++;
  if(st.c==H){ if(banH)return; k(w,Seg{word,1,st,0,0,""}); return; }
  if(st.c==P&&banP) return;
  if(w.ty[st.c]<0){ for(int t=0;t<12;t++){ W u=w; u.ty[st.c]=t; arrive(u,st,word,vis,k);} return; }
  if(w.ty[st.c]<8){ st.v=st.s=st.d=0; }
  if(st.c==B){ k(w,Seg{word,0,st,0,0,""}); return; }
  for(auto&p:vis) if(p.first==st){ string l=word.substr(p.second); int g=0,q=0; for(char c:l){ g+=(c=='R'||c=='D')-(c=='A'||c=='P'); q+=c=='P'; } k(w,Seg{word,2,st,g,q,l}); return; }
  vis.push_back({st,(int)word.size()}); if(st.c!=S) word+=NM[st.c];
  leave(w,st,true,word,vis,k); }
static void leave(W w,St st,bool fwd,string word,vector<pair<St,int>> vis,const K&k){
  int t=w.ty[st.c],v,s,d; if(t<8){ v=t&1; s=t>>1&1; d=(t>>2&1)^!fwd; } else { v=st.v; s=st.s; d=st.d^(t>>v&1)^!fwd; }
  int n=w.N[v][s][d][st.c];
  for(int y=n>=0?n:0;y<(n>=0?n+1:7);y++){ W u=w; if(n<0&&!setN(u,v,s,d,st.c,y)) continue; arrive(u,St{(i8)y,(i8)v,(i8)s,(i8)d},word,vis,k); } }
struct Cyc{ W w; vector<St> bs; vector<string> ws; };
static string canon(const string&w){ string m=w; for(size_t i=1;i<w.size();i++){ string q=w.substr(i)+w.substr(0,i); if(q<m)m=q;} return m; }
// steady state items of the cyclic word: (type,u): 'S' solo or 'P' pair
static string items(const string&w,bool&s,bool&bad){ int h=1; for(int k=0;k<200;k++) for(char c:w){ if(c=='D')h++; else if(c=='B')h=max(1,h-1); else if(c=='A')h=h<=3?1:h-2; if(h>1000) return "GROW"; }
  string r; int u=0; s=true;bad=false; vector<string> it; bool started=false; 
  for(int k=0;k<2;k++) for(char c:w){ if(c=='D')h++; else if(c=='B'){ if(h==1){ if(started) it.push_back("s"+to_string(u)); started=true; u=0; } else h--; }
     else if(c=='A'){ if(h==1){ if(started) it.push_back("p"+to_string(u)); started=true; u=0; } else { u++; h-=2; if(h==0){ if(started) it.push_back("s"+to_string(u)); started=true; u=0; h=1; } } } }
  // use one period: count items per word
  int f=0; for(char c:w) f+=(c=='B')+2*(c=='A')-(c=='D'); int used=0; for(size_t i=0;i<it.size()&&used<f;i++){ used+=it[i][0]=='p'?2:1; r+=it[i]; if(it[i][0]=='p')s=false; if(it[i][1]=='0')bad=true; }
  return r; }
static void cyc(W w,St st,St st0,vector<St> bs,vector<string> ws,const function<void(Cyc&)>&f){
  bs.push_back(st);
  leave(w,st,true,"B",{},[&](const W&u,const Seg&g){ if(g.kind) return; auto w2=ws; w2.push_back(g.w); if(g.to==st0){ Cyc c{u,bs,w2}; f(c); return; } for(auto&b:bs) if(b==g.to) return; cyc(u,g.to,st0,bs,w2,f); }); }
int main(int ac,char**av){ banP=banH=true; map<string,long> words; map<string,string> cls; long tot=0;
  int part=ac>1?atoi(av[1]):-1; for(int t=0;t<12;t++) for(int s=0;s<2;s++){ if(part>=0&&(t*2+s)%4!=part) continue; if(t<8&&!(t==0&&s==0)&&!(t==2&&s==0)) continue; W w; memset(&w,-1,sizeof w); w.ty[B]=t; St st{B,0,(i8)(t<8?0:s),0};
    if(t>=8) st.s=s;
    cyc(w,st,st,{},{},[&](Cyc&c){ string l; for(auto&x:c.ws)l+=x; int b=0,r=0,a=0,d=0; for(char x:l){b+=x=='B';r+=x=='R';a+=x=='A';d+=x=='D';}
      if(r&&a&&r+d-a-b>=1&&d<=2*a+b-1){ tot++; words[canon(l)]++; } }); }
  map<string,int> cc; ofstream o("words"+to_string(part)+".txt"); for(auto&p:words){ bool s,bad; string it=items(p.first,s,bad); string k=bad?"bad":s?"S":"pair"; cc[k]++; o<<p.first<<" "<<p.second<<" "<<k<<" "<<it<<"\n"; }
  printf("nodes %ld cyc %ld words %zu\n",nodes,tot,words.size()); for(auto&p:cc)printf("%s %d\n",p.first.c_str(),p.second); }
