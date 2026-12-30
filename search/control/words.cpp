// proof-friendly search: X[v][x] = candidate shapes of the line through x on axis v; start normalised to axis 0, direction +
#include <bits/stdc++.h>
using namespace std; enum{B,R,A,D,S}; const char*NM="BRADS"; const int NJ=12800; typedef bitset<NJ> BS;
struct J{ vector<int> o; int par,pf,pb; };
static vector<J> js; static BS T[2][2][5][5], has_[5], no_[5], all_;
static int nxt(const J&j,int s,int d,int x){ int k=j.o.size(),i=find(j.o.begin(),j.o.end(),x)-j.o.begin(); if(i==k)return -1; if(s==0) return j.o[(i+(d?1:k-1))%k];
  int pi=j.par>>i&1; if(d){ for(int q=i+1;q<k;q++) if((j.par>>q&1)==pi) return j.o[q]; for(int q=0;q<k;q++) if((j.par>>q&1)==j.pf) return j.o[q]; } else { for(int q=i-1;q>=0;q--) if((j.par>>q&1)==pi) return j.o[q]; for(int q=k-1;q>=0;q--) if((j.par>>q&1)==j.pb) return j.o[q]; } return -1; }
struct St{ BS X[2][5]; signed char f[5]; signed char b[2][5]; }; // f: -1 unknown, 0 slide, 1+(v+2s+4d) firm
static long nodes=0,empt=0,inf_=0,tb=0; static map<string,long> words; static set<string> ok; static long miss=0; static long depthc[64]; static size_t maxd=0;
struct V{ int key,len; bool uf; };
static void go(const St&s,int c,int v,int sp,int d,int len,int rd,string&w,vector<V>&vis);
static void mv(const St&s,int c,int v,int sp,int d,int len,int rd,string&w,vector<V>&vis){
  for(int y=0;y<5;y++){ BS X=s.X[v][c]&T[sp][d][c][y]&s.X[v][y]; if(X.none()) continue; St u=s; u.X[v][c]=u.X[v][y]=X;
    if(y!=c){ u.X[!v][c]&=no_[y]; u.X[!v][y]&=no_[c]; if(u.X[!v][c].none()||u.X[!v][y].none()) continue; } go(u,y,v,sp,d,len,rd,w,vis); } }
static void ex(const St&s,int c,int v,int sp,int d,int len,int rd,string&w,vector<V>&vis){ // type known
  int key=s.f[c]>0?c*16+15:c*16+v+2*sp+4*d;
  for(int i=(int)vis.size()-1;i>=0;i--) if(vis[i].key==key&&vis[i].len<=len){ bool uf=false; for(size_t j=i;j<vis.size();j++) uf|=vis[j].uf; if(vis[i].len==len||!uf){
      string l; bool a=false,b=false; for(size_t j=i;j<w.size();j++){ if(w[j]!='S') l+=w[j]; a|=w[j]=='A'; b|=w[j]=='B'; } if(!a||!b){ inf_++; return; } string p; for(int j=0;j<i;j++) if(w[j]!='S')p+=w[j]; bool u2=uf; 
      while(!p.empty()&&!u2&&p.back()==l.back()){ l=l.substr(l.size()-1)+l.substr(0,l.size()-1); p.pop_back(); } tb++; words[p+"|"+l]++; return; } }
  int nd=c==A?2:(c==B||c==D)?1:0; bool fwd=len>=nd; vis.push_back({key,len,!fwd}); w+=NM[c]; maxd=max(maxd,vis.size());
  if(fwd) len+= c==R||c==D?1:c==S?0:-1; if(c==R) rd++;
  if(len==0){ empt++; } else { int e=fwd?0:1;
  if(s.f[c]>0){ int t=s.f[c]-1; mv(s,c,t&1,t>>1&1,(t>>2&1)^e,len,rd,w,vis); } else mv(s,c,v,sp,d^s.b[v][c]^e,len,rd,w,vis); }
  vis.pop_back(); w.pop_back(); }
static void go(const St&s,int c,int v,int sp,int d,int len,int rd,string&w,vector<V>&vis){ nodes++;
  if(s.f[c]>0||(s.f[c]==0&&s.b[v][c]>=0)){ ex(s,c,v,sp,d,len,rd,w,vis); return; }
  for(int b=0;b<2;b++){ St u=s; u.f[c]=0; u.b[v][c]=b; ex(u,c,v,sp,d,len,rd,w,vis); }
  if(s.f[c]<0) for(int t=0;t<8;t++){ St u=s; u.f[c]=1+t; ex(u,c,v,sp,d,len,rd,w,vis); } }
int main(int ac,char**av){ int part=atoi(av[1]);
  for(int m=1;m<32;m++){ vector<int> c; for(int i=0;i<5;i++)if(m>>i&1)c.push_back(i); int k=c.size(); do for(int p=0;p<1<<(k-1);p++) for(int f=0;f<4;f++) js.push_back({c,p<<1,f&1,f>>1}); while(next_permutation(c.begin(),c.end())); }
  for(size_t i=0;i<js.size();i++){ all_[i]=1; for(int x=0;x<5;x++) no_[x][i]=1; for(int x:js[i].o){ no_[x][i]=0; has_[x][i]=1; for(int s=0;s<2;s++)for(int d=0;d<2;d++){ int y=nxt(js[i],s,d,x); if(y>=0) T[s][d][x][y][i]=1; } } }
  St s; for(int v=0;v<2;v++)for(int x=0;x<5;x++){ s.X[v][x]=has_[x]; s.b[v][x]=-1; } for(int x=0;x<5;x++) s.f[x]=-1;
  string w; vector<V> vis; int sp=part&1; { St u=s; if(part&2){ u.f[R]=1+2*sp+4; ex(u,R,0,sp,1,0,0,w,vis); } else for(int b=0;b<2;b++){ u=s; u.f[R]=0; u.b[0][R]=b; ex(u,R,0,sp,1,0,0,w,vis); } }
  printf("part %d shapes %zu nodes %ld empty %ld inf %ld table %ld words %zu depth %zu\n",part,js.size(),nodes,empt,inf_,tb,words.size(),maxd); ofstream o("k3_"+to_string(part)+".txt"); for(auto&p:words) o<<p.first<<"\n"; }
