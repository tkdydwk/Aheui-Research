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
typedef unsigned long long u64; struct QV{ vector<u64> z; size_t h=0; QV(){} template<class I> QV(I a,I b):z(a,b){} bool empty()const{return h==z.size();} size_t size()const{return z.size()-h;} u64 operator[](size_t i)const{return z[h+i];} void push_back(u64 x){z.push_back(x);} auto begin()const{return z.begin()+h;} auto end()const{return z.end();} void pop(){h++;} void dup(){ if(h) {z[h-1]=z[h];h--;} else z.insert(z.begin(),z[0]); } bool operator==(const QV&o)const{return size()==o.size()&&equal(begin(),end(),o.begin());} };
static vector<pair<string,string>> prs; // input pairs, text from index 0 ("9\n...")
static int R0=1; static map<string,long> st2; static map<string,map<string,long>> ex2; static long n2=0;
struct Tr{ int key; bool f; int to; }; 
struct M2{ vector<QV> a,b; int rd; }; // per pair queues, common reads
struct H{ int key; bool f; int len; QV q; int rd; bool uf; };
static vector<H> h2; static string w2; static string cur;
static map<int,int> E2; // known transitions key*2+f -> key (plus from mode-1)
static bool opstep(int c,QV&q,const string&y,int&rd,bool&f){ f=true; switch(c){ case B: if(q.empty())f=false; else { if(q[0]==0)f=false; q.pop(); } break; case R: q.push_back(rd<(int)y.size()?(u64)(unsigned char)y[rd]:~0ULL); rd++; break; case A: if(q.size()<2)f=false; else { u64 e=q[0]+q[1]; q.pop();q.pop(); q.push_back(e);} break; case D: if(q.empty())f=false; else q.dup(); break; } return true; }
static bool headbad(const QV&q){ return !q.empty()&&(q[0]==45||q[0]==49); }
static string autorun(int key,M2 m,int fuel){ // follow known transitions
  static bool dead[64]; int P=m.a.size(); vector<bool> al(P,true); for(int t=0;t<fuel;t++){ bool f0=false; bool first=true; int rd0=m.rd; 
    for(int i=0;i<P;i++) if(al[i]){ int r1=m.rd,r2=m.rd; bool f1,f2; opstep(key/16,m.a[i],prs[i].first,r1,f1); opstep(key/16,m.b[i],prs[i].second,r2,f2); if(first){f0=f1;first=false;} if(f1!=f0||f2!=f0) al[i]=false; rd0=r1; }
    m.rd=rd0; bool any=false; for(int i=0;i<P;i++) any|=al[i]; if(!any) return "diverge"; for(int i=0;i<P;i++) if(al[i]&&m.a[i]==m.b[i]&&prs[i].first.substr(0,m.rd)!=prs[i].second.substr(0,m.rd)) return "lost";
    auto it=E2.find(key*2+f0); if(it==E2.end()) return "unknown"; key=it->second; if(m.a[0].size()>300) return "bigq"; } return "fuel"; }
static void m2ex(const St&s,int c,int v,int sp,int d,M2 m);
static void m2mv(const St&s,int c,int v,int sp,int d,const M2&m,int key,bool f){
  for(int y=0;y<5;y++){ BS X=s.X[v][c]&T[sp][d][c][y]&s.X[v][y]; if(X.none()) continue; St u=s; u.X[v][c]=u.X[v][y]=X;
    if(y!=c){ u.X[!v][c]&=no_[y]; u.X[!v][y]&=no_[c]; if(u.X[!v][c].none()||u.X[!v][y].none()) continue; }
    auto rec=[&](St&q){ int k2=q.f[y]>0?y*16+15:y*16+v+2*sp+4*d; bool had=E2.count(key*2+f); if(!had) E2[key*2+f]=k2; m2ex(q,y,v,sp,d,m); if(!had) E2.erase(key*2+f); };
    if(u.f[y]>0||(u.f[y]==0&&u.b[v][y]>=0)) rec(u); else { for(int b=0;b<2;b++){ St q=u; q.f[y]=0; q.b[v][y]=b; rec(q);} if(u.f[y]<0) for(int t=0;t<8;t++){ St q=u; q.f[y]=1+t; rec(q);} } } }
static void fin(const string&k){ st2[k]++; ex2[k][cur+" "+w2]++; }
static void m2ex(const St&s,int c,int v,int sp,int d,M2 m){ n2++; int key=s.f[c]>0?c*16+15:c*16+v+2*sp+4*d;
  if(m.a[0].empty()){ bool dg=m.rd>2; fin(dg?"empty digit":"empty const"); return; }
  bool rep=false; for(int i=(int)h2.size()-1;i>=0;i--) if(h2[i].key==key){ rep=true; if(h2[i].rd==m.rd&&h2[i].q==m.a[0]){ fin("exact"); return; }
     string l=w2.substr(i); bool bb=l.find('B')!=string::npos,uf=false; for(size_t j=i;j<h2.size();j++)uf|=h2[j].uf; if(!bb&&((int)m.a[0].size()==h2[i].len||(!uf&&(int)m.a[0].size()>h2[i].len))){ fin("noB"); return; }
     // local rule: replay l on prefix F of old queue
     for(int fl=1;fl<=(int)h2[i].q.size()&&fl<=4;fl++){ QV F(h2[i].q.begin(),h2[i].q.begin()+fl); bool ok=true; for(char ch:l){ int cc=strchr(NM,ch)-NM; if(cc==R||cc==S) continue; if(cc==B){ if(F.empty()){ok=false;break;} F.pop(); } else if(cc==D){ if(F.empty()){ok=false;break;} F.dup(); } else { if(F.size()<2){ok=false;break;} F.pop();F.pop(); } }
        if(ok&&(int)F.size()>=fl&&equal(F.begin(),F.begin()+fl,h2[i].q.begin())){ fin("local"); return; } } }
  if(rep){ string mk=cur+" "; for(char ch:w2) if(ch!='S') mk+=ch; static map<string,string> am; auto ai=am.find(mk); if(ai==am.end()) ai=am.emplace(mk,autorun(key,m,9000)).first; string r=ai->second; if(r!="unknown"){ fin("auto "+r); if(r=="lost") return; } }
  if(h2.size()>(R0?500:900)){ fin("LONG"); return; }
  int len=m.a[0].size(); bool f0=false; bool uf=false; H h{key,true,len,m.a[0],m.rd,false}; int rd=m.rd; int P=m.a.size();
  for(int i=0;i<P;i++){ int r1=rd,r2=rd; bool f1,f2; opstep(c,m.a[i],prs[i].first,r1,f1); opstep(c,m.b[i],prs[i].second,r2,f2); if(i==0)f0=f1; if(f1!=f0||f2!=f0){ st2["DIVERGE"]++; } if(headbad(m.a[i])) st2["HEADBAD"]++; m.rd=r1; }
  int nd=c==A?2:(c==B||c==D)?1:0; h.uf=len<nd; h.f=f0; h2.push_back(h); w2+=NM[c]; int e=f0?0:1;
  if(s.f[c]>0){ int t=s.f[c]-1; m2mv(s,c,t&1,t>>1&1,(t>>2&1)^e,m,key,f0); } else m2mv(s,c,v,sp,d^s.b[v][c]^e,m,key,f0);
  h2.pop_back(); w2.pop_back(); }
struct Mem{ int kind; long t; M2 m; }; static map<string,Mem> memo;
static void enter2(const St&s,const vector<V>&vis,int i,const string&u,const string&vv){ // u v without S; find first zero pop on pair 0
  M2 m; long t=0; auto it=memo.find(u+"|"+vv); if(it==memo.end()){ Mem X; X.kind=0; int P=prs.size(); X.m.a.resize(P); X.m.b.resize(P); int rd=R0;
   for(int k=0;k<P&&X.kind==0;k++){ int r=R0; QV q; for(t=0;t<1500;t++){ char ch=t<(long)u.size()?u[t]:vv[(t-u.size())%vv.size()]; int cc=strchr(NM,ch)-NM; bool z=cc==B&&!q.empty()&&q[0]==0; bool f; opstep(cc,q,prs[k].first,r,f); if(z)break; if(q.size()>200){ X.kind=1; break; } } if(t==1500) X.kind=2; X.m.a[k]=X.m.b[k]=q; rd=r; }
   X.m.rd=rd; X.t=t; if(X.kind==0) for(size_t zi=0;zi<X.m.a[0].size();zi++) if(X.m.a[0][zi]) X.kind=3; it=memo.emplace(u+"|"+vv,X).first; }
  if(it->second.kind){ static const char*nm[]={"","growing const","never zero","NOTZERO"}; st2[nm[it->second.kind]]++; return; } m=it->second.m; t=it->second.t;
  // position: t-th op of u v^w without S; map onto visit index
  vector<int> ops; for(size_t j=0;j<vis.size();j++) if(vis[j].key/16!=S) ops.push_back(j); int a=0; for(int j=0;j<i;j++) if(vis[j].key/16!=S)a++; int L=ops.size()-a; int ix=t<(long)ops.size()?t:a+(t-a)%L; int kk=vis[ops[ix]].key; 
  h2.clear(); w2=""; cur=u+"|"+vv; E2.clear(); for(size_t j=0;j+1<vis.size();j++) E2[vis[j].key*2+(vis[j].uf?0:1)]=vis[j+1].key; E2[vis.back().key*2+(vis.back().uf?0:1)]=vis[i].key;
  int f=s.f[B]; if(kk/16!=B){ st2["PHASE?"]++; return; } if(f>0){ int tt=f-1; m2mv(s,B,tt&1,tt>>1&1,(tt>>2&1)^1,m,kk,false);} else { int x=kk&15; m2mv(s,B,x&1,x>>1&1,(x>>2&1)^s.b[x&1][B]^1,m,kk,false);} }

static void go(const St&s,int c,int v,int sp,int d,int len,int rd,string&w,vector<V>&vis);
static void mv(const St&s,int c,int v,int sp,int d,int len,int rd,string&w,vector<V>&vis){
  for(int y=0;y<5;y++){ BS X=s.X[v][c]&T[sp][d][c][y]&s.X[v][y]; if(X.none()) continue; St u=s; u.X[v][c]=u.X[v][y]=X;
    if(y!=c){ u.X[!v][c]&=no_[y]; u.X[!v][y]&=no_[c]; if(u.X[!v][c].none()||u.X[!v][y].none()) continue; } go(u,y,v,sp,d,len,rd,w,vis); } }
static void ex(const St&s,int c,int v,int sp,int d,int len,int rd,string&w,vector<V>&vis){ // type known
  int key=s.f[c]>0?c*16+15:c*16+v+2*sp+4*d;
  for(int i=(int)vis.size()-1;i>=0;i--) if(vis[i].key==key&&vis[i].len<=len){ bool uf=false; for(size_t j=i;j<vis.size();j++) uf|=vis[j].uf; if(vis[i].len==len||!uf){
      string l; bool a=false,b=false; for(size_t j=i;j<w.size();j++){ if(w[j]!='S') l+=w[j]; a|=w[j]=='A'&&!vis[j].uf; b|=w[j]=='B'&&!vis[j].uf; } if(!a||!b){ inf_++; return; } string p; for(int j=0;j<i;j++) if(w[j]!='S')p+=w[j]; bool u2=uf; if(l.find('R')==string::npos){ int rr=count(p.begin(),p.end(),'R'); if(rr<=2-R0) enter2(s,vis,i,p,l); } 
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
  R0=atoi(av[2]); { string rest="\n753\n975\n597\n359\n-1000\n"; auto mk=[&](string n){ return "9\n"+n+rest; }; 
   prs.push_back({mk("953"),mk("153")}); prs.push_back({mk("595"),mk("515")}); prs.push_back({mk("559"),mk("551")}); 
   for(int d1:{2,4,-2,-4}) for(int d2:{2,4,-2,-4}){ string a="555",b="555"; b[0]+=d1; b[1]+=d2; if(b.find('1')!=string::npos){ } prs.push_back({mk(a),mk(b)}); b="555"; b[1]+=d1; b[2]+=d2; prs.push_back({mk(a),mk(b)}); b="555"; b[0]+=d1; b[2]+=d2; prs.push_back({mk(a),mk(b)}); } }
  string w; vector<V> vis; int sp=part&1; { St u=s; if(part&2){ u.f[R]=1+2*sp+4; ex(u,R,0,sp,1,0,0,w,vis); } else for(int b=0;b<2;b++){ u=s; u.f[R]=0; u.b[0][R]=b; ex(u,R,0,sp,1,0,0,w,vis); } }
  printf("n2 %ld ",n2); { ofstream q("p2_"+to_string(part)+"_"+av[2]+".txt"); for(auto&p:st2) q<<p.second<<" "<<p.first<<"\n"; ofstream r("p2w_"+to_string(part)+"_"+av[2]+".txt"); for(auto&a:ex2)for(auto&b:a.second) r<<a.first<<"|"<<b.first.substr(0,260)<<"|"<<b.second<<"\n"; } printf("part %d shapes %zu nodes %ld empty %ld inf %ld table %ld words %zu depth %zu\n",part,js.size(),nodes,empt,inf_,tb,words.size(),maxd); ofstream o("k3_"+to_string(part)+".txt"); for(auto&p:words) o<<p.first<<"\n"; }
