// symbolic "generic" run: variables always go to the nonzero side of ㅊ.
// letters: H ㅎ P 맣 R 밯 B ㅊ D ㅃ S 상 O 타 Q 마 X nop
#include <bits/stdc++.h>
using namespace std;
static const int vd[8]={0,0,2,2,3,3,1,1};
struct Lay{int n,H,W;int R[14],C[14],V[14],X[14];string L;};
struct Net{int n,N;int nx[100][2];int s0;};
bool build(const Lay&l,Net&t){int g[12][16];int len[12];int n=l.n;for(int i=0;i<l.H;i++){len[i]=0;for(int j=0;j<l.W;j++)g[i][j]=-1;}
 for(int k=0;k<n;k++){if(g[l.R[k]][l.C[k]]>=0)return false;g[l.R[k]][l.C[k]]=k;len[l.R[k]]=max(len[l.R[k]],l.C[k]+1);}
 int mc=0,H=l.H;for(int i=0;i<H;i++){len[i]=min(l.W,len[i]+l.X[i]);mc=max(mc,len[i]);}
 auto fly=[&](int x,int y,int d,int s){for(int i=0;i<200;i++){
  if(d==0)y=mc<y+s?0:y+s;else if(d==2)y=y<s?(len[x]==0?0:len[x]-1):y-s;
  else if(d==1){if(H<=x+s){int z=0;while(z<H&&!(y<len[z]))z++;x=z;}else x+=s;}
  else{if(x<s){int z=H-1;while(z>=0&&!(y<len[z]))z--;x=z<0?0:z;}else x-=s;}
  if(x>=H)return -1;int k=(y<len[x])?g[x][y]:-1;if(k>=0)return k*8+d*2+s-1;}return -1;};
 for(int k=0;k<n;k++)for(int d=0;d<4;d++)for(int s=1;s<=2;s++){int dd=d,ss=s,v=l.V[k];if(v<8){dd=vd[v];ss=1+(v&1);}else if(v==8){if(d&1)dd^=2;}else if(v==9)dd^=2;else if(v==10){if(!(d&1))dd^=2;}
  t.nx[k*8+d*2+s-1][0]=fly(l.R[k],l.C[k],dd^2,ss);t.nx[k*8+d*2+s-1][1]=fly(l.R[k],l.C[k],dd,ss);}
 t.n=n;t.N=n*8;t.s0=g[0][0]>=0?g[0][0]*8+2:fly(0,0,1,1);return t.s0>=0;}
struct Slot{int p;int s;long c;}; // p<0 const
struct Tpl{vector<int> ch;/* >=0 const, -1-p var */int nv;};
Tpl mk(int kind,int N,mt19937&r){Tpl t;t.nv=0;auto cs=[&](string s){for(char c:s)t.ch.push_back(c);};cs(to_string(N)+"\n");
 for(int i=0;i<N;i++){bool neg=kind==0?false:kind==1?true:(r()%2);int d=kind==3?1+r()%3:3;if(neg)cs("-");for(int j=0;j<d;j++){t.ch.push_back(-1-t.nv);t.nv++;}cs("\n");}return t;}
enum{LOOP,LOST,MERGE,PV,PRINT2,HALT,DEAD,SWEEP,LONG,THIN,BIG};const char*nm[]={"LOOP","LOST","MERGE","PV","PRINT2","HALT","DEAD","SWEEP","LONG","THIN","BIG"};
struct Res{long mg,mgl;int k;long steps,E;int maxex;double avgex;long qlen;};
Res run(const string&L,const Net&t,const Tpl&T,long cap){deque<Slot> q;int m=0;/*extra copies of front*/bool sel=false;size_t ip=0;int pr=0;long mg=0,mgl=0;map<string,int>* vis=nullptr;(void)vis;deque<Slot> sq;int sm=-1,sz=-1;size_t sip=0;bool ssel=false;long snext=64;long E=0;vector<unsigned short> ex(T.nv,0);int z=t.s0;long st=0;
 auto fin=[&](int k){Res r;r.k=k;r.steps=st;r.mg=mg;r.mgl=mgl;r.E=E;int mx=0;double av=0;for(auto e:ex){int b=__builtin_popcount(e);mx=max(mx,b);av+=b;}r.maxex=mx;r.avgex=T.nv?av/T.nv:0;r.qlen=q.size();return r;};
 for(;st<cap;st++){if(z<0)return fin(DEAD);if(st==cap/2)mgl=mg; if(q.size()<=400){ if(sz==z&&sm==m&&sip==ip&&ssel==sel&&sq.size()==q.size()&&equal(q.begin(),q.end(),sq.begin(),[](const Slot&a,const Slot&b){return a.p==b.p&&a.s==b.s&&a.c==b.c;}))return fin(LOOP); if(st>=snext){snext*=2;sz=z;sm=m;sip=ip;ssel=sel;sq=q;}}char c=L[z/8];int f=1;size_t cnt=q.size()+m;
  auto pop1=[&](){if(m>0){m--;return true;}Slot x=q.front();q.pop_front();return x.p<0;};
  if(c=='H')return fin(HALT);
  if(c=='R'){Slot x;if(ip<T.ch.size()){int v=T.ch[ip++];x=v>=0?Slot{-1,0,v}:Slot{-1-v,1,0};}else{x={-1,0,-1};E++;}if(sel)q.push_back(x);else{ if(m){/*stack: materialize*/while(m){m--;q.push_front(q.front());}}q.push_front(x);}}
  else if(c=='S'){if(!sel){sel=true;for(auto&x:q)if(x.p>=0)return fin(LOST);q.clear();m=0;}}
  else if(c=='X'){}
  else if(!sel){ // stack phase: simple handling with explicit copies
   auto lost=[&](Slot x){if(x.p<0)return false;for(auto&y:q)if(y.p==x.p)return false;return true;};
   if(c=='D'){if(q.empty())f=0;else q.push_front(q.front());}
   else if(c=='O'){if(q.size()<2)f=0;else{Slot a=q[0],b=q[1];q.pop_front();q.pop_front();Slot x;if(a.p>=0&&b.p>=0&&a.p!=b.p)return fin(MERGE);if(a.p==b.p&&a.p>=0){if(a.s!=b.s||lost(a))return fin(LOST);x={-1,0,b.c-a.c};}else if(a.p<0)x={b.p,b.s,b.c-a.c};else x={a.p,-a.s,b.c-a.c};q.push_front(x);}}
   else{if(q.empty())f=0;else{Slot a=q[0];q.pop_front();if(lost(a))return fin(LOST);if(c=='B')f=a.p>=0?1:a.c!=0;if(c=='P'){if(a.p>=0)return fin(PV);if(++pr==2)return fin(PRINT2);}}}
  }
  else if(cnt==0||(c=='O'&&cnt<2)){f=0;}
  else if(c=='D')m++;
  else if(c=='O'){if(m>0){m--;Slot a=q.front();if(m>0){m--;}else{q.pop_front();if(a.p>=0)return fin(LOST);}q.push_back({-1,0,0});}
   else{Slot a=q[0],b=q[1];q.pop_front();q.pop_front();if(a.p>=0&&b.p>=0)return fin(MERGE);if(a.p<0)q.push_back({b.p,b.s,b.c-a.c});else q.push_back({a.p,-a.s,b.c-a.c});if(a.p>=0||b.p>=0)mg++;}}
  else{Slot a=q.front();if(c=='P'&&a.p>=0)return fin(PV);if(!pop1())return fin(LOST);
   if(c=='B'){if(a.p<0)f=a.c!=0;else{long r=-(long)a.s*a.c;if(r>=48&&r<=57){ex[a.p]|=1<<(r-48);if(__builtin_popcount(ex[a.p])>=8)return fin(SWEEP);}}}
   if(c=='P'&&++pr==2)return fin(PRINT2);}
  if(q.size()>200000||m>200000)return fin(BIG);
  z=t.nx[z][f];}
 return fin(LONG);}
string show(const Lay&l){string g[12];int H=l.H;string o="H"+to_string(H)+"W"+to_string(l.W)+" X ";for(int i=0;i<H;i++)o+=to_string(l.X[i]);o+=":";for(int k=0;k<l.n;k++){o+=string(" ")+l.L[k]+"("+to_string(l.R[k])+","+to_string(l.C[k])+")v"+to_string(l.V[k]);}return o;}

// slot graph: state = control where a new slot starts with one copy. class 0 zero, 1 nonzero.
struct Ed{int to;int M,R;string w;int o0;};
struct SG{bool all;vector<Ed> e[100][2];vector<char> tp,rc;};
int NUM=1,DEN=2;
void slotg(const string&L,const Net&t,SG&g){int N=t.N;g.rc.assign(N,0);g.tp.assign(N,0);auto&rc=g.rc;auto&tp=g.tp;vector<int> st{t.s0};rc[t.s0]=1;int seen=0;while(st.size()){int z=st.back();st.pop_back();char c=L[z/8];seen|=1<<(z/8);if(c=='H')continue;for(int f=0;f<2;f++){if(!f&&(c=='X'||c=='S'||c=='R'))continue;int w=t.nx[z][f];if(w>=0&&!rc[w]){rc[w]=1;st.push_back(w);}}}
 g.all=true;for(char c:string("ODRBPSH")){bool q=false;for(int k=0;k<t.n;k++)if(L[k]==c&&(seen>>k&1))q=true;g.all&=q;}
 for(bool ch=true;ch;){ch=false;for(int z=0;z<N;z++)if(!tp[z]&&L[z/8]!='H'){bool b=L[z/8]=='P';for(int f=0;f<2&&!b;f++){if(!f&&L[z/8]!='B')continue;int w=t.nx[z][f];if(w>=0&&tp[w])b=true;}if(b){tp[z]=1;ch=true;}}}
 for(int z=0;z<N;z++)for(int cl=0;cl<2;cl++){g.e[z][cl].clear();if(!rc[z]||!tp[z])continue;int k=z,j=0,M=0,R=0,o0=0;string w;for(int it=0;it<3000;it++){if(k<0||!tp[k])break;char c=L[k/8];if(c=='H'||c=='P')break;w+=c;int f=1;bool end=false;
   if(c=='R')R++;else if(c=='D')j++;else if(c=='B'||c=='Q'){if(c=='B')f=cl;if(j)j--;else{M--;end=true;}}else if(c=='O'){if(j>=2){j-=2;M++;}else{if(j==0){M--;o0=1;}end=true;}}
   k=t.nx[k][f];if(end){if(k>=0&&tp[k])g.e[z][cl].push_back({k,M,R,w,o0});break;}if(j>200)break;}}}
// best cycle score: exists cycle with DEN*M-NUM*R>=0 and (R>0 or M>0). returns best level for guidance
struct Cy{int lvl;string w;double ratio;};
Cy cyc(const SG&g,int N){Cy r{0,"",-9};// reachability
 vector<vector<char>> Q(N,vector<char>(N,0));for(int z=0;z<N;z++){vector<int> st{z};while(st.size()){int y=st.back();st.pop_back();for(int c=0;c<2;c++)for(auto&e:g.e[y][c])if(!Q[z][e.to]){Q[z][e.to]=1;st.push_back(e.to);}}}
 // max over cycles containing R of (M/R): binary via parametric; first: any cycle with R
 vector<char> good(N,0);for(int z=0;z<N;z++)for(int c=0;c<2;c++)for(auto&e:g.e[z][c])if(e.o0)for(int y=0;y<N;y++)if(y==z||Q[y][z])good[y]=1;
 bool any=false;for(int z=0;z<N;z++)if(g.rc[z]&&Q[z][z]&&good[z])for(int c=0;c<2;c++)for(auto&e:g.e[z][c])if(e.R>0&&Q[e.to][z])any=true;if(!any)return r;r.lvl=1;
 auto pos=[&](double lam,string*w)->bool{vector<double> d(N,0);vector<int> pz(N,-1),pc(N,-1);int last=-1;for(int it=0;it<=N;it++){last=-1;for(int z=0;z<N;z++)for(int c=0;c<2;c++)for(auto&e:g.e[z][c]){if(!Q[e.to][z]||!good[z])continue;double v=e.M-lam*e.R+1e-5*(e.R>0);if(d[z]+v>d[e.to]+1e-7){d[e.to]=d[z]+v;pz[e.to]=z;pc[e.to]=c;last=e.to;}}if(last<0)return false;}if(w){int y=last;for(int i=0;i<N;i++)y=pz[y];int x=y;string o;do{o=(pc[x]?"[":"(")+g.e[pz[x]][pc[x]][0].w+(pc[x]?"]":")")+o;x=pz[x];}while(x!=y);*w=o;}return true;};
 double lo=-8,hi=8;for(int i=0;i<12;i++){double mid=(lo+hi)/2;if(pos(mid,nullptr))lo=mid;else hi=mid;}r.ratio=lo;pos(lo-0.02,&r.w);if(pos((double)NUM/DEN,&r.w))r.lvl=2;return r;}
int main(int ac,char**av){string L=av[1];double sec=atof(av[2]);int seed=atoi(av[3]);bool one=ac>4&&atoi(av[4]);mt19937 r(seed);int n=L.size();long tr=0,ok1=0,ok2=0;map<string,pair<long,string>> K;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};vector<Tpl> T;{mt19937 rt(7);for(int k=0;k<4;k++)T.push_back(mk(k,40,rt));}map<string,int> fate;
 auto rv=[&](int k){return (L[k]=='B'&&one)?8+r()%3:r()%3==0?8+r()%4:r()%8;};SG g;
 auto score=[&](const Lay&l,Cy&c,Net&t)->double{if(!build(l,t))return -1;slotg(L,t,g);c=Cy{0,"",-9};double s=0;for(int z=0;z<t.N;z++)if(g.rc[z])s+=0.02;if(g.all)s+=2;c=cyc(g,t.N);s+=c.lvl;if(c.lvl)s+=max(0.0,c.ratio+4)*1.5;if(c.lvl==2)s+=2;return s;};
 while(el()<sec){Lay l;l.n=n;l.L=L;l.H=r()%2?1:1+r()%7;l.W=(l.H<2?8:l.H<3?6:2)+r()%6;if(l.H*l.W<n+1)continue;for(int k=0;k<n;k++){l.R[k]=r()%l.H;l.C[k]=r()%l.W;l.V[k]=rv(k);}for(int i=0;i<l.H;i++)l.X[i]=r()%3==0?r()%3:0;Net t;Cy c;double cur=score(l,c,t);
  for(int it=0;it<3000&&el()<sec;it++){tr++;Lay o=l;int k=r()%n,m=r()%6;if(m<2){l.R[k]=r()%l.H;l.C[k]=r()%l.W;}else if(m==2){if(r()%2)l.R[k]=r()%l.H;else l.C[k]=r()%l.W;}else if(m<5)l.V[k]=rv(k);else l.X[r()%l.H]=r()%3;double s=score(l,c,t);double Tm=max(0.08,0.8*(1-it/2000.0));if(s>=cur||(s>=0&&(r()%100000)/1e5<exp((s-cur)/Tm))){cur=s;if(g.all&&c.lvl>=1)ok1++;if(g.all&&c.lvl==2){ok2++;char b[40];sprintf(b,"%.2f ",c.ratio);auto&e=K[c.w];e.first++;if(e.second.empty()){e.second=b+show(l);string f;for(auto&q:T){Res rs=run(L,t,q,60000);f+=string(nm[rs.k])+"/"+to_string(rs.mg)+" ";}e.second+=" fate "+f;}}}else l=o;}}
 printf("%s tries %ld all&readcycle %ld survive %ld kinds %zu\n",L.c_str(),tr,ok1,ok2,K.size());vector<pair<long,string>> v;for(auto&k:K)v.push_back({k.second.first,k.first});sort(v.rbegin(),v.rend());for(size_t i=0;i<v.size()&&i<10;i++)printf("  %ld %s  [%s]\n",v[i].first,v[i].second.substr(0,120).c_str(),K[v[i].second].second.c_str());}
