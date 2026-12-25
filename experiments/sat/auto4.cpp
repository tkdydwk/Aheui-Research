// belief automaton generator. usage: auto LG LR LP > file
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; const int K=5; typedef array<ll,K> Val;
vector<Val> vals; map<Val,int> vid;
int I(Val v){auto it=vid.find(v); if(it!=vid.end())return it->second; vals.push_back(v); return vid[v]=vals.size()-1;}
int Cn(ll k){Val v; v.fill(k); return I(v);}
const int Z=-1; int MAXL=4;
int PORT=-1; struct St{ vector<int> L[2]; int sel=0,f=0,last=-9; bool operator==(const St&o)const{return sel==o.sel&&last==o.last&&f==o.f&&L[0]==o.L[0]&&L[1]==o.L[1];}};
struct H{size_t operator()(const St&s)const{size_t h=s.sel*7+s.f*31+1+(s.last+20)*1009; for(int i=0;i<2;i++){h=h*1000003+977;for(int x:s.L[i])h=(h^(x+5))*0x9E3779B97F4A7C15ull;h^=h>>29;}return h;}};
enum W{Start,Rn1,Rn2,A0S1,A1S1,A1S0,A0S0,inS1,inS0,outS1,outS0,NW}; const char*WN[]={"Start","Rn1","Rn2","A0S1","A1S1","A1S0","A0S0","inS1","inS0","outS1","outS0"};
int s_,x_,ina,inb,outa,outb,n1,n2,n2m,c0,c1,c9;
enum Op{RD,DUP,SWP,POP,P0,P2,P3,ADD,MUL,SUB,DIV,MOD,CMP,BR,SELA,SELS,MVA,MVS,PRN,PRC,P9,HLT,NOP,NOPS};
const char*ON[]={"방","빠","파","마","바","반","받","다","따","타","나","라","자","차","사","산","싸","싼","망","맣","밟","하","아"};
St init(int w){St s; auto&A=s.L[0];auto&S=s.L[1]; switch(w){case Start:break;case Rn1:A={n1};S={Z};break;case Rn2:A={n2};S={Z};break;case A0S1:S={Z,s_};break;case A1S1:A={inb};S={Z,s_};break;case A1S0:A={inb};break;case A0S0:break;case inS1:A={Z,ina,inb};S={Z,s_};break;case inS0:A={Z,ina,inb};break;case outS1:A={Z,outa,outb};S={Z,s_};break;case outS0:A={Z,outa,outb};break;}return s;}
St initv[NW];
typedef vector<int> VI;
bool goal(int w,const St&t,VI&g){ const VI&A=t.L[0],&S=t.L[1]; int f=t.f; g.clear(); if(t.sel!=0)return false;
 switch(w){
 case Start: if(f==1&&A==VI{x_}&&S.empty()){g={Rn1,Rn2};return true;}break;
 case Rn2: if(f==1&&A==VI{n2m}&&S==VI{Z,x_}){g={Rn1,Rn2};return true;}break;
 case Rn1: if(f==1&&A.empty()&&S==VI{Z,x_}){g={A0S1};return true;} if(f==1&&A==VI{x_}&&S==VI{Z}){g={A1S1,A1S0};return true;}break;
 case A0S1: if(A==VI{s_}&&S==VI{Z}){g={A1S1,A1S0};return true;}break;
 case A1S1: if(A==VI{inb,s_}&&S==VI{Z}){g={inS1,inS0,outS1,outS0};return true;}break;
 case inS1: if(A==VI{Z,ina,inb,s_}&&S==VI{Z}){g={inS1,inS0,outS1,outS0};return true;}break;
 case outS1:case outS0:{VI b=initv[w].L[1]; VI b1=b;b1.push_back(outa); if(A==VI{Z,outb}&&S==b1){g={A1S1,inS1,outS1};return true;} b1.push_back(outb); if(A==VI{Z}&&S==b1){g={A0S1,A1S1,inS1};return true;} break;}
 case inS0: if(f==2&&A==VI{Z,ina}&&S.empty()){g={A1S0,inS0};return true;}break;
 case A1S0: if(f==2&&A.empty()&&S.empty()){g={A0S0};return true;}break;}
 return false;}
bool has(const St&s,int v){for(int i=0;i<2;i++)for(int x:s.L[i])if(x==v)return true;return false;}
int dab[2][4]; 
bool lossless(int w,const St&s){
 int f=s.f; switch(w){case Start:return true;
 case Rn1: return f==0||has(s,x_);
 case Rn2: if(f&&!has(s,x_))return false; {bool ok=false;for(int i=0;i<2;i++)for(int x:s.L[i])if(x>=0){ll d=vals[x][0]-vals[n2][0];bool e=true;for(int k=1;k<K;k++)if(vals[x][k]-vals[n2][k]!=d)e=false;ok|=e;}return ok;}
 case A0S1:return has(s,s_); case A1S1:return has(s,s_)&&has(s,inb); case A1S0: return f||has(s,inb); case A0S0:return true;
 case inS1:case outS1: if(!has(s,s_))return false; [[fallthrough]];
 case inS0:case outS0:{int a=w<=inS0?ina:outa,b=w<=inS0?inb:outb; int*d=dab[w<=inS0?0:1]; if(w==inS0&&f)return has(s,a); bool ha=has(s,a),hb=has(s,b); if(ha&&hb)return true; if(!ha&&!hb)return false; for(int k=0;k<3;k++)if(has(s,d[k]))return true; return false;}}
 return true;}
// result: 0 invalid,1 ok fwd,2 ok rev,3 END
int stepf(int w,const St&s,int op,St&t){
 t=s; VI&c=t.L[s.sel]; bool po=s.sel==PORT; auto fin=[&](int r){ for(int i=0;i<2;i++){int n=t.L[i].size(); if(n&&t.L[i][0]==Z)n--; if(n>MAXL)return 0;} if(!lossless(w,t))return 0; return r;};
 switch(op){case NOP:return 1;case RD: if(w<=Rn2&&s.f==0){if(po)t.last=x_;c.push_back(x_);t.f=1;return fin(1);}return 0;
 case P0:c.push_back(c0);if(po)t.last=c.back();return fin(1);case P2:c.push_back(Cn(2));if(po)t.last=c.back();return fin(1);case P3:c.push_back(Cn(3));if(po)t.last=c.back();return fin(1);case P9:c.push_back(c9);if(po)t.last=c.back();return fin(1);
 case SELA:t.sel=0;return 1;case SELS:t.sel=1;return 1;
 case HLT: if((w==A0S0||(w==A1S0&&s.f>0))){ if(c.empty())return 3; if(c.back()>=0){for(ll v:vals[c.back()])if(v&255)return 0;return 3;}}return 0;}
 static const int need[]={0,1,2,1,0,0,0,2,2,2,2,2,2,1,0,0,1,1,1,1}; int n=c.size(); bool z=n&&c[0]==Z; int h=z?n-1:n; if(h<need[op]){if(z)return 0;return 2;}
 switch(op){case DUP:if(po){if(s.last==-9)return 0;c.push_back(s.last);}else c.push_back(c.back());return fin(1);case SWP:swap(c[n-1],c[n-2]);return 1;case POP:c.pop_back();return fin(1);
 case BR:{Val v=vals[c.back()];int nz=0;for(ll q:v)nz+=q!=0; if(nz&&nz<K)return 0; c.pop_back();return fin(nz?1:2);}
 case MVA:case MVS:{int to=op==MVA?0:1; int v=c.back(); if(to==PORT)t.last=v; if(to==s.sel)return 1; c.pop_back(); t.L[to].push_back(v); return fin(1);}
 case PRN: if((w==inS0||w==A1S0)&&s.f==0&&c.back()==inb){c.pop_back();t.f=1;return fin(1);}return 0;
 case PRC: if((w==inS0||w==A1S0)&&s.f==1&&c.back()==c9){c.pop_back();t.f=2;return fin(1);}return 0;}
 Val y=vals[c[n-1]],x=vals[c[n-2]],r; c.pop_back();
 if(op==CMP){int g=0;for(int k=0;k<K;k++)g+=x[k]>=y[k]; if(g&&g<K)return 0; c.back()=g?c1:c0; return fin(1);}
 for(int k=0;k<K;k++){ if((op==DIV||op==MOD)&&y[k]==0)return 0; if(op==ADD)r[k]=x[k]+y[k]; else if(op==SUB)r[k]=x[k]-y[k]; else if(op==MUL)r[k]=x[k]*y[k]; else {ll q=x[k]/y[k],m=x[k]%y[k]; if(m&&((m<0)!=(y[k]<0))){q--;m+=y[k];} r[k]=op==DIV?q:m;} if(llabs(r[k])>1000000)return 0;}
 c.back()=I(r); return fin(1);}
bool opok(int w,int op){ if(op==NOP)return false; bool R=w<=Rn2; bool G0=(w==A1S0||w==inS0||w==A0S0);
 if(R) return !(op==P9||op==PRN||op==PRC||op==HLT);
 if(op==RD||op==P2||op==P3||op==MUL||op==DIV||op==MOD)return false; if(op==P9||op==PRN||op==PRC||op==HLT)return G0; return true;}
struct World{ vector<St> st; unordered_map<St,int,H> id; vector<array<pair<int,int>,NOPS>> suc; vector<int> h; vector<VI> gl; } wd[NW];
void build(int w,int L){World&X=wd[w]; X.st.push_back(initv[w]);X.id[initv[w]]=0;X.gl.push_back({}); size_t lo=0; St t; for(int d=0;d<L;d++){size_t hi=X.st.size(); for(size_t i=lo;i<hi;i++){ array<pair<int,int>,NOPS> a; a.fill({0,-1}); for(int op=0;op<NOPS;op++){ if(!opok(w,op))continue; St s=X.st[i]; int r=stepf(w,s,op,t); if(!r)continue; if(r==3){a[op]={3,-1};continue;} auto it=X.id.find(t); int j; if(it==X.id.end()){j=X.st.size();X.id[t]=j;X.st.push_back(t);VI g;goal(w,t,g);X.gl.push_back(g);}else j=it->second; a[op]={r,j};} X.suc.push_back(a);} lo=hi; }
 while(X.suc.size()<X.st.size()){array<pair<int,int>,NOPS>a;a.fill({0,-1});X.suc.push_back(a);}
 int n=X.st.size(); X.h.assign(n,999); vector<vector<int>> rev(n); deque<int> q; for(int i=0;i<n;i++)for(int op=0;op<NOPS;op++){auto[r,j]=X.suc[i][op]; if(r==3){if(X.h[i]>1){X.h[i]=1;q.push_front(i);}} else if(r)rev[j].push_back(i);} 
 for(int i=0;i<n;i++)if(X.gl[i].size()){X.h[i]=0;q.push_front(i);} deque<int> q2; vector<vector<int>> bk(L+3); for(int i=0;i<n;i++)if(X.h[i]<999)bk[X.h[i]].push_back(i); for(int d=0;d<=L;d++)for(size_t k=0;k<bk[d].size();k++){int i=bk[d][k]; if(X.h[i]!=d)continue; for(int p:rev[i])if(X.h[p]>d+1){X.h[p]=d+1;bk[d+1].push_back(p);}}
 int c=0;for(int i=0;i<n;i++)c+=X.h[i]<999; fprintf(stderr,"%s states %d useful %d h0 %d\n",WN[w],n,c,X.h[0]);}
typedef vector<pair<int,int>> Bel; struct BH{size_t operator()(const Bel&b)const{size_t h=1;for(auto&p:b){h=(h^(p.first*16777619ull+p.second))*0x9E3779B97F4A7C15ull;h^=h>>31;}return h;}};
int SL=0; set<tuple<int,int,int>> allowed; // world,state,t
void belief(VI ws,int L){ unordered_map<Bel,int,BH> id; vector<Bel> bs; vector<array<array<int,2>,NOPS>> suc; vector<int> dep; Bel b0; for(int w:ws)b0.push_back({w,0}); id[b0]=0;bs.push_back(b0);dep.push_back(0); size_t lo=0; for(int d=0;d<L;d++){size_t hi=bs.size(); for(size_t i=lo;i<hi;i++){ array<array<int,2>,NOPS> a; for(auto&x:a)x={-2,-2}; Bel b=bs[i]; for(int op=0;op<NOPS;op++){ Bel o[2]; bool ok=true; for(auto[w,s]:b){auto[r,j]=wd[w].suc[s][op]; if(!r){ok=false;break;} if(r==3)continue; if(wd[w].h[j]+d+1>L){ok=false;break;} o[r-1].push_back({w,j});} if(!ok)continue; for(int k=0;k<2;k++){ {bool all=true;for(auto[w,s]:o[k])all&=wd[w].gl[s].size()>0; if(all){a[op][k]=-1;continue;}} auto it=id.find(o[k]); if(it==id.end()){int j=bs.size();id[o[k]]=j;bs.push_back(o[k]);dep.push_back(d+1);a[op][k]=j;}else a[op][k]=it->second; } } suc.push_back(a);} lo=hi; }
 int n=bs.size(); vector<int> D(n,999); bool ch=true; while(ch){ch=false; for(int i=(int)suc.size()-1;i>=0;i--)for(int op=0;op<NOPS;op++){auto&a=suc[i][op]; if(a[0]==-2)continue; int m=0; for(int k=0;k<2;k++)if(a[k]>=0)m=max(m,D[a[k]]); if(m+1<D[i]){D[i]=m+1;ch=true;}}}
 fprintf(stderr,"belief {"); for(int w:ws)fprintf(stderr,"%s ",WN[w]); fprintf(stderr,"} L=%d beliefs %d mindepth %d\n",L,n,D[0]);
 if(D[0]>L)return; { vector<int> Sz(n,9999); bool c2=true; while(c2){c2=false; for(int i=(int)suc.size()-1;i>=0;i--)for(int op=0;op<NOPS;op++){auto&a=suc[i][op]; if(a[0]==-2)continue; int m=1; for(int k=0;k<2;k++)if(a[k]>=0)m+=Sz[a[k]]; if(m<Sz[i]){Sz[i]=m;c2=true;}}}
 fprintf(stderr," min tree size %d\n",Sz[0]); mt19937 rg(getenv("SD")?atoi(getenv("SD")):1); for(int rep=0;rep<3;rep++){ function<void(int,int)> pr=[&](int i,int ind){ string ln; while(1){ vector<int> best; for(int op=0;op<NOPS;op++){auto&a=suc[i][op]; if(a[0]==-2)continue; int m=1; for(int k=0;k<2;k++)if(a[k]>=0)m+=Sz[a[k]]; if(m==Sz[i])best.push_back(op);} int op=best[rg()%best.size()]; auto&a=suc[i][op]; ln+=string(ON[op])+" "; if(a[0]>=0&&a[1]>=0){ln+="[F]"; fprintf(stderr,"%*s%s\n",ind,"",ln.c_str()); pr(a[1],ind+4); ln="";i=a[0];continue;} if(a[0]>=0){i=a[0];continue;} if(a[1]>=0){ln+="(rev) ";i=a[1];continue;} break;} fprintf(stderr,"%*s%s.\n",ind,"",ln.c_str()); }; pr(0,2); fprintf(stderr,"  --\n"); } } L=min(L,D[0]+SL);
 set<int> cur={0}; for(int t=0;t<L&&!cur.empty();t++){ set<int> nx; for(int i:cur){ for(auto[w,s]:bs[i])allowed.insert({w,s,t}); if(t+1+D[i]<=L)nx.insert(i); if(i<(int)suc.size())for(int op=0;op<NOPS;op++){auto&a=suc[i][op]; if(a[0]==-2)continue; int m=0;for(int k=0;k<2;k++)if(a[k]>=0)m=max(m,D[a[k]]); if(t+1+m>L)continue; for(int k=0;k<2;k++)if(a[k]>=0)nx.insert(a[k]);}} cur=nx; } }
int main(int argc,char**argv){ if(getenv("PT"))PORT=atoi(getenv("PT"));SL=getenv("SL")?atoi(getenv("SL")):0; int LG=atoi(argv[1]),LR=atoi(argv[2]),LP=atoi(argv[3]); if(argc>4)MAXL=atoi(argv[4]);
 s_=I({17,-300,4,999,0});x_=I({5,-7,0,1000,-1000});ina=outb=I({3,0,1000,-5,9});inb=outa=I({-4,-7,0,-1000,0});n1=Cn(1);n2=I({2,3,7,40,1000});n2m=I({1,2,6,39,999});c0=Cn(0);c1=Cn(1);c9=Cn(9);
 for(int q=0;q<2;q++){int a=q?outa:ina,b=q?outb:inb;Val d,e,f;for(int k=0;k<K;k++){d[k]=vals[a][k]-vals[b][k];e[k]=-d[k];f[k]=vals[a][k]+vals[b][k];}dab[q][0]=I(d);dab[q][1]=I(e);dab[q][2]=I(f);}
 for(int w=0;w<NW;w++)initv[w]=init(w);
 for(int w=0;w<NW;w++)build(w,w<=Rn2?LR:(w==A0S0?LP:LG));
 auto R=[&](VI ws,int L){belief(ws,L);};
 R({Start},min(LR,2)); R({Rn1,Rn2},LR); R({A0S1},min(LG,5)); R({A1S1,A1S0},LG); R({inS1,inS0,outS1,outS0},LG); R({A1S1,inS1,outS1},LG); R({A0S1,A1S1,inS1},LG); R({A1S0,inS0},LP); R({A0S0},LP);
 if(argc>5)R({A0S1,A1S1,A1S0,inS1,inS0,outS1,outS0},LG); if(argc>6)R({A0S1,A1S1,A1S0,A0S0,inS1,inS0,outS1,outS0},LG);
 fprintf(stderr,"allowed %zu\n",allowed.size());
 // output: Q lines
 map<tuple<int,int,int>,int> qi; for(int w=0;w<NW;w++)qi[{w,0,0}]=w; for(auto&a:allowed)if(!qi.count(a)){int k=qi.size();qi[a]=k;}
 printf("%zu\n",qi.size()); for(auto&[q,i]:qi){auto[w,s,t]=q; string line; int cnt=0; for(int op=0;op<NOPS;op++){auto[r,j]=wd[w].suc[s][op]; if(op==NOP){if(allowed.count({w,s,t+1})){line+=string(" ")+ON[op]+" 1 1 "+to_string(qi[{w,s,t+1}]);cnt++;}continue;} if(!r)continue; if(r==3){line+=string(" ")+ON[op]+" 3 0";cnt++;continue;} auto&g=wd[w].gl[j]; if(g.size()){line+=string(" ")+ON[op]+" "+to_string(r)+" "+to_string(g.size());for(int x:g)line+=" "+to_string(x);cnt++;continue;} if(allowed.count({w,j,t+1})){line+=string(" ")+ON[op]+" "+to_string(r)+" 1 "+to_string(qi[{w,j,t+1}]);cnt++;}} printf("%d %s:%d:%d %d%s\n",i,WN[w],s,t,cnt,line.c_str()); }
}
