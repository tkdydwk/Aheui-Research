// randomized lazy-assignment DFS: dfs autofile rows seconds seed nodelimit
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; typedef unsigned long long u64;
struct T{int op,r;vector<int>to;};
int Q,P,O,H,mc; vector<vector<T>> tr; vector<string> ops,qn; vector<array<int,32>> tix; vector<u32> okm,lmk; vector<int> R; vector<pair<int,int>> cell; map<pair<int,int>,int> ci; int nx[64][8];
int vf(int w,int ds){ if(w<8)return w; int d=ds/2; if(w==8)return ds; bool vert=d&1; if(w==9&&!vert)return ds; if(w==10&&vert)return ds; return ((d+2)%4)*2+ds%2;}
int VF[12][8]; unsigned short MSK[8][8]; // MSK[in][out] = vowels giving out
int opc[64]; unsigned short vm[64]; // op assignment, vowel mask
int freec; mt19937_64 rng; long nodes,lim; double tstop; bool stopf;
vector<unsigned char> seen; // q*P*8 bit: visited (obligation registered)
struct It{int q,p;unsigned char ds;}; vector<It> pend; // stack w/ removal => use vector copy per level
vector<int> trailSeen; int maxfree=0;
u32 have; int cntk[32]; int best=99; string bestS; int mode_step2;
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
string render(){static const char*VN[]={"ㅏ"};static const int vi[]={0,2,13,17,4,6,8,12,1,18,20,19}; string out;int r=0;for(int p=0;p<P;p++){if(cell[p].first!=r){out+="\n";r=cell[p].first;} if(opc[p]<0){out+="·";continue;} int w=__builtin_ctz(vm[p]); string s=ops[opc[p]];int cp=((s[0]&15)<<12)|((s[1]&63)<<6)|(s[2]&63);int b=cp-0xAC00;int L=b/588,Tt=b%28;cp=0xAC00+L*588+vi[w]*28+Tt;out+=char(0xE0|cp>>12);out+=char(0x80|((cp>>6)&63));out+=char(0x80|(cp&63));}return out;}
bool seent(int q,int p,int ds){return seen[(size_t)(q*P+p)*8+ds];}
struct Pd{int q;short p;short ds;};
// recursive search over pending list
bool rec(vector<Pd>&pd,int freeN){
 if(stopf)return false; if(++nodes>lim||((nodes&1023)==0&&now()>tstop)){stopf=true;return false;}
 // pick: group by cell; assigned cells first with single option
 if(pd.empty())return true;
 u32 miss=0; for(auto&x:pd)miss|=lmk[x.q]; miss&=~have; if(__builtin_popcount(miss)>freeN)return false;
 // options per item
 int bi=-1; int bc=1<<30; u32 inter[64]; bool pres[64]={0}; 
 for(auto&x:pd){ if(!pres[x.p]){pres[x.p]=1;inter[x.p]=~0u;} inter[x.p]&=okm[x.q]; }
 for(size_t i=0;i<pd.size();i++){auto&x=pd[i]; int p=x.p; int c; if(opc[p]>=0){ if(!(inter[p]>>opc[p]&1))return false; int k=0; for(int o=0;o<8;o++)k+=(vm[p]&MSK[x.ds][o])!=0; c=k; } else { int k=__builtin_popcount(inter[p]); if(!k)return false; if(freeN==0)return false; c=k*8; } if(c<bc){bc=c;bi=i;} }
 Pd x=pd[bi]; pd[bi]=pd.back(); pd.pop_back(); int p=x.p;
 // enumerates (op,out)
 int opt[32*8],no=0; if(opc[p]>=0){for(int o=0;o<8;o++)if(vm[p]&MSK[x.ds][o])opt[no++]=opc[p]*8+o;} else for(int k=0;k<O;k++)if(inter[p]>>k&1)for(int o=0;o<8;o++){ if((o&1)&&mode_step2>0&&(int)(rng()%100)<mode_step2)continue; opt[no++]=k*8+o;}
 for(int i=no-1;i>0;i--)swap(opt[i],opt[rng()%(i+1)]);
 int so=opc[p]; auto sv=vm[p]; u32 sh=have; bool nw=so<0;
 for(int i=0;i<no;i++){ int k=opt[i]>>3,o=opt[i]&7; opc[p]=k; vm[p]=sv&MSK[x.ds][o]; have=sh|(1u<<k); const T&t=tr[x.q][tix[x.q][k]]; size_t np=pd.size(); vector<int> added; bool ok=true; for(size_t zi=0;zi<t.to.size();zi++){int z=t.to[zi]; int e=(t.r==2||zi==1)?(o+4)%8:o; int q2=nx[p][e]; {size_t ix=(size_t)(z*P+q2)*8+e; if(!seen[ix]){seen[ix]=1;added.push_back(ix);pd.push_back({z,(short)q2,(short)e}); if(opc[q2]>=0&&!(okm[z]>>opc[q2]&1)){ok=false;break;}}}}
  if(ok){ vector<Pd> cp=pd; if(rec(cp,freeN-nw)){return true;} }
  for(int ix:added)seen[ix]=0; pd.resize(np); opc[p]=so;vm[p]=sv;have=sh; if(stopf)return false; }
 return false; }
int main(int c,char**v){ ifstream f(v[1]); f>>Q; tr.resize(Q); map<string,int> oi; tix.resize(Q);okm.assign(Q,0); for(int k=0;k<Q;k++){int i,n;string nm;f>>i>>nm>>n; tix[i].fill(-1); for(int j=0;j<n;j++){string o;int r,m;f>>o>>r>>m;T t;t.r=r;for(int z=0;z<m;z++){int x;f>>x;t.to.push_back(x);} if(!oi.count(o)){int q=oi.size();oi[o]=q;ops.push_back(o);} t.op=oi[o]; tix[i][t.op]=tr[i].size(); okm[i]|=1u<<t.op; tr[i].push_back(t);} } O=ops.size();
 lmk.assign(Q,0); bool ch=true; while(ch){ch=false;for(int q=Q-1;q>=0;q--){u32 m=(1u<<O)-1; for(auto&t:tr[q]){u32 k=1u<<t.op; for(int z:t.to)k|=lmk[z]; m&=k;} if(m!=lmk[q]){lmk[q]=m;ch=true;}}}
 fprintf(stderr,"landmarks:");for(int k=0;k<O;k++)if(lmk[0]>>k&1)fprintf(stderr," %s",ops[k].c_str());fprintf(stderr,"\n");
 {stringstream s(v[2]);string t;while(getline(s,t,','))R.push_back(stoi(t));} H=R.size(),mc=*max_element(R.begin(),R.end()); for(int r=0;r<H;r++)for(int x=0;x<R[r];x++){ci[{r,x}]=cell.size();cell.push_back({r,x});} P=cell.size();
 for(int p=0;p<P;p++)for(int ds=0;ds<8;ds++){int d=ds/2,s=ds%2+1;auto[r,x]=cell[p]; while(1){ if(d==0){x+=s;if(x>mc)x=0;}else if(d==2){x-=s;if(x<0){x=mc;while(x>=R[r])x--;}}else if(d==1){r+=s;if(r>H-1){r=0;while(x>=R[r])r++;}}else{r-=s;if(r<0){r=H-1;while(x>=R[r])r--;}} if(x<R[r])break;} nx[p][ds]=ci[{r,x}];}
 for(int a=0;a<8;a++)for(int w=0;w<12;w++)MSK[a][vf(w,a)]|=1<<w;
 double T0=now(),lims=atof(v[3]); tstop=T0+lims; rng.seed(atoi(v[4])); long nl=atol(v[5]); mode_step2=c>6?atoi(v[6]):0; int budget=c>7?atoi(v[7]):P; long tot=0; seen.assign((size_t)Q*P*8,0); int it=0,sol=0; set<string> sols;
 while(now()<tstop){ fill(opc,opc+64,-1); fill(vm,vm+64,0xFFF); have=0; nodes=0;lim=nl;stopf=false; fill(seen.begin(),seen.end(),0); vector<Pd> pd; pd.push_back({0,0,2}); seen[2]=1; it++; bool r=rec(pd,budget); tot+=nodes; if(r){string s=render(); if(sols.insert(s).second){printf("%s\n\n",s.c_str());fflush(stdout);} if(++sol>=20)break;} else if(!stopf){printf("EXHAUSTED no solution, nodes %ld\n",nodes);break;} }
 fprintf(stderr,"its %d nodes %ld time %.1f sol %d\n",it,tot,now()-T0,sol); }
