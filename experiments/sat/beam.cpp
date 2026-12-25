// beam auto rows budget beamwidth seconds seed noise wUsed
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; typedef unsigned long long u64;
struct T{int op,r;vector<int>to;}; int Q,P,O,H,mc; vector<vector<T>> tr; vector<string> ops; vector<array<vector<int>,32>> tix; vector<u32> okm,lmk; vector<int> R; vector<pair<int,int>> cell; map<pair<int,int>,int> ci; int nx[64][8]; typedef bitset<8192> BS; vector<BS> clo;
int vf(int w,int ds){ if(w<8)return w; int d=ds/2; if(w==8)return ds; bool vert=d&1; if(w==9&&!vert)return ds; if(w==10&&vert)return ds; return ((d+2)%4)*2+ds%2;} unsigned short MSK[8][8];
const int MP=40,MV=140,MPD=14;
struct S{ signed char op[MP]; unsigned short vm[MP]; u32 vis[MV]; u32 pd[MPD]; short nv,np; short used,rem; u32 have; };
static inline u32 pk(int q,int p,int ds){return (u32)q<<9|p<<3|ds;}
bool addOb(S&s,int q,int p,int ds){u32 k=pk(q,p,ds); for(int i=s.nv-1;i>=0;i--)if(s.vis[i]==k)return true; if(s.nv>=MV||s.np>=MPD)return false; s.vis[s.nv++]=k; s.pd[s.np++]=k; if(s.op[p]>=0&&!(okm[q]>>s.op[p]&1))return false; return true;}
bool apply(S&s,int i,int k,int o,int a){ u32 x=s.pd[i]; s.pd[i]=s.pd[--s.np]; int q=x>>9,p=x>>3&63,ds=x&7; if(s.op[p]<0){s.op[p]=k;s.used++;s.have|=1u<<k; for(int j=0;j<s.np;j++)if((s.pd[j]>>3&63)==(u32)p&&!(okm[s.pd[j]>>9]>>k&1))return false;} s.vm[p]&=MSK[ds][o]; const T&t=tr[q][tix[q][k][a]]; for(size_t z=0;z<t.to.size();z++){int e=(t.r==2||z==1)?(o+4)%8:o; if(!addOb(s,t.to[z],nx[p][e],e))return false;} return true;}
bool prop(S&s){ bool ch=true; while(ch){ch=false; for(int i=0;i<s.np;i++){u32 x=s.pd[i]; int p=x>>3&63,ds=x&7; if(s.op[p]<0)continue; int c=0,o1=0; for(int o=0;o<8;o++)if(s.vm[p]&MSK[ds][o]){c++;o1=o;} if(c==1&&tix[x>>9][s.op[p]].size()==1){ if(!apply(s,i,s.op[p],o1,0))return false; ch=true; break;} }} return true;}
bool finish(S&s,int bud){ u32 m=0; BS b; for(int i=0;i<s.np;i++){int q=s.pd[i]>>9; m|=lmk[q]; b|=clo[q];} if(__builtin_popcount(m&~s.have)>bud-s.used)return false; for(int i=0;i<s.nv;i++){bool pend=false; b[s.vis[i]>>9]=0;} for(int i=0;i<s.np;i++)b[s.pd[i]>>9]=1; s.rem=b.count(); return true;}
string render(const S&s){static const int vi[]={0,2,13,17,4,6,8,12,1,18,20,19}; string out;int r=0;for(int p=0;p<P;p++){if(cell[p].first!=r){out+="\n";r=cell[p].first;} if(s.op[p]<0){out+="·";continue;} int w=__builtin_ctz(s.vm[p]); string z=ops[s.op[p]];int cp=((z[0]&15)<<12)|((z[1]&63)<<6)|(z[2]&63);int b=cp-0xAC00;int L=b/588,Tt=b%28;cp=0xAC00+L*588+vi[w]*28+Tt;out+=char(0xE0|cp>>12);out+=char(0x80|((cp>>6)&63));out+=char(0x80|(cp&63));}return out;}
int main(int c,char**v){ ifstream f(v[1]); f>>Q; tr.resize(Q); map<string,int> oi; tix.resize(Q);okm.assign(Q,0); for(int k=0;k<Q;k++){int i,n;string nm;f>>i>>nm>>n;  for(int j=0;j<n;j++){string o;int r,m;f>>o>>r>>m;T t;t.r=r;for(int z=0;z<m;z++){int x;f>>x;t.to.push_back(x);} if(!oi.count(o)){int q=oi.size();oi[o]=q;ops.push_back(o);} t.op=oi[o]; tix[i][t.op].push_back(tr[i].size()); okm[i]|=1u<<t.op; tr[i].push_back(t);} } O=ops.size();
 lmk.assign(Q,0); bool ch=true; while(ch){ch=false;for(int q=Q-1;q>=0;q--){u32 m=(1u<<O)-1; for(auto&t:tr[q]){u32 k=1u<<t.op; for(int z:t.to)k|=lmk[z]; m&=k;} if(m!=lmk[q]){lmk[q]=m;ch=true;}}}
 // approx minimal closure: iterate greedily
 clo.assign(Q,BS()); vector<int> ch0(Q,0); for(int it=0;it<60;it++){ for(int q=Q-1;q>=0;q--){ BS best; int bc=1<<30; for(auto&t:tr[q]){BS b; b[q]=1; for(int z:t.to)b|=clo[z]; int cc=b.count(); bool ready=true; for(int z:t.to)if(clo[z].none())ready=false; if(!ready)cc+=100; if(cc<bc){bc=cc;best=b;}} clo[q]=best; } }
 fprintf(stderr,"Q %d closure from start %zu\n",Q,clo[0].count());
 {stringstream s(v[2]);string t;while(getline(s,t,','))R.push_back(stoi(t));} H=R.size(),mc=*max_element(R.begin(),R.end()); for(int r=0;r<H;r++)for(int x=0;x<R[r];x++){ci[{r,x}]=cell.size();cell.push_back({r,x});} P=cell.size();
 for(int p=0;p<P;p++)for(int ds=0;ds<8;ds++){int d=ds/2,s=ds%2+1;auto[r,x]=cell[p]; while(1){ if(d==0){x+=s;if(x>mc)x=0;}else if(d==2){x-=s;if(x<0){x=mc;while(x>=R[r])x--;}}else if(d==1){r+=s;if(r>H-1){r=0;while(x>=R[r])r++;}}else{r-=s;if(r<0){r=H-1;while(x>=R[r])r--;}} if(x<R[r])break;} nx[p][ds]=ci[{r,x}];}
 for(int a=0;a<8;a++)for(int w=0;w<12;w++)MSK[a][vf(w,a)]|=1<<w;
 int bud=atoi(v[3]); size_t B=atol(v[4]); double secs=atof(v[5]); mt19937_64 rng(atoi(v[6])); double noise=atof(v[7]),wu=atof(v[8]); bool verb=c>9; auto T0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();}; set<string> sols; int runs=0; uniform_real_distribution<double> U(0,1);
 struct Cd{float sc;u32 par;unsigned char i,k,o,a;}; 
 while(el()<secs){ runs++; S s; memset(&s,0,sizeof s); memset(s.op,-1,sizeof s.op); for(auto&x:s.vm)x=0xFFF; addOb(s,0,0,2); finish(s,bud); vector<S> beam={s}; bool found=false; int depth=0;
  while(!beam.empty()&&el()<secs*1.5){ depth++; vector<Cd> cd; unordered_set<u64> hs; for(u32 bi=0;bi<beam.size();bi++){ const S&b=beam[bi]; // pick pending
    int pi=-1,pc=1<<30; bool dead=false; for(int i=0;i<b.np&&!dead;i++){u32 x=b.pd[i];int q=x>>9,p=x>>3&63,ds=x&7; int cnt=0; if(b.op[p]>=0){for(int o=0;o<8;o++)cnt+=(b.vm[p]&MSK[ds][o])!=0;} else {u32 m=okm[q]; for(int j=0;j<b.np;j++)if((b.pd[j]>>3&63)==(u32)p)m&=okm[b.pd[j]>>9]; cnt=__builtin_popcount(m)*8; if(!cnt)dead=true;} if(cnt<pc){pc=cnt;pi=i;}} if(dead)continue;
    u32 x=b.pd[pi];int q=x>>9,p=x>>3&63,ds=x&7; u32 m=okm[q]; if(b.op[p]>=0)m=1u<<b.op[p]; else {for(int j=0;j<b.np;j++)if((b.pd[j]>>3&63)==(u32)p)m&=okm[b.pd[j]>>9]; if(b.used>=bud)continue;}
    for(int k=0;k<O;k++)if(m>>k&1)for(int o=0;o<8;o++)for(size_t al=0;al<tix[q][k].size();al++){ if(!(b.vm[p]&MSK[ds][o]))continue; S t=b; if(!apply(t,pi,k,o,al)||!prop(t)||!finish(t,bud))continue; if(t.np==0){string r=render(t); if(sols.insert(r).second){printf("%s\n\n",r.c_str());fflush(stdout);} found=true;continue;} 
      u64 h=0; for(int a=0;a<P;a++)h=(h^(u64)(t.op[a]+1)*4096+t.vm[a])*0x9E3779B97F4A7C15ull,h^=h>>29; u64 g=0; for(int a=0;a<t.np;a++){u64 y=t.pd[a]*0xD6E8FEB86659FD93ull;y^=y>>32;g+=y*y;} h^=g; if(!hs.insert(h).second)continue;
      cd.push_back({(float)(wu*t.used+t.rem+noise*U(rng)),bi,(unsigned char)pi,(unsigned char)k,(unsigned char)o,(unsigned char)al}); } }
   if(verb){fprintf(stderr,"d%d beam %zu cand %zu\n",depth,beam.size(),cd.size());}
   if(cd.size()>B){nth_element(cd.begin(),cd.begin()+B,cd.end(),[](const Cd&a,const Cd&b){return a.sc<b.sc;});cd.resize(B);} vector<S> nb; nb.reserve(cd.size()); for(auto&z:cd){S t=beam[z.par]; apply(t,z.i,z.k,z.o,z.a);prop(t);finish(t,bud);nb.push_back(t);} beam.swap(nb); }
 }
 fprintf(stderr,"%s bud %d runs %d sols %zu time %.0f\n",v[2],bud,runs,sols.size(),el()); }
