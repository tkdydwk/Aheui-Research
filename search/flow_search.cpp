// 전수 탐색: 그림 1의 흐름도(23자 코드의 흐름도)를 구현하는 원시 코드가 주어진 모양의 격자에 있는가?
//   한 글자가 같은 명령의 여러 노드를 겸하는 경우, 노드의 복제, 길 안내용 ㅇ, 쓰지 않는 글자를 모두 허용한다.
//   빌드: g++ -O3 -march=native -std=c++20 -o flow_search flow_search.cpp
//   사용: ./flow_search all H n        줄 H 개, (줄바꿈을 뺀) 글자 n 개인 모든 모양
//         ./flow_search shape 8,7,8    한 모양 (있으면 코드를 보여 준다; ? 는 아무 글자나 좋다)
//         ./flow_search selftest S K   무작위 격자 K 개에서 흐름도를 뽑아 같은 모양에서 다시 찾는지 시험 (씨앗 S)
//   줄바꿈까지 24자 이하인 코드를 모두 보려면 H = 1..8, n = 17..25-H 를 차례로 실행한다.
//   2026-12-26: 글자를 고르는 순서용 보정값(bonus) 때문에 가능한 배치를 버리던 버그를 고쳤다.
//   읽기 쉽게 다시 쓴 판은 programs/layout.cpp 와 programs/layout.py 다. 살핀 상태의 수가 같다.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
static const char*ON[]={"방","발","망","맣","빠","파","다","타","자","차","사","산","샇","싸","싼","쌓","하","아"};
enum{RD,P5,PRN,PRC,DUP,SWP,ADD,SUB,CMP,BR,SA,SN,SH,MA,MN,MH,HLT,NOP,NO};
struct CN{int op,f,r;}; // r/f = -1 : 쓰이지 않는 갈래
static CN CH[64]; static int NN; static unsigned opN[64]; static u64 needAll=0; static vector<pair<int,int>> PD[64];
static const CN CHART[23]={ {DUP,1,2},{RD,3,-1},{SN,4,-1},{MA,5,6},{CMP,7,8},{BR,9,3},{SA,10,-1},{SUB,0,5},{DUP,11,12},{DUP,13,14},{MH,15,-1},{MN,2,-1},{RD,9,-1},{MN,15,-1},{SA,9,-1},{SWP,8,18},{P5,17,-1},{ADD,19,16},{PRN,17,20},{PRC,21,-1},{HLT,-1,-1},{SH,22,-1},{MA,21,7} };
// 방향 ds = d*2+(걸음-1), d: 0 오른쪽 1 아래 2 왼쪽 3 위. 반대 방향 = ds^4. 모음 w: 0..7 = 방향 ds 로 정함, 8 ㅐ(그대로) 9 ㅡ 10 ㅣ 11 ㅢ
static int VF(int w,int ds){ if(w<8)return w; int d=ds/2; if(w==8)return ds; bool vert=d&1; if(w==9&&!vert)return ds; if(w==10&&vert)return ds; return ds^4; }
static unsigned char EX[12][8]; static int H_,mc_,nc,L_[40],base_[40],rowOf[40],colOf[40]; static int NX[32][8]; static vector<int> PR[32][8]; static const int NEUT=0xF00;
struct S{ signed char op[26]; signed char seen[26][8]; unsigned char pend[26]; short mk[26]; unsigned hs[26]; unsigned hosted; int U; };
static u64 nodes=0,maxNodes=~0ull; static bool abortF=false; static S solS;
static inline void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
// 앞으로 더 필요한 글자 수의 하한
static inline int LB(unsigned hosted){ int m=0; for(u64 x=needAll;x;x&=x-1)if(opN[__builtin_ctzll(x)]&~hosted)m++; return m; }
static inline int LBK(const S&s){ int k[64]={0}; int mixed=0; for(int Z=0;Z<nc;Z++)if(s.op[Z]<0&&s.pend[Z]){ int o=-1; bool mx=false; for(int d=0;d<8;d++)if(s.pend[Z]>>d&1){int q=CH[(int)s.seen[Z][d]].op; if(o<0)o=q; else if(o!=q)mx=true;} if(mx)mixed++; else k[o]++; } int m=mixed; for(u64 x=needAll;x;x&=x-1){int o=__builtin_ctzll(x); int need=(opN[o]&~s.hosted)?1:0; m+=max(need,k[o]); } return m; }
static inline bool accept(const S&s,int T,int e,int p,bool nopOK){ if(T<0)return false; int q=s.seen[T][e]; if(q>=0)return q==p; if(s.op[T]>=0){ if(s.op[T]==NOP)return true; return s.op[T]==CH[p].op&&(s.hs[T]>>p&1); } if(nopOK)return true; for(int d=0;d<8;d++)if((s.pend[T]>>d&1)&&CH[(int)s.seen[T][d]].op!=CH[p].op)return false; return true; }
static bool canNeut(const S&s,int Z,int d,int p,int v,bool nopOK){ if(Z==0&&d==2&&p==0)return true; int e=EX[v][d]; int T=NX[Z][e],T2=NX[Z][e^4]; for(int Y:PR[Z][d]){ if(nopOK||s.op[Y]==NOP)return true; for(auto[q,f]:PD[p]){ if(s.op[Y]>=0&&s.op[Y]!=CH[q].op)continue; if(T==Y&&CH[p].f>=0&&CH[CH[p].f].op!=CH[q].op)continue; if(T2==Y&&CH[p].r>=0&&CH[CH[p].r].op!=CH[q].op)continue; return true; } } return false; }
static bool solve(S&s);
static bool setSt(S&s,int T,int e,int p,int fromNop){ if(T<0)return false; int q=s.seen[T][e]; if(q>=0){ if(q!=p)return false; if(fromNop&&s.op[T]==NOP&&!(s.pend[T]>>e&1)){ int z=T,d=e; for(int it=0;it<230;it++){ if(s.op[z]!=NOP||(s.pend[z]>>d&1))return true; int e2=EX[__builtin_ctz(s.mk[z])][d]; z=NX[z][e2]; d=e2; if(z<0||s.seen[z][d]<0)return true; } return false; } return true; }
  if(s.op[T]>=0&&s.op[T]!=NOP&&(s.op[T]!=CH[p].op||!(s.hs[T]>>p&1)))return false; s.seen[T][e]=p; s.pend[T]|=1<<e; return true; }
static bool prop(S&s){ bool ch=true; while(ch){ ch=false; for(int Z=0;Z<nc;Z++)if(s.op[Z]>=0&&s.pend[Z])for(int d=0;d<8;d++)if(s.pend[Z]>>d&1){ int p=s.seen[Z][d]; if(s.op[Z]==HLT){s.pend[Z]&=~(1<<d);ch=true;continue;} int M=s.mk[Z],e=-1; bool uq=true; for(int x=M;x;x&=x-1){int ee=EX[__builtin_ctz(x)][d]; if(e<0)e=ee; else if(e!=ee){uq=false;break;}} if(!uq)continue; s.pend[Z]&=~(1<<d); ch=true;
      if(s.op[Z]==NOP){ if(!setSt(s,NX[Z][e],e,p,1))return false; } else { if(CH[p].f>=0&&!setSt(s,NX[Z][e],e,CH[p].f,0))return false; if(CH[p].r>=0&&!setSt(s,NX[Z][e^4],e^4,CH[p].r,0))return false; } } } return true; }
static inline bool okExit(const S&s,int Z,int e,int p,bool nop,bool nopOK){ if(nop)return accept(s,NX[Z][e],e,p,nopOK); if(CH[p].f>=0&&!accept(s,NX[Z][e],e,CH[p].f,nopOK))return false; if(CH[p].r>=0&&!accept(s,NX[Z][e^4],e^4,CH[p].r,nopOK))return false; return true; }
static bool mergeRec(S&s,int Z,int v,unsigned rest,bool nopOK){ if(!rest)return solve(s); int p=__builtin_ctz(rest); for(int d=0;d<8;d++){ if(s.seen[Z][d]>=0)continue; int e=EX[v][d]; if(!okExit(s,Z,e,p,false,nopOK)||!canNeut(s,Z,d,p,v,nopOK))continue; S t=s; t.seen[Z][d]=p; t.pend[Z]|=1<<d; ++nodes; if(mergeRec(t,Z,v,rest&(rest-1),nopOK))return true; if(abortF)return false; } return false; }
static bool solve(S&s){ if(++nodes>maxNodes){abortF=true;return false;}
  if(!prop(s))return false; int lb=LB(s.hosted); if(s.U<lb||s.U<LBK(s))return false; bool nopOK=s.U-1>=lb;
  int bz=-1,bcnt=1000; bool any=false;
  for(int Z=0;Z<nc;Z++)if(s.pend[Z]){ any=true; int d0=__builtin_ctz(s.pend[Z]); int p0=s.seen[Z][d0]; int cnt=0,bonus=0;
    if(s.op[Z]>=0){ int g=0; for(int x=s.mk[Z];x;x&=x-1)g|=1<<EX[__builtin_ctz(x)][d0]; for(;g;g&=g-1)if(okExit(s,Z,__builtin_ctz(g),p0,s.op[Z]==NOP,nopOK))cnt++; }
    else { bool same=true; for(int d=0;d<8;d++)if((s.pend[Z]>>d&1)&&CH[(int)s.seen[Z][d]].op!=CH[p0].op)same=false; if(same){ if(CH[p0].op==HLT)cnt=1; else for(int e=0;e<8;e++)if(okExit(s,Z,e,p0,false,nopOK))cnt++; unsigned a=opN[CH[p0].op],u=a&~s.hosted; if(u&(u-1))bonus=-2; else if((a&(a-1))&&u)bonus=2; } if(nopOK)cnt+=8; }
    if(!cnt)return false; cnt+=bonus; if(cnt<bcnt){bcnt=cnt;bz=Z;} }
  if(!any){ if(LB(s.hosted))return false; solS=s; return true; }
  int Z=bz,d0=__builtin_ctz(s.pend[Z]),p0=s.seen[Z][d0];
  if(s.op[Z]>=0){ int g[8]={0}; for(int x=s.mk[Z];x;x&=x-1){int w=__builtin_ctz(x);g[EX[w][d0]]|=1<<w;} for(int e=0;e<8;e++)if(g[e]&&okExit(s,Z,e,p0,s.op[Z]==NOP,nopOK)){ S t=s; t.mk[Z]=g[e]; if(solve(t))return true; if(abortF)return false; } return false; }
  bool same=true; unsigned P=0; for(int d=0;d<8;d++)if(s.pend[Z]>>d&1){ if(CH[(int)s.seen[Z][d]].op!=CH[p0].op)same=false; P|=1u<<s.seen[Z][d]; }
  if(same){ int o=CH[p0].op; unsigned all=opN[o];
    if(!(P&(P-1))){ unsigned h2=s.hosted|P; if(s.U-1>=LB(h2)){ S b=s; b.op[Z]=o; b.hs[Z]=P; b.hosted=h2; b.U--; bool nk=b.U-1>=LB(h2);
        if(o==HLT){ b.mk[Z]=1; if(solve(b))return true; if(abortF)return false; }
        else for(int e=0;e<8;e++){ if(!okExit(s,Z,e,p0,false,nk||nopOK))continue; int m=1<<e; for(int v=8;v<12;v++)if(EX[v][d0]==e&&canNeut(s,Z,d0,p0,v,nopOK))m|=1<<v; S t=b; t.mk[Z]=m; if(solve(t))return true; if(abortF)return false; } } }
    if(all&(all-1)){ for(unsigned sub=all;sub;sub=(sub-1)&all){ if((sub&P)!=P||!(sub&(sub-1)))continue; unsigned h2=s.hosted|sub; if(s.U-1<LB(h2))continue; bool nk=s.U-2>=LB(h2);
        for(int v=8;v<12;v++){ bool ok=true; for(int d=0;d<8&&ok;d++)if(s.pend[Z]>>d&1){ int p=s.seen[Z][d]; if(!okExit(s,Z,EX[v][d],p,false,nk||nopOK)||!canNeut(s,Z,d,p,v,nk||nopOK))ok=false; } if(!ok)continue; S t=s; t.op[Z]=o; t.hs[Z]=sub; t.hosted=h2; t.U--; t.mk[Z]=1<<v; if(mergeRec(t,Z,v,sub&~P,nk||nopOK))return true; if(abortF)return false; } } } }
  if(nopOK){ for(int e=0;e<8;e++){ if(!okExit(s,Z,e,p0,true,true))continue; int m=1<<e; for(int v=8;v<12;v++)if(EX[v][d0]==e)m|=1<<v; S t=s; t.op[Z]=NOP; t.hs[Z]=~0u; t.U--; t.mk[Z]=m; if(solve(t))return true; if(abortF)return false; } }
  return false; }
static string enc(int o,int w){static const int vi[]={0,2,13,17,4,6,8,12,1,18,20,19}; string z=ON[o];int cp=((z[0]&15)<<12)|((z[1]&63)<<6)|(z[2]&63);int b=cp-0xAC00;int L=b/588,T=b%28;cp=0xAC00+L*588+vi[w]*28+T;string r;r+=char(0xE0|cp>>12);r+=char(0x80|((cp>>6)&63));r+=char(0x80|(cp&63));return r;}
static string show(const S&s){ string r; for(int y=0;y<H_;y++){ if(y)r+="\n"; for(int x=0;x<L_[y];x++){int id=base_[y]+x; if(s.op[id]<0)r+="?"; else r+=enc(s.op[id],__builtin_ctz(s.mk[id])); } } return r; }
static void geom(const vector<int>&R){ H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);}
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; PR[i][ds].clear(); }
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++)if(NX[i][ds]>=0)PR[NX[i][ds]][ds].push_back(i); }
// 1 있음, 0 없음, 2 한도 초과. 출발은 (0,0)에서 아래로: 첫 줄이 비었으면 첫 칸이 있는 줄까지 지나간다 (= 0번 글자)
static int runShape(const vector<int>&R){ geom(R); S s; memset(&s,0,sizeof s); memset(s.op,-1,sizeof s.op); memset(s.seen,-1,sizeof s.seen); s.U=nc; s.seen[0][2]=0; s.pend[0]=4; bool ok=solve(s); bool a=abortF; abortF=false; return ok?1:a?2:0; }
static void setChart(const CN*c,int n){ NN=n; needAll=0; memset(opN,0,sizeof opN); for(auto&v:PD)v.clear(); for(int i=0;i<n;i++){ CH[i]=c[i]; needAll|=1ull<<c[i].op; opN[c[i].op]|=1u<<i; } for(int i=0;i<n;i++){ if(c[i].f>=0)PD[c[i].f].push_back({i,1}); if(c[i].r>=0)PD[c[i].r].push_back({i,0}); } }
static int selftest(int seed,int want){ mt19937 g(seed); int done=0,shared=0,nops=0,bad=0,ab=0; while(done<want){ int H=1+g()%4,n=6+g()%5; vector<int> R(H,0); R[0]=1; for(int i=1;i<n;i++)R[g()%H]++; geom(R); static const int pool[]={DUP,SUB,CMP,BR,ADD,SWP,MA,MN,SA,SN,RD,PRN}; int K=4+g()%8; double np=(g()%2)?0.3:0.6; vector<int> op(nc),w(nc); for(int i=0;i<nc;i++){ op[i]=(g()%100<12)?NOP:pool[g()%K]; w[i]=(g()%1000<np*1000)?8+g()%4:g()%8; }
  map<pair<int,int>,int> id; vector<pair<int,int>> st; bool okk=true; auto land=[&](int z,int d)->int{ int it=0; while(op[z]==NOP){ if(++it>200){okk=false;return -1;} int e=EX[w[z]][d]; z=NX[z][e]; d=e; } auto k=make_pair(z,d); if(!id.count(k)){id[k]=st.size();st.push_back(k);} return id[k]; };
  land(0,2); if(!okk)continue; vector<array<int,2>> E; for(size_t i=0;i<st.size()&&okk;i++){ auto[z,d]=st[i]; int e=EX[w[z]][d]; int a=land(NX[z][e],e); int b=okk?land(NX[z][e^4],e^4):-1; E.push_back({a,b}); } if(!okk)continue;
  int m=st.size(); if(m<5)continue; vector<int> cl(m); for(int i=0;i<m;i++)cl[i]=op[st[i].first]; int nk=0; for(int rep=0;rep<m+2;rep++){ map<array<int,3>,int> mp; vector<int> c2(m); for(int i=0;i<m;i++){array<int,3> key={cl[i],cl[E[i][0]],cl[E[i][1]]}; if(!mp.count(key)){int q=mp.size();mp[key]=q;} c2[i]=mp[key];} cl=c2; nk=mp.size(); }
  if(nk>30||nk<5)continue; vector<int> ren(nk,-1),rep; int q=0; for(int i=0;i<m;i++)if(ren[cl[i]]<0){ren[cl[i]]=q++;rep.push_back(i);} vector<CN> c(nk); for(int k=0;k<nk;k++){int i=rep[k]; c[k]={op[st[i].first],ren[cl[E[i][0]]],ren[cl[E[i][1]]]};} setChart(c.data(),nk);
  map<int,set<int>> hc; for(int i=0;i<m;i++)hc[st[i].first].insert(ren[cl[i]]); bool sh=false,nn=false; for(auto&x:hc)if(x.second.size()>1)sh=true; for(int i=0;i<nc;i++)if(op[i]==NOP)nn=true; shared+=sh; nops+=nn; maxNodes=nodes+20000000; int r=runShape(R); done++; if(r==2)ab++; else if(r!=1)bad++; }
 printf("격자 %d개 (글자 겸용 %d, ㅇ 포함 %d): 놓침 %d, 한도 초과 %d\n",done,shared,nops,bad,ab); return bad!=0; }
int main(int ac,char**av){ for(int w=0;w<12;w++)for(int d=0;d<8;d++)EX[w][d]=VF(w,d); string m=ac>1?av[1]:""; if(m=="selftest"&&ac>3)return selftest(atoi(av[2]),atoi(av[3])); setChart(CHART,23);
 if(m=="shape"&&ac>2){ vector<int> R; stringstream s(av[2]); string b; while(getline(s,b,','))R.push_back(stoi(b)); int r=runShape(R); printf("%s: %s, 탐색 상태 %llu\n",av[2],r?"있음":"없음",nodes); if(r==1)printf("%s\n",show(solS).c_str()); return 0; }
 if(m=="all"&&ac>3){ int H=atoi(av[2]),n=atoi(av[3]); vector<int> R(H); u64 cnt=0,found=0; auto t0=chrono::steady_clock::now(); function<void(int,int)> rec=[&](int i,int left){ if(i==H-1){ R[i]=left; cnt++; if(runShape(R)==1){ found++; for(int x:R)printf("%d ",x); printf(": 있음\n%s\n",show(solS).c_str()); fflush(stdout);} return; } for(int x=0;x<=left;x++){R[i]=x;rec(i+1,left-x);} }; rec(0,n); printf("줄 %d 글자 %d: 모양 %llu, 배치 %llu, 탐색 상태 %llu, %.1f초\n",H,n,cnt,found,nodes,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); return 0; }
 fprintf(stderr,"사용법은 파일 첫머리를 보라.\n"); return 1; }
