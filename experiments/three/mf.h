// layout with up to M merged cells (two nodes of the same op in one cell, relative vowel), frontier search with a node limit
#pragma once
#include "../two/layq.h"
static unsigned char RELM[8][8]; // entry d, exit e -> mask of relative vowels (bit0 ㅐ, bit1 ㅡ, bit2 ㅣ, bit3 ㅢ)
static void initRel(){ memset(RELM,0,sizeof RELM); for(int d=0;d<8;d++){ bool vert=(d>>1)&1; RELM[d][d]=vert?(1|4):(1|2); RELM[d][d^4]=vert?(2|8):(4|8); } }
struct MF{ int n,M; const signed char*T,*F; const signed char*O; const Sh*S; signed char pos[40],o1[40],o2[40],ex[40]; unsigned char ent[40]; signed char pt[40]; /*partner*/ int left; u64 cnt,lim; int best;
 inline unsigned maskOf(int u,int e)const{ unsigned m=15; for(unsigned x=ent[u];x;x&=x-1)m&=RELM[__builtin_ctz(x)][e]; return m; }
 // relative-vowel mask of a merged cell from all expanded nodes in it
 inline unsigned cellMask(int u)const{ unsigned m=15; if(ex[u]>=0)m&=maskOf(u,ex[u]); int v=pt[u]; if(v>=0&&ex[v]>=0)m&=maskOf(v,ex[v]); return m; }
 // can node t be entered at cell a with direction d ?  0 no, 1 already there / free cell, 2 needs a merge
 inline int can(int t,int a,int d)const{ if(a<0)return 0; int p=pos[t]; if(p>=0){ if(p!=a)return 0; int v=pt[t]; if(v<0)return 1; if(ent[v]>>d&1)return 0; if(ent[t]>>d&1)return 1; if(ex[t]>=0&&!(cellMask(t)&RELM[d][ex[t]]))return 0; return 1; }
  if(o1[a]<0)return 1; if(left<=0||o2[a]>=0)return 0; int v=o1[a]; if(O[v]!=O[t]||O[t]==HLT)return 0; if(ent[v]>>d&1)return 0; if(ex[v]>=0&&!maskOf(v,ex[v]))return 0; return 2; }
 inline bool opt(int u,int z,int e)const{ int v=pt[u]; if(v>=0){ unsigned m=maskOf(u,e); if(ex[v]>=0)m&=maskOf(v,ex[v]); if(!m)return false; }
  int t=T[u],f=F[u],a=-1,b=-1; if(t>=0){a=S->NX[z][e]; if(!can(t,a,e))return false;} if(f>=0){b=S->NX[z][e^4]; if(!can(f,b,e^4))return false;} if(t>=0&&f>=0){ if(t==f){ if(a!=b)return false; } else if(a==b&&pos[t]<0&&pos[f]<0&&(left<=0||O[t]!=O[f]))return false; } return true; }
 struct Un{signed char node,cell; unsigned char oldent; bool placed,merged;};
 inline bool enter(int t,int a,int d,Un&u){ u.node=t;u.cell=a;u.oldent=ent[t];u.placed=u.merged=false; int k=can(t,a,d); if(!k)return false; if(pos[t]<0){ u.placed=true; pos[t]=a; if(k==2){ int v=o1[a]; u.merged=true; o2[a]=t; pt[t]=v; pt[v]=t; left--; } else o1[a]=t; } ent[t]|=1<<d; if(pt[t]>=0){ int v=pt[t]; if(ent[v]&ent[t])return false; if(!cellMask(t))return false; } return true; }
 inline void undo(const Un&u){ int t=u.node; if(t<0)return; ent[t]=u.oldent; if(u.placed){ pos[t]=-1; if(u.merged){ int v=pt[t]; o2[(int)u.cell]=-1; pt[t]=pt[v]=-1; left++; } else o1[(int)u.cell]=-1; } }
 bool rec(u64 done,int k){ if(++cnt>lim)return false; if(k>best)best=k; int bp=-1,bc=99; for(int p=0;p<n;p++)if(!(done>>p&1)&&pos[p]>=0){ if(T[p]<0&&F[p]<0){bp=p;bc=1;break;} int c=0; for(int e=0;e<8;e++)if(opt(p,pos[p],e))c++; if(c<bc){bc=c;bp=p;if(!c)return false;} } if(bp<0)return k==n; int p=bp,z=pos[p]; if(T[p]<0&&F[p]<0){ ex[p]=0; if(rec(done|1ull<<p,k+1))return true; ex[p]=-1; return false; }
  for(int e=0;e<8;e++){ if(!opt(p,z,e))continue; ex[p]=e; Un a,b; a.node=b.node=-1; bool g=true; if(T[p]>=0)g=enter(T[p],S->NX[z][e],e,a); if(g&&F[p]>=0)g=enter(F[p],S->NX[z][e^4],e^4,b); if(g&&rec(done|1ull<<p,k+1))return true; undo(b); undo(a); ex[p]=-1; if(cnt>lim)return false; } return false; }
 int fit(int n_,const signed char*o,const signed char*t,const signed char*f,const Sh&s,int M_,u64 L){ n=n_;O=o;T=t;F=f;S=&s;M=left=M_;lim=L;cnt=0;best=0; memset(pos,-1,sizeof pos);memset(o1,-1,sizeof o1);memset(o2,-1,sizeof o2);memset(ex,-1,sizeof ex);memset(pt,-1,sizeof pt);memset(ent,0,sizeof ent); pos[0]=0;o1[0]=0;ent[0]=4; bool k=rec(0,0); return k?0:max(1,n-best); }
 string show()const{ vector<string> c(S->n,"·"); for(int z=0;z<S->n;z++){ int u=o1[z]; if(u<0)continue; if(pt[u]>=0){ unsigned m=cellMask(u); c[z]=enc(O[u],8+__builtin_ctz(m)); } else c[z]=enc(O[u],ex[u]<0?0:ex[u]); } string r; int k=0; for(size_t y=0;y<S->R.size();y++){ if(y)r+="\n"; for(int x=0;x<S->R[y];x++)r+=c[k++]; } return r; }
};
