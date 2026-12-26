// 배치 찾기의 처음 판과, 격자 모양과 방향 표
#pragma once
#include "machine_step.h"
typedef unsigned int u32;
static unsigned char RELM_[8][8]; static int LV_[12][8]; static const int VI_[12]={0,2,13,17,4,6,8,12,1,18,20,19};
static void initLay(){ for(int v=0;v<12;v++)for(int e=0;e<8;e++)LV_[v][e]=v<8?v:v==11||(v==9&&(e&2))||(v==10&&!(e&2))?e^4:e; memset(RELM_,0,sizeof RELM_); for(int d=0;d<8;d++)for(int v=8;v<12;v++)RELM_[d][LV_[v][d]]|=1<<(v-8); }
struct Shape{ int H,N,W; int R[8],off[9]; unsigned char row[40],col[40]; short st[40][8]; /* next position cell index in one hop sequence */ };
// one hop from a position; positions outside rows are skipped immediately
static void mkShape(Shape&s,const vector<int>&R){ s.H=R.size(); s.N=0;s.W=0; for(int i=0;i<s.H;i++){s.R[i]=R[i];s.off[i]=s.N;for(int c=0;c<R[i];c++){s.row[s.N+c]=i;s.col[s.N+c]=c;}s.N+=R[i];s.W=max(s.W,R[i]);} for(int z=0;z<s.N;z++)for(int e=0;e<8;e++){ int r=s.row[z],c=s.col[z],d=e>>1,k=(e&1)+1; for(int it=0;it<50;it++){ if(d==0){c+=k;if(c>s.W)c=0;} else if(d==2){c-=k;if(c<0)c=max(0,s.R[r]-1);} else if(d==1){r+=k;if(r>=s.H){r=0;while(r<s.H&&c>=s.R[r])r++;if(r==s.H)r=0;}} else {r-=k;if(r<0){r=s.H-1;while(r>=0&&c>=s.R[r])r--;if(r<0)r=0;}} if(c<s.R[r])break; } s.st[z][e]=c<s.R[r]?s.off[r]+c:-1; } }
struct Lay{ int n; const signed char*op; u32 AT[32],AF[32]; bool hT[32],hF[32]; const Shape*S; int Lmax,Hmax,Mmax; signed char pos[32],ex[32]; unsigned char ent[32]; signed char cn[40][3]; unsigned char cc[40]; /*count; 255 hole*/ int L,holes,merges; u64 cnt,lim; int bestk; int fails; function<bool(const Lay&)> check; signed char cT[32],cF[32]; unsigned char perm[32][8]; void shuf(){ for(int p=0;p<32;p++){ for(int i=0;i<8;i++)perm[p][i]=i; for(int i=7;i>0;i--)swap(perm[p][i],perm[p][pick(i+1)]); } }
 // allowed relative-vowel mask of a cell
 inline unsigned cellMask(int z)const{ unsigned m=15; for(int i=0;i<cc[z];i++){ int u=cn[z][i]; if(ex[u]>=0)for(unsigned x=ent[u];x;x&=x-1)m&=RELM_[__builtin_ctz(x)][(int)ex[u]]; } return m; }
 // can node t be at cell a, entered in direction d
 inline bool can(int t,int a,int d)const{ int k=cc[a]; if(pos[t]>=0){ if(pos[t]!=a)return false; if(k==1)return true; if(ent[t]>>d&1)return true; for(int i=0;i<k;i++){int u=cn[a][i]; if(u!=t&&(ent[u]>>d&1))return false;} if(ex[t]>=0&&!(cellMask(a)&RELM_[d][(int)ex[t]]))return false; return true; }
  if(k==0)return L<Lmax; if(k>=3||merges>=Mmax)return false; int u=cn[a][0]; if(op[u]!=op[t]||op[t]==HLT)return false; for(int i=0;i<k;i++)if(ent[(int)cn[a][i]]>>d&1)return false; return cellMask(a)!=0; }
 inline u32 cand(u32 A,int a,int d)const{ u32 r=0; int k=cc[a]; if(k==0){ if(L>=Lmax)return 0; for(u32 q=A;q;q&=q-1){int t=__builtin_ctz(q); if(pos[t]<0)r|=1u<<t;} return r; } for(u32 q=A;q;q&=q-1){int t=__builtin_ctz(q); if((pos[t]==a||pos[t]<0)&&can(t,a,d))r|=1u<<t;} return r; }
 inline bool exitOK(int p,int z,int e)const{ if(cc[z]==1)return true; unsigned m=cellMask(z); for(unsigned x=ent[p];x;x&=x-1)m&=RELM_[__builtin_ctz(x)][e]; return m!=0; }
 // is there any landing for edge set A from z in direction e
 inline int landings(u32 A,int z,int e)const{ int c=0,h=holes; int y=z; for(int it=0;it<30;it++){ y=S->st[y][e]; if(y<0)return c; if(cc[y]==255)continue; if(cand(A,y,e))c++; if(cc[y])return c; if(h>=Hmax)return c; if(y==z)return c; h++; } return c; }
 inline int count(int p,int cap)const{ int z=pos[p],c=0; for(int e=0;e<8;e++){ if(!exitOK(p,z,e))continue; int x=1,y=1; if(hT[p]){x=landings(AT[p],z,e); if(!x)continue;} if(hF[p]){y=landings(AF[p],z,e^4); if(!y)continue;} c+=x*y; if(c>=cap)return c; } return c; }
 struct Un{ signed char t,cell; unsigned char oe; bool placed,merged; };
 inline bool enter(int t,int a,int d,Un&u){ u.t=t;u.cell=a;u.oe=ent[t];u.placed=u.merged=false; if(pos[t]<0){ u.placed=true; pos[t]=a; if(cc[a]){u.merged=true;merges++;} else L++; cn[a][cc[a]++]=t; } ent[t]|=1<<d; if(cc[a]>1&&!cellMask(a))return false; return true; }
 inline void undo(const Un&u){ int t=u.t; if(t<0)return; ent[t]=u.oe; if(u.placed){ pos[t]=-1; cc[(int)u.cell]--; if(u.merged)merges--; else L--; } }
 // follow an edge: enumerate landings, calling next()
 template<class F> bool follow(u32 A,int z,int e,signed char&ch,F next){ int mk[30],nm=0; int y=z; bool res=false; for(int it=0;it<30;it++){ y=S->st[y][e]; if(y<0)break; if(cc[y]==255)continue; for(u32 q=cand(A,y,e);q;q&=q-1){ int t=__builtin_ctz(q); Un u; if(!can(t,y,e))continue; bool g=enter(t,y,e,u); ch=t; if(g&&next())res=true; undo(u); if(res||cnt>lim)goto out; } if(cc[y]||holes>=Hmax)break; cc[y]=255; holes++; mk[nm++]=y; } out: while(nm){cc[mk[--nm]]=0;holes--;} return res; }
 bool rec(u32 done,int k){ if(++cnt>lim)return false; if(k>bestk)bestk=k; int bp=-1,bc=1<<20; for(int p=0;p<n;p++)if(!(done>>p&1)&&pos[p]>=0){ if(!hT[p]&&!hF[p]){bp=p;break;} int c=count(p,bc); if(!c)return false; if(c<bc){bc=c;bp=p;} } if(bp<0){ if(check(*this)){text=show();fL=L;return true;} if(++fails>300)cnt=lim+1; return false; } int p=bp,z=pos[p]; u32 nd=done|1u<<p; if(!hT[p]&&!hF[p]){ ex[p]=0; bool r=rec(nd,k+1); if(!r)ex[p]=-1; return r; }
  for(int e_=0;e_<8;e_++){ int e=perm[p][e_]; if(!exitOK(p,z,e))continue; if(hT[p]&&!landings(AT[p],z,e))continue; if(hF[p]&&!landings(AF[p],z,e^4))continue; ex[p]=e; bool r; if(cc[z]>1&&!cellMask(z)){ex[p]=-1;continue;}
   auto second=[&]{ return hF[p]?follow(AF[p],z,e^4,cF[p],[&]{return rec(nd,k+1);}):rec(nd,k+1); }; r=hT[p]?follow(AT[p],z,e,cT[p],second):second(); if(r)return true; ex[p]=-1; if(cnt>lim)return false; } return false; }
 string text; int fL=0; string enc(int o,int v)const{ int cp=aheui::letters(NAME[o])[0][0]; return aheui::utf8(cp+28*VI_[v]); }
 string show()const{ string s; int z=0; for(int r=0;r<S->H;r++){ if(r)s+="\n"; for(int c=0;c<S->R[r];c++,z++){ if(cc[z]==0||cc[z]==255){s+=" ";continue;} int u=cn[z][0]; if(cc[z]==1)s+=enc(op[u],ex[u]<0?0:ex[u]); else s+=enc(op[u],8+__builtin_ctz(cellMask(z))); } } return s; }
 int fit(const Shape&s,int Lm,int Hm,int Mm,u64 lm){ S=&s;Lmax=Lm;Hmax=Hm;Mmax=Mm;lim=lm;cnt=0;bestk=0;fails=0;L=holes=merges=0; memset(pos,-1,sizeof pos);memset(ex,-1,sizeof ex);memset(ent,0,sizeof ent);memset(cc,0,sizeof cc);memset(cT,-1,sizeof cT);memset(cF,-1,sizeof cF); shuf(); pos[0]=0;cn[0][0]=0;cc[0]=1;L=1;ent[0]=1<<2; return rec(0,0)?0:max(1,n-bestk); }
};
