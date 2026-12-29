// 다 놓은 배치를 고쳐 가는 탐색(해설 9.3절)의 GPU판. 같은 소스를 CPU에서도 돌린다(시험용)
// 줄 하나가 배치 하나를 맡는다. 한 바퀴 = 흐름도 바꾸기(k_mutate) → 대신 갈 곳(k_alt) → 떼고 채우기(k_fill) → 시험과 받아들이기(k_accept), 가끔 온도 맞바꾸기(k_swap)
// 시험은 백준 판(-O2)의 규칙으로 한다. NL개가 한 묶음이고 같은 출발점에서 온도만 다르게 고친다(hop.h가 묶음마다 출발점을 정한다)
#ifdef GPU
#define FN __device__ inline
#define CONSTTAB __constant__
#else
#include <math.h>
#include <string.h>
#define FN static inline
#define CONSTTAB static const
#endif
typedef unsigned int u32; typedef signed char i8; typedef unsigned char u8; typedef unsigned short u16_;
enum { NM=32, NC=31, HM=8, CAP=30, MAXN=28, NTS=14, NTX=22 };
#ifndef NL
#define NL 16
#endif
// 명령: 0 방 1 빠 2 파 3 다 4 타 5 자 6 차 7 망 8 맣 9 하 10 발 11-14 사 산 삳 샇 15-18 싸 싼 싿 쌓
enum { RD,DUP,SWP,ADD,SUB,CMP,BR,PRN,PRC,HLT,K5,S0,S1,S2,S3,M0,M1,M2,M3,NOPS };
CONSTTAB u8 NEED[NOPS]={0,1,2,2,2,2,1,1,1,0,0,0,0,0,0,1,1,1,1};
CONSTTAB u8 PICKOP[32]={RD,K5,PRN,PRC,DUP,DUP,DUP,SWP,SWP,ADD,SUB,CMP,BR,S0,S0,S1,S2,M0,M0,M1,M1,M2,S2,S1,M2,S0,S3,M3,DUP,SWP,BR,M1};
struct Test{ short n,lim; short x[12],s[12]; };
struct Par{ float WL,WH,WE,Tlo,Thi,WD; int ET,target,maxbytes,nfound,round,probes,shapes; };
struct Chain{ i8 op[MAXN+1],yes[MAXN+1],no[MAXN+1],pos[MAXN+1],ex[MAXN+1],nv[MAXN+1]; i8 R[HM]; i8 n,H,L,h,rh,E,dn,dk; u32 rng; float cost,tf; }; // dn: 화살표 하나가 엉뚱한 곳에 닿아도 봐주는 노드(없으면 -1), dk: 그 갈래(0 성공, 1 실패)
struct Work{ i8 op[NM],yes[NM],no[NM],tag[NM]; u32 AT[NM],AF[NM]; i8 pos[NM],ex[NM],nv[NM],ty[NM],tn[NM],gy[NM],gn[NM]; i8 R[HM]; i8 n,H,ok,mut,dn,dk,fn,fk; };

FN u32 rnd(u32&s){ s^=s<<13; s^=s>>17; s^=s<<5; return s*2654435761u; }
FN int pick(u32&s,int n){ return (int)(((unsigned long long)rnd(s)*(unsigned long long)n)>>32); }
FN float uni(u32&s){ return (rnd(s)>>8)*(1.0f/16777216.0f); }
FN int popc(u32 x){
#ifdef GPU
 return __popc(x);
#else
 return __builtin_popcount(x);
#endif
}
FN int low(u32 x){
#ifdef GPU
 return __ffs(x)-1;
#else
 return __builtin_ctz(x);
#endif
}
// 방향 e = (오른쪽0 아래1 왼쪽2 위3)*2 + (두 칸이면 1). 방향을 정하지 않는 가운뎃소리 v: 0 ㅐ 1 ㅡ 2 ㅣ 3 ㅢ
FN int turn(int v,int d){ return v==3||(v==1&&(d&2))||(v==2&&!(d&2))?d^4:d; }

// 백준 판의 크기 규칙. 같은 스택으로 옮기면(산에서 싼) 적어 둔 크기만 1 줄고 값은 그대로 남는다.
// 최적화가 크기 검사를 남겨 둔 노드를 모은다(deadcode2). 검사가 지워진 노드는 적어 둔 크기를 보지 않는다
struct Judge{ u32 kept,seen; int known; const i8*gy,*gn; bool strict; }; // gy, gn: 쓰지 않는 갈래까지 채운 화살표. strict: 최적화가 지운 검사와 지운 명령(seen에 없는 노드) 때문에 멈추는 것까지 본다
FN bool lower(u32 a,u32 q){ for(int k=0;k<16;k+=4)if((q>>k&15)<(a>>k&15))return true; return false; }
FN u32 mins(u32 a,u32 q){ u32 m=0; for(int k=0;k<16;k+=4){ u32 x=a>>k&15,y=q>>k&15; m|=(x<y?x:y)<<k; } return m; }
FN u32 keptChecks(const i8*op,const i8*ys,const i8*no,u32&all){ u16_ mb[NM],mo[NM]; u32 kept=0,seen=0; u32 st[64]; int h=0,e=1; st[0]=0; // node | sel<<8 | sizes<<16 (4비트씩). 진짜와 같은 차례(먼저 넣은 것부터)로 본다
 while(h<e&&h<400){ u32 z=st[h++&63]; int i=z&255,s=z>>8&255; u32 q=z>>16; for(int g=0;g<200;g++){ const int o=op[i],k=4*s,need=NEED[o]; int w=q>>k&15;
   if(need){ if(kept>>i&1){ if(!lower(mb[i],q))break; } if(w<need){ mb[i]=(u16_)(kept>>i&1?mins(mb[i],q):q); kept|=1u<<i; if(no[i]>=0&&e-h<63)st[e++&63]=(u32)no[i]|(u32)s<<8|q<<16; } }
   int del=o==RD||o==K5||o==HLT||(o>=S0&&o<M0)?0:o==DUP||o==BR||o==PRN||o==PRC||o>=M0?1:2,add=o==RD||o==K5||o==ADD||o==SUB||o==CMP?1:o==DUP||o==SWP?2:0;
   if(seen>>i&1){ if((int)(mo[i]>>k&15)-w<=add-del&&!lower(mo[i],q))break; mo[i]=(u16_)mins(mo[i],q); } else { seen|=1u<<i; mo[i]=(u16_)q; }
   if(o==HLT)break; w=(w>del?w-del:0)+add; if(w>15)w=15; q=(q&~(15u<<k))|(u32)w<<k; if(o>=M0){ int d=4*(o-M0); if((q>>d&15)<15)q+=1u<<d; } else if(o>=S0)s=o-S0; else if(o==BR&&no[i]>=0&&e-h<63)st[e++&63]=(u32)no[i]|(u32)s<<8|q<<16;
   if(ys[i]<0)break; i=ys[i]; } }
 all=seen; return kept; }
// 흐름도를 시험 하나로 실행한다. uy, un에 지나간 갈래를 모은다
FN bool runT(const i8*op,const i8*ys,const i8*no,const Test&T,u32&uy,u32&un,Judge&J){
 short a[4][CAP]; int t[4]={0,0,0,0}; int sel=0,in=0,out=0,last=0,i=0,lim=T.lim,off=0; const int n=T.n;
 while(lim-->0){ const int o=op[i]; if(J.strict&&!(J.seen>>i&1))return false; const int top=t[sel]; bool ok=top>=NEED[o]; if(off&&ok?top-off<NEED[o]:!ok&&J.strict){ if(!J.known){J.kept=keptChecks(op,J.gy,J.gn,J.seen);J.known=1;} if(J.kept>>i&1)ok=false; else if(!ok)return false; } short*A=a[sel];
  if(ok){
   if(o>=M0){ int d=o-M0; int v=A[top-1]; t[sel]=top-1; if(t[d]>=CAP)return false; a[d][t[d]++]=(short)v; if(d==3)last=v; if(d==sel)off++; }
   else if(o>=S0){sel=o-S0;off=0;}
   else switch(o){
    case RD: case K5: case DUP: { int v; if(o==RD){ if(in>n)return false; v=in?T.x[in-1]:n; in++; } else if(o==K5)v=5; else v=sel==3?last:A[top-1]; if(top>=CAP)return false; A[top]=(short)v; t[sel]=top+1; if(sel==3)last=v; break; }
    case SWP: { short v=A[top-1]; A[top-1]=A[top-2]; A[top-2]=v; break; }
    case ADD: case SUB: case CMP: { int x=A[top-1],y=A[top-2]; int r=o==ADD?y+x:o==SUB?y-x:(y>=x); if(r>30000||r<-30000)return false; A[top-2]=(short)r; t[sel]=top-1; break; }
    case BR: t[sel]=top-1; ok=A[top-1]!=0; break;
    case PRN: if((out&1)||out>=2*n||T.s[out>>1]!=A[top-1])return false; out++; t[sel]=top-1; break;
    case PRC: if(!(out&1)||A[top-1]!=10)return false; out++; t[sel]=top-1; break;
    case HLT: return out==2*n&&(!top||!(A[top-1]&255));
   } }
  if(ok)uy|=1u<<i; else un|=1u<<i; i=ok?ys[i]:no[i]; if(i<0)return false; }
 return false; }
FN bool runAll(const i8*op,const i8*ys,const i8*no,const Test*T,int k,u32&uy,u32&un,bool strict=false,const i8*gy=0,const i8*gn=0){ Judge J; J.kept=0; J.known=0; J.strict=strict; J.gy=gy?gy:ys; J.gn=gn?gn:no; if(strict){ J.strict=false; if(!runT(op,ys,no,T[0],uy,un,J))return false; J.strict=true; J.kept=keptChecks(op,J.gy,J.gn,J.seen); J.known=1; } for(int j=0;j<k;j++)if(!runT(op,ys,no,T[j],uy,un,J))return false; return true; }

// 필수 글자 수(해설 9.2절). elig에 겸용할 수 있는 노드를 모은다
FN int essential(int n,const i8*op,const i8*ys,const i8*no,u32&elig){ i8 ind[NM],pr[NM]; for(int i=0;i<n;i++)ind[i]=0; ind[0]=1; for(int i=0;i<n;i++){ if(ys[i]>=0){ind[ys[i]]++;pr[ys[i]]=(i8)i;} if(no[i]>=0){ind[no[i]]++;pr[no[i]]=(i8)i;} } u8 k[NOPS]; for(int o=0;o<NOPS;o++)k[o]=0; elig=0; int s=0; for(int i=1;i<n;i++){ if(ind[i]!=1||op[i]==HLT)continue; if(ys[i]>=0&&no[i]>=0&&ys[i]!=pr[i]&&no[i]!=pr[i])continue; elig|=1u<<i; if(k[op[i]]++)s++; } return n-s; }

// 쓰지 않는 노드를 버리고 0번부터 닿는 차례로 번호를 다시 매긴다. id[옛 번호] = 새 번호
FN int renumber(int n,const i8*op,const i8*ys,const i8*no,u32 uy,u32 un,i8*id,i8*q){ for(int i=0;i<n;i++)id[i]=-1; int m=1; q[0]=0; id[0]=0; for(int k=0;k<m;k++){ int i=q[k]; if(op[i]==HLT)continue; if((uy>>i&1)&&id[ys[i]]<0){id[ys[i]]=(i8)m;q[m++]=ys[i];} if((un>>i&1)&&id[no[i]]<0){id[no[i]]=(i8)m;q[m++]=no[i];} } return m; }

/* ---------- 1. 흐름도 바꾸기 ---------- */
FN void mutate(const Chain&c,Work&w,const Test*T,const Par&P,u32&r){
 int n0=c.n; w.mut=0; w.dn=c.dn; w.dk=c.dk; w.n=(i8)n0; for(int i=0;i<n0;i++){ w.op[i]=c.op[i];w.yes[i]=c.yes[i];w.no[i]=c.no[i];w.tag[i]=(i8)i; }
 if(pick(r,10)>=7)return;
 i8 op[NM],ys[NM],no[NM],tg[NM];
 for(int tr=0;tr<40;tr++){ int n=n0; for(int i=0;i<n;i++){ op[i]=c.op[i]; ys[i]=c.yes[i]<0?(i8)i:c.yes[i]; no[i]=c.no[i]<0?(i8)i:c.no[i]; tg[i]=(i8)i; }
  for(int m=1+pick(r,3);m--;){ int i=pick(r,n),j=pick(r,n); i8*ar=pick(r,3)?&ys[i]:&no[i]; switch(pick(r,7)){
    case 0: case 1: *ar=(i8)j; break;
    case 2: if(op[i]!=HLT)op[i]=(i8)PICKOP[pick(r,32)]; break;
    case 3: if(n<NM-1){ tg[n]=-1; op[n]=(i8)PICKOP[pick(r,32)]; ys[n]=*ar; no[n]=pick(r,2)?*ar:(i8)n; *ar=(i8)n; n++; } break;
    case 4: *ar=pick(r,3)?ys[j]:no[j]; break;
    case 5: if(n<NM-1){ tg[n]=-1; op[n]=op[j]; ys[n]=ys[j]; no[n]=no[j]; *ar=(i8)n; n++; } break;
    case 6: if(op[i]!=HLT&&op[j]!=HLT){ i8 x=op[i];op[i]=op[j];op[j]=x; } break; } }
  u32 uy=0,un=0; if(!runAll(op,ys,no,T,NTS,uy,un,true))continue;
  i8 id[NM],q[NM]; int m=renumber(n,op,ys,no,uy,un,id,q); if(m>MAXN)continue;
  for(int k=0;k<m;k++){ int i=q[k]; w.op[k]=op[i]; w.tag[k]=tg[i]; w.yes[k]=op[i]!=HLT&&(uy>>i&1)?id[ys[i]]:(i8)-1; w.no[k]=op[i]!=HLT&&(un>>i&1)?id[no[i]]:(i8)-1; }
  // 하는 일이 같은 두 노드는 합친다
  for(bool go=true;go;){ go=false; for(int a=0;a<m&&!go;a++)for(int b=a+1;b<m&&!go;b++)if(w.op[a]==w.op[b]){ int y1=w.yes[a]==b?a:w.yes[a],y2=w.yes[b]==b?a:w.yes[b],n1=w.no[a]==b?a:w.no[a],n2=w.no[b]==b?a:w.no[b]; if((y1>=0&&y2>=0&&y1!=y2)||(n1>=0&&n2>=0&&n1!=n2))continue;
     if(w.tag[a]<0)w.tag[a]=w.tag[b]; w.yes[a]=(i8)(y1<0?y2:y1); w.no[a]=(i8)(n1<0?n2:n1); int l=m-1; for(int i=0;i<m;i++){ if(w.yes[i]==b)w.yes[i]=(i8)a; if(w.no[i]==b)w.no[i]=(i8)a; } if(b!=l){ w.op[b]=w.op[l];w.yes[b]=w.yes[l];w.no[b]=w.no[l];w.tag[b]=w.tag[l]; for(int i=0;i<l;i++){ if(w.yes[i]==l)w.yes[i]=(i8)b; if(w.no[i]==l)w.no[i]=(i8)b; } } m--; go=true; } }
  w.n=(i8)m; w.mut=1; w.dn=-1; if(c.dn>=0)for(int k=0;k<m;k++)if(w.tag[k]==c.dn&&(c.dk?w.no[k]:w.yes[k])>=0)w.dn=(i8)k; return; } }

/* ---------- 2. 화살표마다 대신 갈 수 있는 곳 ---------- */
FN void alternatives(Work&w,const Test*T){ int n=w.n; for(int i=0;i<n;i++){ for(int f=0;f<2;f++){ i8*ar=f?w.no:w.yes; int t0=ar[i]; u32 m=0; if(t0>=0){ m=1u<<t0; for(int t=0;t<n;t++)if(t!=t0){ ar[i]=(i8)t; u32 a=0,b=0; if(runAll(w.op,w.yes,w.no,T,NTS,a,b))m|=1u<<t; } ar[i]=(i8)t0; } if(f)w.AF[i]=m; else w.AT[i]=m; } } }

/* ---------- 3. 떼고 채우기 ---------- */
struct Grid{ i8 st[NC][8]; int N; };
FN void mkGrid(Grid&g,const i8*R,int H){ int off[HM+1],W=0; off[0]=0; for(int i=0;i<H;i++){ off[i+1]=off[i]+R[i]; if(R[i]>W)W=R[i]; } g.N=off[H]; for(int z=0,r0=0;z<g.N;z++){ while(z>=off[r0+1])r0++; int c0=z-off[r0]; for(int e=0;e<8;e++){ int r=r0,c=c0,d=e>>1,k=(e&1)+1; int res=-1; for(int it=0;it<40;it++){ if(d==0){c+=k;if(c>W)c=0;} else if(d==2){c-=k;if(c<0)c=R[r]>0?R[r]-1:0;} else if(d==1){r+=k;if(r>=H){r=0;while(r<H&&c>=R[r])r++;if(r==H)r=0;}} else {r-=k;if(r<0){r=H-1;while(r>=0&&c>=R[r])r--;if(r<0)r=0;}} if(c<R[r]){res=off[r]+c;break;} } g.st[z][e]=(i8)res; } } }
// 지금 놓인 모습. cell: -1 빈칸, 0.. 노드, 32+묶음. gv 묶음의 가운뎃소리
struct Lay{ i8 pos[NM],ex[NM]; i8 cell[NC]; i8 gid[NM]; u32 gm[8]; i8 gp[8],gv[8]; u32 un; };
FN int nodeAt(const Lay&L,int c,int d){ int x=L.cell[c]; if(x<32)return x; int g=x-32,e=turn(L.gv[g],d); for(u32 q=L.gm[g]&~L.un;q;q&=q-1){ int u=low(q); if(L.ex[u]==e)return u; } return -1; }
// p에서 e로 나갔을 때: 돌려주는 값 -1 이미 맞다(to에 닿은 노드), 0 막혔다, 그 밖에는 고를 수 있는 수. want>=0이면 그 번째 선택(칸 oc, 노드 ot)
FN int arrow(const Grid&g,const Lay&L,int p,int e,u32 A,int want,int&oc,int&ot){ int y=L.pos[p],k=0; u32 fr=A&L.un; for(u32 q=fr;q;q&=q-1){ int t=low(q); if(L.gid[t]>=0&&L.gp[L.gid[t]]>=0)fr&=~(1u<<t); } int nf=popc(fr);
 for(int it=0;it<16;it++){ y=g.st[y][e]; if(y<0)break; if(L.cell[y]!=-1){ int t=nodeAt(L,y,e); if(t>=0){ if(A>>t&1){ if(want<0){ot=t;return -1;} } } else { u32 q=A&L.un&L.gm[L.cell[y]-32]; int c=popc(q); if(want>=0&&want-k<c&&want>=k){ for(int z=want-k;z--;)q&=q-1; oc=y;ot=low(q);return 1; } k+=c; } break; }
  if(nf){ if(want>=0&&want-k<nf&&want>=k){ u32 q=fr; for(int z=want-k;z--;)q&=q-1; oc=y; ot=low(q); return 1; } k+=nf; } }
 return k; }
FN void put(Lay&L,int c,int t,int d,u32&r){ L.un&=~(1u<<t); L.pos[t]=(i8)c; int g=L.gid[t]; if(g<0){ L.cell[c]=(i8)t; L.ex[t]=-1; return; } if(L.gp[g]<0){ L.gp[g]=(i8)c; L.gv[g]=(i8)pick(r,4); L.cell[c]=(i8)(32+g); } L.ex[t]=(i8)turn(L.gv[g],d); }
// 가장 선택이 적은 곳부터 아무렇게나 고르고, 막히면 그만둔다
FN bool probe(const Work&w,const Grid&g,Lay&L,u32 ay,u32 an,u32&r){ const int n=w.n; int oc=0,ot=0; for(int step=0;step<40;step++){ int bp=-1,bk=0,bc=1<<20; for(int p=0;p<n;p++){ if(L.un>>p&1)continue; if(!(ay>>p&1)&&!(an>>p&1)){ if(L.ex[p]<0)L.ex[p]=0; continue; }
    if(L.ex[p]<0){ int c=0; for(int e=0;e<8;e++){ int a=(ay>>p&1)?arrow(g,L,p,e,w.AT[p],-1,oc,ot):1; if(!a)continue; int b=(an>>p&1)?arrow(g,L,p,e^4,w.AF[p],-1,oc,ot):1; if(b)c++; } if(!c)return false; if(c<bc){bc=c;bp=p;bk=2;} }
    else { if((ay>>p&1)){ int a=arrow(g,L,p,L.ex[p],w.AT[p],-1,oc,ot); if(!a)return false; if(a>0&&a<bc){bc=a;bp=p;bk=0;} } if((an>>p&1)){ int b=arrow(g,L,p,L.ex[p]^4,w.AF[p],-1,oc,ot); if(!b)return false; if(b>0&&b<bc){bc=b;bp=p;bk=1;} } } }
  if(bp<0){ int d0=nodeAt(L,0,2); return d0==0; }
  int k=pick(r,bc); if(bk==2){ for(int e=0;e<8;e++){ int a=(ay>>bp&1)?arrow(g,L,bp,e,w.AT[bp],-1,oc,ot):1; if(!a)continue; int b=(an>>bp&1)?arrow(g,L,bp,e^4,w.AF[bp],-1,oc,ot):1; if(b&&!k--){L.ex[bp]=(i8)e;break;} } }
  else { int e=bk?L.ex[bp]^4:L.ex[bp]; arrow(g,L,bp,e,bk?w.AF[bp]:w.AT[bp],k,oc,ot); put(L,oc,ot,e,r); } }
 return false; }

FN float costOf(const Par&P,int L,int h,int H){ return P.WL*L+P.WH*h+(H-1); }
FN void fill(const Chain&c,Work&w,const Par&P,float T,u32&r){ w.ok=0; const int n=w.n; u32 elg; int E=essential(n,w.op,w.yes,w.no,elg); float ec=E>P.ET?P.WE*(E-P.ET):0;
 for(int sh=0;sh<P.shapes;sh++){ int x=pick(r,20); int dL=x<7?-1:x<17?0:1; x=pick(r,8); int dh=x<2?-1:x<6?0:x<8?1:2; int Lt=c.L+dL,h=c.h+dh; if(h<0)h=0; int H=c.H; if(n<Lt||Lt+h>NC||Lt<P.target-1)continue;
  i8 R[HM],rr[NM],cc[NM]; for(int i=0;i<H;i++)R[i]=c.R[i]; { int off[HM+1]; off[0]=0; for(int i=0;i<H;i++)off[i+1]=off[i]+c.R[i]; for(int i=0;i<n;i++){ int t=w.tag[i]; if(t<0){rr[i]=-1;cc[i]=0;continue;} int z=c.pos[t],a=0; while(z>=off[a+1])a++; rr[i]=(i8)a;cc[i]=(i8)(z-off[a]); } }
  if(!pick(r,9)){ int z=pick(r,3); if(z==0&&H>3){ int a=pick(r,H); for(int k=0;k<6&&R[a]>3;k++)a=pick(r,H); if(R[a]<=4){ for(int i=0;i<n;i++){ if(rr[i]==a)rr[i]=-1; else if(rr[i]>a)rr[i]--; } for(int i=a;i+1<H;i++)R[i]=R[i+1]; H--; } }
   else if(z==1&&H<HM-1){ int a=pick(r,H+1); for(int i=0;i<n;i++)if(rr[i]>=a)rr[i]++; for(int i=H;i>a;i--)R[i]=R[i-1]; R[a]=(i8)(1+pick(r,2)); H++; }
   else if(z==2){ int a=pick(r,H),b=pick(r,H); i8 q=R[a];R[a]=R[b];R[b]=q; for(int i=0;i<n;i++){ if(rr[i]==a)rr[i]=(i8)b; else if(rr[i]==b)rr[i]=(i8)a; } } }
  int d=Lt+h; for(int i=0;i<H;i++)d-=R[i]; int ex=pick(r,7)?0:1; for(int g=0;g<40&&(d||ex);g++){ bool del=d<0||(d==0&&ex); int a=pick(r,H); bool s=pick(r,4)!=0; if(del){ if(R[a]<=1)continue; int b=pick(r,R[a]); R[a]--; for(int i=0;i<n;i++)if(rr[i]==a){ if(cc[i]==b)rr[i]=-1; else if(s&&cc[i]>b)cc[i]--; else if(!s&&cc[i]>=R[a])rr[i]=-1; } d++; if(d==1)ex=0; } else { int b=s?pick(r,R[a]+1):R[a]; R[a]++; for(int i=0;i<n;i++)if(rr[i]==a&&cc[i]>=b)cc[i]++; d--; } } if(d)continue; { int s=0; for(int i=0;i<H;i++)s+=R[i]; if(s>NC)continue; }
  int dn=w.dn,dk=w.dk,od=-1; if(P.WD>0){ int z=pick(r,20); if(dn>=0){ if(z<9){od=dn;dn=-1;} else if(z<12){od=dn;dn=-2;} } else if(z<4)dn=-2; if(dn==-2){ dn=-1; for(int t=0;t<12;t++){ int a=pick(r,n),k=pick(r,2); if((k?w.no[a]:w.yes[a])>=0){dn=a;dk=k;break;} } } } else dn=-1;
  float nc=(dn>=0?P.WD:0)+costOf(P,Lt,h-(c.h-c.rh)>0?h-(c.h-c.rh):0,H)+ec; if(nc>c.cost+8*T)continue;
  Grid g; mkGrid(g,R,H); int off[HM+1]; off[0]=0; for(int i=0;i<H;i++)off[i+1]=off[i]+R[i];
  i8 cell[NM]; u32 torn=0; for(int i=0;i<n;i++){ cell[i]=rr[i]<0?(i8)-1:(i8)(off[rr[i]]+cc[i]); if(cell[i]<0)torn|=1u<<i; } if(cell[0]!=0){ for(int i=1;i<n;i++)if(cell[i]==0){cell[i]=-1;torn|=1u<<i;} cell[0]=0; }
  // 묶음: 같은 칸에 있던 노드. 글자 수에 맞게 풀거나 새로 묶는다
  i8 gid[NM]; int M=0; for(int i=0;i<n;i++){ gid[i]=(i8)i; if(torn>>i&1)continue; for(int j=0;j<i;j++)if(!(torn>>j&1)&&cell[j]==cell[i]){ if(w.op[i]==w.op[j]){gid[i]=gid[j];M++;} else torn|=1u<<i; break; } }
  int need=n-Lt; for(int gd=0;M>need&&gd<60;gd++){ int i=pick(r,n),k=0,o=gid[i],f=-1; for(int j=0;j<n;j++)if(gid[j]==o){k++; if(j!=i&&f<0)f=j;} if(k<2)continue; gid[i]=(i8)i; for(int j=0;j<n;j++)if(j!=i&&gid[j]==o)gid[j]=(i8)f; torn|=1u<<i; M--; }
  for(int gd=0;M<need&&gd<600;gd++){ int a=pick(r,n),b=pick(r,n); if(a==b||w.op[a]!=w.op[b]||w.op[a]==HLT||gid[a]==gid[b])continue; if(!((elg>>a&1)&&(elg>>b&1))&&pick(r,40))continue; int x1=gid[a]<gid[b]?gid[a]:gid[b],x2=gid[a]^gid[b]^x1,k=0; for(int j=0;j<n;j++)k+=gid[j]==x1||gid[j]==x2; if(k>4)continue; for(int j=0;j<n;j++)if(gid[j]==x2)gid[j]=(i8)x1; torn|=1u<<b; if(pick(r,2))torn|=1u<<a; M++; } if(M!=need)continue;
  { int k=3+pick(r,9); if(pick(r,2)){ int i=pick(r,n); for(int t=0;t<k;t++){ torn|=1u<<i; int j=pick(r,2)?(w.yes[i]>=0?w.yes[i]:w.no[i]):-1; if(j<0)for(int z=0;z<16;z++){ int p=pick(r,n); if(w.yes[p]==i||w.no[p]==i){j=p;break;} } i=j<0?pick(r,n):j; } } else for(int t=0;t<k;t++)torn|=1u<<pick(r,n); }
  if(od>=0){ torn|=1u<<od; int t=w.dk?w.no[od]:w.yes[od]; if(t>=0&&pick(r,2))torn|=1u<<t; }
  Lay B; B.un=torn&~1u; for(int i=0;i<NC;i++)B.cell[i]=-1; int ng=0; bool bad=false; for(int i=0;i<n;i++)B.gid[i]=-1; for(int i=0;i<n;i++){ int k=0; u32 m=0; for(int j=0;j<n;j++)if(gid[j]==i){k++;m|=1u<<j;} if(k<2)continue; if(ng>=8){bad=true;break;} B.gm[ng]=m; B.gp[ng]=-1; B.gv[ng]=0; for(u32 q=m;q;q&=q-1)B.gid[low(q)]=(i8)ng; ng++; } if(bad)continue;
  for(int i=0;i<n;i++){ if(B.un>>i&1){B.pos[i]=-1;B.ex[i]=-1;continue;} int t=w.tag[i]; B.pos[i]=cell[i]; bool keep=!(torn>>i&1)&&t>=0&&pick(r,9); B.ex[i]=keep?c.ex[t]:(i8)-1; int gg=B.gid[i]; if(gg>=0){ int v=t>=0?c.nv[t]:-1; if(B.gp[gg]>=0){ if(cell[i]!=B.gp[gg]){ if(i==0)bad=true; else {B.un|=1u<<i;B.pos[i]=-1;B.ex[i]=-1;} continue; } if(v!=B.gv[gg]||t<0){ if(i==0)bad=true; else {B.un|=1u<<i;B.pos[i]=-1;B.ex[i]=-1;} continue; } B.ex[i]=c.ex[t]; } else { B.gp[gg]=cell[i]; if(v>=0&&t>=0){B.gv[gg]=(i8)v;B.ex[i]=c.ex[t];} else if(i==0){B.gv[gg]=(i8)pick(r,4);B.ex[i]=(i8)turn(B.gv[gg],2);} else {B.gp[gg]=-1;B.un|=1u<<i;B.pos[i]=-1;B.ex[i]=-1;continue;} B.cell[cell[i]]=(i8)(32+gg); } }
   else { if(t>=0&&c.nv[t]>=0)B.ex[i]=-1; if(B.cell[cell[i]]!=-1){ if(i==0)bad=true; B.un|=1u<<i;B.pos[i]=-1;B.ex[i]=-1; } else B.cell[cell[i]]=(i8)i; } } if(bad)continue;
  u32 ay=0,an=0; for(int i=0;i<n;i++){ if(w.yes[i]>=0)ay|=1u<<i; if(w.no[i]>=0)an|=1u<<i; } int dt=-1; if(dn>=0){ if(dk){an&=~(1u<<dn);dt=w.no[dn];} else {ay&=~(1u<<dn);dt=w.yes[dn];} }
  for(int pr=0;pr<P.probes;pr++){ Lay L=B; if(!probe(w,g,L,ay,an,r))continue; if(dt>=0&&(L.un>>dt&1))continue; bool same=!w.mut&&H==c.H&&!L.un&&dn==c.dn&&(dn<0||dk==c.dk); for(int i=0;same&&i<H;i++)same=R[i]==c.R[i]; for(int i=0;same&&i<n;i++)same=L.pos[i]==c.pos[w.tag[i]]&&(L.ex[i]==c.ex[w.tag[i]]||w.op[i]==HLT); if(same)continue;
   int oc,ot; for(int i=0;i<n;i++){ w.pos[i]=L.pos[i]; w.ex[i]=L.ex[i]; w.nv[i]=B.gid[i]>=0&&!(L.un>>i&1)?L.gv[(int)B.gid[i]]:(i8)-1; w.ty[i]=w.tn[i]=w.gy[i]=w.gn[i]=-1; if(L.un>>i&1)continue; { u32 al=(n<32?(1u<<n)-1:~0u)&~L.un; if(w.op[i]!=HLT&&arrow(g,L,i,L.ex[i],al,-1,oc,ot)==-1)w.gy[i]=(i8)ot; if(NEED[w.op[i]]&&arrow(g,L,i,L.ex[i]^4,al,-1,oc,ot)==-1)w.gn[i]=(i8)ot; } if(w.yes[i]>=0){ if(arrow(g,L,i,L.ex[i],w.AT[i],-1,oc,ot)==-1)w.ty[i]=(i8)ot; } if(w.no[i]>=0){ if(arrow(g,L,i,L.ex[i]^4,w.AF[i],-1,oc,ot)==-1)w.tn[i]=(i8)ot; } } w.fn=(i8)dn; w.fk=(i8)dk; if(dn>=0){ if((dk?w.tn[dn]:w.ty[dn])>=0)w.fn=-1; else if(dk)w.tn[dn]=(i8)dt; else w.ty[dn]=(i8)dt; } for(int i=0;i<H;i++)w.R[i]=R[i]; w.H=(i8)H; w.ok=1; return; } } }

// 놓인 배치에서 쓰지 않는 갈래가 어디에 닿는지 채운다
FN void allArrows(const Chain&c,i8*gy,i8*gn){ Grid g; mkGrid(g,c.R,c.H); Lay L; const int n=c.n; L.un=0; for(int i=0;i<NC;i++)L.cell[i]=-1; int ng=0; for(int i=0;i<n;i++){ L.pos[i]=c.pos[i]; L.ex[i]=c.ex[i]; L.gid[i]=-1; } for(int i=0;i<n;i++){ int z=c.pos[i]; if(c.nv[i]<0){ L.cell[z]=(i8)i; continue; } int k=-1; for(int j=0;j<ng;j++)if(L.gp[j]==z)k=j; if(k<0){ if(ng>=8)continue; k=ng++; L.gp[k]=(i8)z; L.gv[k]=c.nv[i]; L.gm[k]=0; L.cell[z]=(i8)(32+k); } L.gm[k]|=1u<<i; L.gid[i]=(i8)k; } u32 al=(n<32?(1u<<n)-1:~0u); int oc,ot; for(int i=0;i<n;i++){ gy[i]=c.yes[i]; gn[i]=c.no[i]; if(c.op[i]==HLT)continue; if(gy[i]<0&&arrow(g,L,i,c.ex[i],al,-1,oc,ot)==-1)gy[i]=(i8)ot; if(gn[i]<0&&NEED[c.op[i]]&&arrow(g,L,i,c.ex[i]^4,al,-1,oc,ot)==-1)gn[i]=(i8)ot; } }

/* ---------- 4. 시험하고 받아들이기 ---------- */
FN int bytesOf(const Chain&c){ return 3*c.L+c.rh+c.H-1; }
FN bool accept(Chain&c,Work&w,const Test*T,const Par&P,float Tm,u32&r){ if(!w.ok)return false; u32 uy=0,un=0; int n=w.n; if(!runAll(w.op,w.ty,w.tn,T,NTX,uy,un,true,w.gy,w.gn))return false; i8 id[NM],q[NM]; int m=renumber(n,w.op,w.ty,w.tn,uy,un,id,q); if(m>MAXN)return false; Chain d; d.n=(i8)m; for(int k=0;k<m;k++){ int i=q[k]; d.op[k]=w.op[i]; d.yes[k]=w.op[i]!=HLT&&(uy>>i&1)?id[w.ty[i]]:(i8)-1; d.no[k]=w.op[i]!=HLT&&(un>>i&1)?id[w.tn[i]]:(i8)-1; d.pos[k]=w.pos[i]; d.ex[k]=w.ex[i]; d.nv[k]=w.nv[i]; }
 // 혼자 남은 겸용 글자는 방향을 정한 글자로 바꾼다
 for(int k=0;k<m;k++)if(d.nv[k]>=0){ bool al=true; for(int j=0;j<m;j++)if(j!=k&&d.pos[j]==d.pos[k])al=false; if(al)d.nv[k]=-1; }
 d.H=w.H; int N=0; for(int i=0;i<HM;i++){ d.R[i]=i<w.H?w.R[i]:(i8)0; N+=d.R[i]; } u32 oc=0; for(int k=0;k<m;k++)oc|=1u<<d.pos[k]; d.L=(i8)popc(oc); d.h=(i8)(N-d.L); int rh=0,z=0; for(int a=0;a<d.H;a++){ int k=0; for(int i=0;i<d.R[a];i++)k+=oc>>(z+i)&1; if(k||a==0||a+1==d.H)rh+=d.R[a]-k; z+=d.R[a]; } d.rh=(i8)rh; u32 el; d.E=(i8)essential(m,d.op,d.yes,d.no,el); d.dn=-1; d.dk=w.fk; if(w.fn>=0&&id[w.fn]>=0&&(w.fk?d.no[id[w.fn]]:d.yes[id[w.fn]])>=0)d.dn=id[w.fn]; d.cost=(d.dn>=0?P.WD:0)+costOf(P,d.L,rh,d.H)+(d.E>P.ET?P.WE*(d.E-P.ET):0); if(d.cost>c.cost&&uni(r)>=expf((c.cost-d.cost)/Tm))return false; d.rng=r; d.tf=c.tf; c=d;
 // 대신 갈 곳 표는 새 번호로 옮겨 다음 번에 다시 쓴다(받아들일 때 늘 시험하므로 조금 낡아도 틀리지 않는다)
 u32 at[NM],af[NM]; for(int k=0;k<m;k++){ int i=q[k]; u32 a=0,b=0; for(u32 z=w.AT[i];z;z&=z-1){int t=id[low(z)]; if(t>=0)a|=1u<<t;} for(u32 z=w.AF[i];z;z&=z-1){int t=id[low(z)]; if(t>=0)b|=1u<<t;} at[k]=a;af[k]=b; } w.n=(i8)m; w.mut=0; w.ok=0; w.dn=d.dn; w.dk=d.dk; for(int k=0;k<m;k++){ w.op[k]=d.op[k];w.yes[k]=d.yes[k];w.no[k]=d.no[k];w.tag[k]=(i8)k; w.AT[k]=d.yes[k]<0?0:at[k]|1u<<d.yes[k]; w.AF[k]=d.no[k]<0?0:af[k]|1u<<d.no[k]; } return true; }
FN float tempOf(const Par&P,int i){ return P.Tlo*powf(P.Thi/P.Tlo,(float)(i%NL)/(NL-1)); }

#ifdef GPU
extern "C" {
__global__ void k_mutate(Chain*c,Work*w,const Test*T,const Par*P,int n){ int i=blockIdx.x*blockDim.x+threadIdx.x; if(i<n){ u32 r=c[i].rng; Work a; mutate(c[i],a,T,*P,r); w[i]=a; c[i].rng=r; } }
__global__ void k_alt(Work*w,const Test*T,int n){ int i=blockIdx.x*blockDim.x+threadIdx.x; if(i<n){ Work a=w[i]; alternatives(a,T); w[i]=a; } }
__global__ void k_fill(Chain*c,Work*w,const Par*P,int n){ int i=blockIdx.x*blockDim.x+threadIdx.x; if(i<n){ u32 r=c[i].rng; Chain d=c[i]; Work a=w[i]; fill(d,a,*P,tempOf(*P,i)*d.tf,r); w[i]=a; c[i].rng=r; } }
__global__ void k_accept(Chain*c,Work*w,const Test*T,const Par*P,int n,Chain*found,int*cnt,int*stat){ int i=blockIdx.x*blockDim.x+threadIdx.x; if(i<n){ u32 r=c[i].rng; Chain d=c[i]; Work a=w[i]; if(a.ok)atomicAdd(&stat[0],1); bool ok=accept(d,a,T,*P,tempOf(*P,i)*d.tf,r); d.rng=r; c[i]=d; w[i]=a; if(ok){ atomicAdd(&stat[1],1); if(d.dn<0&&(d.L<=P->target||bytesOf(d)<=P->maxbytes)){ int k=atomicAdd(cnt,1); if(k<P->nfound)found[k]=d; } } } }
__global__ void k_swap(Chain*c,const Par*P,int n,int phase){ int i=(blockIdx.x*blockDim.x+threadIdx.x)*2+phase; if(i+1<n&&(i%NL)!=NL-1){ Chain a=c[i],b=c[i+1]; u32 r=a.rng; float d=(1/tempOf(*P,i)-1/tempOf(*P,i+1))/a.tf*(a.cost-b.cost); if(d>=0||uni(r)<expf(d)){ u32 s=b.rng; a.rng=s; b.rng=r; c[i]=b; c[i+1]=a; } else c[i].rng=r; } }
__global__ void k_sizes(int*o){ if(blockIdx.x==0&&threadIdx.x==0){ o[0]=sizeof(Chain);o[1]=sizeof(Work);o[2]=sizeof(Test);o[3]=sizeof(Par); } }
}
#endif
