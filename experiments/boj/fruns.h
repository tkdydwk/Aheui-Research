// strict evaluator: a move onto the selected storage is not allowed (then all rpaheui versions agree)
#pragma once
#include "frunb.h"
static inline bool frunS(const FP&g,const FT&t,int lim){ int e[5]={0,0,0,0,0},b3=0; ll last=0; int sel=0,pc=0,rd=-1,out=0; bool sep=true; const int N=t.N; ll*d=fd[0];
 for(;;){ if(--lim<0)return false; const int op=g.o[pc]; int&E=e[sel]; const int h=sel==3?E-b3:E; if(h<need[op]){pc=g.r[pc];continue;} if(E>500)return false;
  if(__builtin_expect(sel!=3,1)){ switch(op){
   case RD: if(rd>=N)return false; d[E++]=last= sel==4?(rd<0?N:t.v[rd]):last; d[E-1]=rd<0?N:t.v[rd]; rd++; break;
   case DUP: d[E]=sel==4?last:d[E-1]; E++; break; case SWP:{ll x=d[E-1];d[E-1]=d[E-2];d[E-2]=x;break;} case POP:E--;break;
   case P0:d[E++]=0;if(sel==4)last=0;break;case P2:d[E++]=2;if(sel==4)last=2;break;case P3:d[E++]=3;if(sel==4)last=3;break;case P9:d[E++]=9;if(sel==4)last=9;break;case P4:case P5:case P6:case P7:case P8:d[E++]=op-P4+4;if(sel==4)last=op-P4+4;break;
   case ADD:E--;d[E-1]+=d[E];if(llabs(d[E-1])>(1ll<<40))return false;break;case SUB:E--;d[E-1]-=d[E];if(llabs(d[E-1])>(1ll<<40))return false;break;case CMP:E--;d[E-1]=d[E-1]>=d[E];break;
   case MUL:E--;if(llabs(d[E-1])>(1<<20)||llabs(d[E])>(1<<20))return false;d[E-1]*=d[E];break;
   case DIV:case MOD:{E--;ll y=d[E],v=d[E-1];if(!y)return false;ll q=v/y,m=v%y;if(m&&((m<0)!=(y<0))){q--;m+=y;}d[E-1]=op==DIV?q:m;break;}
   case BR:if(d[--E]==0){pc=g.r[pc];continue;}break;
   case S0:case S1:case S2:case SQ:case SP:sel=op-S0;d=fd[sel];break;
   case M0:case M1:case M2:case MQ:case MP:{ll v=d[--E];int k=op-M0;if(k==sel)return false;fd[k][e[k]++]=v;if(k==4)last=v;if(e[k]>500)return false;break;}
   case PRN:if(!sep||out>=N||d[E-1]!=t.s[out])return false;E--;out++;sep=false;break;
   case PRC:if(sep||d[E-1]!=10)return false;E--;sep=true;break;
   case HLT:return out==N&&(E==0||(d[E-1]&255)==0); case NOP:break;} }
  else { switch(op){
   case RD: if(rd>=N)return false; d[E++]=rd<0?N:t.v[rd]; rd++; break;
   case DUP: if(b3>0){b3--;d[b3]=d[b3+1];} else {for(int i=E;i>b3;i--)d[i]=d[i-1];E++;} break; case SWP:{ll x=d[b3];d[b3]=d[b3+1];d[b3+1]=x;break;} case POP:b3++;break;
   case P0:d[E++]=0;break;case P2:d[E++]=2;break;case P3:d[E++]=3;break;case P9:d[E++]=9;break;case P4:case P5:case P6:case P7:case P8:d[E++]=op-P4+4;break;
   case ADD:case SUB:case CMP:case MUL:case DIV:case MOD:{ll y=d[b3++],v=d[b3++],r;if(op==ADD)r=v+y;else if(op==SUB)r=v-y;else if(op==CMP)r=v>=y;else if(op==MUL){if(llabs(v)>(1<<20)||llabs(y)>(1<<20))return false;r=v*y;}else{if(!y)return false;ll q=v/y,m=v%y;if(m&&((m<0)!=(y<0))){q--;m+=y;}r=op==DIV?q:m;} if(llabs(r)>(1ll<<40))return false; d[E++]=r;break;}
   case BR:if(d[b3++]==0){pc=g.r[pc];continue;}break;
   case S0:case S1:case S2:case SQ:case SP:sel=op-S0;d=fd[sel];break;
   case M0:case M1:case M2:case MQ:case MP:{ll v=d[b3++];int k=op-M0;if(k==sel)return false;fd[k][e[k]++]=v;if(k==4)last=v;if(e[k]>500)return false;break;}
   case PRN:if(!sep||out>=N||d[b3]!=t.s[out])return false;b3++;out++;sep=false;break;
   case PRC:if(sep||d[b3]!=10)return false;b3++;sep=true;break;
   case HLT:return out==N&&(h==0||(d[b3]&255)==0); case NOP:break;} }
  pc=g.f[pc]; } }

static inline bool okS(const FP&g){ for(auto&t:smallB)if(!frunS(g,t,flim(t.N)))return false; for(auto&t:fullB)if(!frunS(g,t,flim(t.N)))return false; return true; }
