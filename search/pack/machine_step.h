// 같은 기계를 한 걸음씩 실행하는 판
#pragma once
#include "machine.h"
template<bool OLD> struct VM{ int a[5][CAP]; int h,t[5]; int sel,sz,last,in; size_t out; const Case*T; int L; const char*O; size_t OL;
 inline void init(const Case&c){ T=&c; h=CAP/2; t[0]=t[1]=t[2]=t[4]=0; t[3]=CAP/2; sel=sz=last=in=0; out=0; L=c.in.size(); O=c.out.data(); OL=c.out.size(); }
 inline int len()const{ return sel==3?t[3]-h:t[sel]; }
 inline bool push(int s,int v){ if(t[s]>=CAP&&(s!=3||!recenter(a[3],h,t[3])))return false; a[s][t[s]++]=v; if(s==4)last=v; return true; }
 inline int pop(){ return sel==3?a[3][h++]:a[sel][--t[sel]]; }
 // 0 fails (turn back), 1 ok, 2 wrong program, 3 halted correctly
 inline int exec(int op){ int l=OLD?sz:len(); if(l<NEEDS[op])return 0; switch(op){
   case RD: if(in>=L||T->nxt[in]<0||!push(sel,T->val[in]))return 2; in=T->nxt[in]; sz++; return 1;
   case RC: if(!push(sel,in<L?T->in[in]:-1))return 2; if(++in>L+40)return 2; sz++; return 1;
   case DUP: if(sel==3){ if(h==0&&!recenter(a[3],h,t[3]))return 2; a[3][h-1]=a[3][h]; h--; } else if(!push(sel,sel==4?last:a[sel][t[sel]-1]))return 2; sz++; return 1;
   case SWP: if(sel==3)swap(a[3][h],a[3][h+1]); else swap(a[sel][t[sel]-1],a[sel][t[sel]-2]); return 1;
   case ADD: case SUB: case CMP: case MUL: case DIV: case MOD: { int x=pop(),y=pop(); long long r; switch(op){case ADD:r=(long long)y+x;break;case SUB:r=(long long)y-x;break;case CMP:r=y>=x;break;case MUL:r=(long long)y*x;break; default: if(!x)return 2; long long m=((long long)y%x+x)%x; r=op==MOD?m:((long long)y-m)/x;} if(r>1000000||r<-1000000)return 2; if(sel==3){ if(!push(3,(int)r))return 2; } else a[sel][t[sel]++]=(int)r; sz--; return 1; }
   case BR: { int v=pop(); sz--; return v!=0; }
   case DROP: pop(); sz--; return 1;
   case PRN: { int v=pop(); sz--; char b[12]; int k=0; unsigned u=v<0?-v:v; do{b[k++]='0'+u%10;u/=10;}while(u); if(v<0)b[k++]='-'; if(out+k>OL)return 2; while(k)if(O[out++]!=b[--k])return 2; return 1; }
   case PRC: { int v=pop(); sz--; if(out<OL){ if(O[out]!=v)return 2; out++; } else if(!LOOSE||v!=10)return 2; return 1; }
   case HLT: { if(out!=OL&&!(LOOSE&&out+1==OL))return 2; int q=len(); if(!q||LOOSE)return 3; int v=sel==3?a[3][h]:a[sel][t[sel]-1]; return v&255?2:3; }
   case S0: case S1: case S2: case SQ: case SP: sel=op-S0; sz=len(); return 1;
   case M0: case M1: case M2: case MQ: case MP: { int v=pop(); if(!push(op-M0,v))return 2; sz--; return 1; }
   default: if(!push(sel,op-K0))return 2; sz++; return 1; } }
};
