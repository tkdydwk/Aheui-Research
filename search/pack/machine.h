// 흐름도를 빠르게 실행하는 기계. 명세대로 세는 판과 크기를 옛 방식으로 세는 판
#pragma once
#include "../../programs/flowchart.hpp"
using namespace std; using chart::Chart; typedef unsigned long long u64;
enum { RD,RC,DUP,SWP,ADD,SUB,CMP,BR,MUL,DIV,MOD,DROP,PRN,PRC,HLT,K0,K1,K2,K3,K4,K5,K6,K7,K8,K9,S0,S1,S2,SQ,SP,M0,M1,M2,MQ,MP,NOPS };
static const char* NAME[]={"방","밯","빠","파","다","타","자","차","따","나","라","마","망","맣","하","바","?","반","받","밤","발","밦","밝","밣","밟","사","산","삳","상","샇","싸","싼","싿","쌍","쌓"};
static const signed char NEEDS[]={0,0,1,2,2,2,2,1,2,2,2,1,1,1,0, 0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0, 1,1,1,1,1};
static mt19937_64 rng; static inline int pick(int n){ return (unsigned)(((rng()>>32)*(u64)n)>>32); }
struct Fast{ int n; array<signed char,64> op,yes,no; };
struct Case{ string in,out; vector<short> val,nxt; int n; };
static vector<Case> tests; static int LOOSE=0; // 1: ignore trailing newlines / exit code
static void addCase(const vector<int>&x){ Case c; c.n=x.size(); c.in=to_string(x.size())+"\n"; for(int v:x)c.in+=to_string(v)+"\n"; auto s=x; sort(s.begin(),s.end()); for(int v:s)c.out+=to_string(v)+"\n"; int L=c.in.size(); c.val.assign(L+1,0); c.nxt.assign(L+1,-1); for(int p=0;p<L;p++){ int q=p; bool neg=c.in[q]=='-'; if(neg)q++; if(q>=L||!isdigit(c.in[q]))continue; int v=0; while(q<L&&isdigit(c.in[q]))v=v*10+c.in[q++]-'0'; if(q<L)q++; c.val[p]=neg?-v:v; c.nxt[p]=q; } tests.push_back(c); }
static const int CAP=96;
static inline bool recenter(int*q,int&h,int&t){ int l=t-h; if(l>CAP-16)return false; int nh=(CAP-l)/2; memmove(q+nh,q+h,l*sizeof(int)); h=nh; t=nh+l; return true; }
struct Sto{ int a[CAP]; int h,t; }; // stack uses a[0..t); queue uses a[h..t)
template<bool OLD> static bool runF(Fast&f,const Case&T,array<unsigned char,64>&used,int stepsMul=1){
  int a[5][CAP]; int h=CAP/2,t[5]={0,0,0,CAP/2,0}; int sel=0,sz=0,last=0; int in=0; size_t out=0; const int L=T.in.size(); int lim=(6*T.n*T.n*T.n+60*T.n*T.n+90*T.n+90)*stepsMul; const char*O=T.out.data(); const size_t OL=T.out.size();
  #define LEN (sel==3?t[3]-h:t[sel])
  #define PUSH(s,v) {int S_=s; int V_=v; if(t[S_]>=CAP&&(S_!=3||!recenter(a[3],h,t[3])))return false; a[S_][t[S_]++]=V_; if(S_==4)last=V_;}
  for(int i=0;lim--;){ int op=f.op[i]; int len=OLD?sz:LEN; bool ok=len>=NEEDS[op];
    if(ok){ switch(op){
      case RD: if(in>=L||T.nxt[in]<0)return false; PUSH(sel,T.val[in]); in=T.nxt[in]; sz++; break;
      case RC: PUSH(sel,in<L?T.in[in]:-1); in++; if(in>L+40)return false; sz++; break;
      case DUP: if(sel==3){ if(h==0&&!recenter(a[3],h,t[3]))return false; a[3][h-1]=a[3][h]; h--; } else { int v=sel==4?last:a[sel][t[sel]-1]; PUSH(sel,v); } sz++; break;
      case SWP: if(sel==3)swap(a[3][h],a[3][h+1]); else swap(a[sel][t[sel]-1],a[sel][t[sel]-2]); break;
      case ADD: case SUB: case CMP: case MUL: case DIV: case MOD: { int x,y; if(sel==3){x=a[3][h++];y=a[3][h++];} else {x=a[sel][--t[sel]];y=a[sel][--t[sel]];} long long r; switch(op){case ADD:r=(long long)y+x;break;case SUB:r=(long long)y-x;break;case CMP:r=y>=x;break;case MUL:r=(long long)y*x;break; default: if(!x)return false; long long m=((long long)y%x+x)%x; r=op==MOD?m:((long long)y-m)/x;} if(r>1000000||r<-1000000)return false; if(sel==3){PUSH(3,(int)r);} else { a[sel][t[sel]++]=(int)r; if(sel==4){} } sz--; break; }
      case BR: { int v=sel==3?a[3][h++]:a[sel][--t[sel]]; sz--; ok=v!=0; break; }
      case DROP: if(sel==3)h++; else --t[sel]; sz--; break;
      case PRN: { int v=sel==3?a[3][h++]:a[sel][--t[sel]]; sz--; char b[12]; int k=0; unsigned u=v<0?-v:v; do{b[k++]='0'+u%10;u/=10;}while(u); if(v<0)b[k++]='-'; if(out+k>OL)return false; while(k)if(O[out++]!=b[--k])return false; break; }
      case PRC: { int v=sel==3?a[3][h++]:a[sel][--t[sel]]; sz--; if(out<OL){ if(O[out]!=v)return false; out++; } else { if(!LOOSE||v!=10)return false; } break; }
      case HLT: { if(out!=OL&&!(LOOSE&&out+1==OL))return false; int l=LEN; if(!l||LOOSE)return true; int v=sel==3?a[3][h]:a[sel][t[sel]-1]; return !(v&255); }
      case S0: case S1: case S2: case SQ: case SP: sel=op-S0; sz=LEN; break;
      case M0: case M1: case M2: case MQ: case MP: { int v=sel==3?a[3][h++]:a[sel][--t[sel]]; int d=op-M0; if(d==sel&&sel!=3){ a[sel][t[sel]++]=v; if(sel==4)last=v; } else PUSH(d,v); sz--; if(!OLD){} break; }
      default: PUSH(sel,op-K0); sz++; } }
    used[i]|=ok?1:2; auto&to=ok?f.yes[i]:f.no[i]; if(to<0)to=pick(f.n); i=to; }
  return false; }
