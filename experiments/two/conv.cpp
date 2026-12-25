#include "../fast.h"
int main(){ struct C{int op,f,r;}; C c[23]={ {DUP,1,2},{RD,3,-1},{S1,4,-1},{M0,5,6},{CMP,7,8},{BR,9,3},{S0,10,-1},{SUB,0,5},{DUP,11,12},{DUP,13,14},{MP,15,-1},{M1,2,-1},{RD,9,-1},{M1,15,-1},{S0,9,-1},{SWP,8,18},{P5,17,-1},{ADD,19,16},{PRN,17,20},{PRC,21,-1},{HLT,-1,-1},{SP,22,-1},{M0,21,7} }; printf("23"); for(auto&x:c)printf(" %d %d %d",x.op,x.f,x.r); puts(""); }
