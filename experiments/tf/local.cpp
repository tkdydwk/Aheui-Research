// local cost check. For every shape with cells n and rows H (n+H-1<=24): can a neutral 빠 cell host n9 (resp. n0) with NO waste (no nop, no duplicate)?
#include <bits/stdc++.h>
using namespace std; static int VF_(int w,int ds){ if(w<8)return w; int d=ds/2; if(w==8)return ds; bool vert=d&1; if(w==9&&!vert)return ds; if(w==10&&vert)return ds; return ds^4;}
int H_,mc_,nc,L_[40],base_[40],rowOf[40],colOf[40],NX[40][8]; vector<int> PR[40][8];
static inline void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
long long c9=0,c0=0,c3=0,shapes=0; 
void shape(const vector<int>&R){ shapes++; H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);}
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; PR[i][ds].clear(); }
 for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++)if(NX[i][ds]>=0)PR[NX[i][ds]][ds].push_back(i);
 enum{CHA=1,BANG,SA,SSAN,TA,SAN,SSA,SYA};
 for(int Z=0;Z<nc;Z++)for(int v=8;v<12;v++){
   // n9: arrivals from 차(n5) 방(n12) 사(n14); succ exit ->싼 fail exit->사 ; all arrivals must agree on the same exit cells
   for(int a=0;a<8;a++)for(int b=0;b<8;b++)for(int c=0;c<8;c++){ int d[3]={a,b,c}; int A=NX[Z][VF_(v,a)],B=NX[Z][VF_(v,a)^4]; bool ok=A>=0&&B>=0&&A!=B&&A!=Z&&B!=Z; for(int i=1;i<3&&ok;i++)if(NX[Z][VF_(v,d[i])]!=A||NX[Z][VF_(v,d[i])^4]!=B)ok=false; if(!ok)continue;
     for(int y5:PR[Z][a])for(int y12:PR[Z][b])for(int y14:PR[Z][c]){ if(y5==y12||y5==y14||y12==y14||y5==Z||y12==Z||y14==Z)continue; // ops: y5 차,y12 방,y14 사,A 싼,B 사
        if(y5==A||y5==B||y12==A||y12==B||y14==A)continue; if(y14!=B)continue; /* two 사 cells for n14 = duplicate */ c9++; if(c9<=5){printf("n9 zero-cost: "); for(int x:R)printf("%d,",x); printf(" Z=%d v=%d d=%d%d%d\n",Z,v,a,b,c);} } }
   // n0: start (cell 0, down1) and 타(n7) ; exits 방 산
   if(Z==0)for(int a=0;a<8;a++){ int A=NX[Z][VF_(v,2)],B=NX[Z][VF_(v,2)^4]; if(A<0||B<0||A==B||A==Z||B==Z)continue; if(NX[Z][VF_(v,a)]!=A||NX[Z][VF_(v,a)^4]!=B)continue; for(int y:PR[Z][a]){ if(y==A||y==B||y==Z)continue; c0++; if(c0<=5){printf("n0 zero-cost: "); for(int x:R)printf("%d,",x); printf(" v=%d d=%d\n",v,a);} } }
   // 싸 merge {n3,n22}: n3 arrivals 방(n1) 차(n5): succ->차 fail->사; n22 arrival 샇: succ->샇 fail->타
   bool f3=false,f22=false; for(int a=0;a<8&&!f3;a++)for(int b=0;b<8&&!f3;b++){ int A=NX[Z][VF_(v,a)],B=NX[Z][VF_(v,a)^4]; if(A<0||B<0||A==B||A==Z||B==Z)continue; if(NX[Z][VF_(v,b)]!=A||NX[Z][VF_(v,b)^4]!=B)continue; for(int y1:PR[Z][a])for(int y5:PR[Z][b])if(y5==A&&y1!=A&&y1!=B&&y1!=Z)f3=true; }
   for(int a=0;a<8&&!f22;a++){ int A=NX[Z][VF_(v,a)],B=NX[Z][VF_(v,a)^4]; if(A<0||B<0||A==B||A==Z||B==Z)continue; for(int y:PR[Z][a])if(y==A)f22=true; }
   if(f3&&f22)c3++;
 } }
int main(int ac,char**av){ for(int H=1;H<=8;H++){ long long s0=shapes,a=c9,b=c0,c=c3; int hi=25-H; for(int n=(H>=7?17:17);n<=hi;n++){ vector<int> R(H); function<void(int,int)> rec=[&](int i,int left){ if(i==H-1){R[i]=left; if(R[0]>=1)shape(R); return;} for(int x=0;x<=left;x++){R[i]=x;rec(i+1,left-x);} }; rec(0,n);} printf("H %d shapes %lld n9 %lld n0 %lld ssa-merge %lld\n",H,shapes-s0,c9-a,c0-b,c3-c); fflush(stdout);} }
