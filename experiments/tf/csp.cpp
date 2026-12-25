// no-sharing layouts: injective pos, one direction per node. static order. optional wildcard cell.
#include <bits/stdc++.h>
using namespace std; int H_,mc_,nc,L_[40],base_[40],rowOf[40],colOf[40],NX[40][8];
static void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
int F[23]={1,3,4,5,7,9,10,0,11,13,15,2,9,15,9,8,17,19,17,21,-1,22,21}, B[23]={2,-1,-1,6,8,3,-1,5,12,14,-1,-1,-1,-1,-1,18,-1,16,20,-1,-1,-1,7};
vector<int> ord; long long cnt=0,sols=0; int pos_[23]; int own[40]; int W=-1;
void rec(size_t i){ cnt++; if(i==ord.size()){sols++;return;} int p=ord[i]; if(pos_[p]<0){ for(int z=0;z<nc;z++)if(own[z]<0&&z!=W){pos_[p]=z;own[z]=p;rec(i);own[z]=-1;pos_[p]=-1;} return; }
 int z=pos_[p]; for(int d=0;d<8;d++){ int a=NX[z][d],b=NX[z][d^4]; int s1=F[p],s2=B[p]; int u1=-1,u2=-1; bool ok=true; if(s1>=0&&a!=W){ if(a<0)ok=false; else if(pos_[s1]>=0)ok=pos_[s1]==a; else if(own[a]>=0)ok=false; else {pos_[s1]=a;own[a]=s1;u1=s1;} } if(ok&&s2>=0&&b!=W){ if(b<0)ok=false; else if(pos_[s2]>=0)ok=pos_[s2]==b; else if(own[b]>=0)ok=false; else {pos_[s2]=b;own[b]=s2;u2=s2;} } if(ok)rec(i+1); if(u1>=0){own[pos_[u1]]=-1;pos_[u1]=-1;} if(u2>=0){own[pos_[u2]]=-1;pos_[u2]=-1;} if(s1<0&&s2<0)break; } }
void setup(vector<int> R){ H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);} for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; } }
int main(){ ord={0,1,3,5,9,14,2,4,7,8,12,11,13,15,6,10,18,17,16,19,21,22,20};
 long long tot=0; for(int a=0;a<=23;a++){ setup({a,23-a}); memset(pos_,-1,sizeof pos_); memset(own,-1,sizeof own); pos_[0]=0; own[0]=0; cnt=sols=0; W=-1; rec(0); tot+=cnt; printf("%d,%d nodes %lld sols %lld\n",a,23-a,cnt,sols); } printf("two rows total %lld\n",tot);
 setup({23}); memset(pos_,-1,sizeof pos_); memset(own,-1,sizeof own); pos_[0]=0; own[0]=0; cnt=sols=0; rec(0); printf("23: %lld sols %lld\n",cnt,sols);
 long long t2=0; for(W=0;W<24;W++){ setup({24}); memset(pos_,-1,sizeof pos_); memset(own,-1,sizeof own); if(W!=0){pos_[0]=0; own[0]=0;} cnt=sols=0; rec(0); t2+=cnt; printf("24 W=%d: %lld sols %lld\n",W,cnt,sols); } printf("one row total %lld\n",t2);
 // control: 8,7,8 must have solutions
 W=-1; setup({8,7,8}); memset(pos_,-1,sizeof pos_); memset(own,-1,sizeof own); pos_[0]=0; own[0]=0; cnt=sols=0; rec(0); printf("8,7,8: %lld sols %lld\n",cnt,sols); }
