// no-sharing layouts: injective pos, one direction per node. static order. optional wildcard cell.
#include <bits/stdc++.h>
using namespace std; int H_,mc_,nc,L_[40],base_[40],rowOf[40],colOf[40],NX[40][8];
static void mv(int&r,int&c,int ds){int d=ds>>1,s=(ds&1)+1; if(d==0){c+=s;if(c>mc_)c=0;}else if(d==2){c-=s;if(c<0)c=max(0,L_[r]-1);}else if(d==1){r+=s;if(r>=H_){r=0;while(r<H_&&c>=L_[r])r++; if(r>=H_)r=0;}}else{r-=s;if(r<0){r=H_-1;while(r>=0&&c>=L_[r])r--; if(r<0)r=0;}}}
int F[23]={1,3,4,5,7,9,10,0,11,13,15,2,9,15,9,8,17,19,17,21,-1,22,21}, B[23]={2,-1,-1,6,8,3,-1,5,12,14,-1,-1,-1,-1,-1,18,-1,16,20,-1,-1,-1,7};
vector<int> ord; long long cnt=0,sols=0; int pos_[23]; int own[40]; int W=-1;
long long lim=1e18; void rec(size_t i){ cnt++; if(cnt>lim)return; if(i==ord.size()){sols++;return;} int p=ord[i]; if(pos_[p]<0){ for(int z=0;z<nc;z++)if(own[z]<0&&z!=W){pos_[p]=z;own[z]=p;rec(i);own[z]=-1;pos_[p]=-1;} return; }
 int z=pos_[p]; for(int d=0;d<8;d++){ int a=NX[z][d],b=NX[z][d^4]; int s1=F[p],s2=B[p]; int u1=-1,u2=-1; bool ok=true; if(s1>=0&&a!=W){ if(a<0)ok=false; else if(pos_[s1]>=0)ok=pos_[s1]==a; else if(own[a]>=0)ok=false; else {pos_[s1]=a;own[a]=s1;u1=s1;} } if(ok&&s2>=0&&b!=W){ if(b<0)ok=false; else if(pos_[s2]>=0)ok=pos_[s2]==b; else if(own[b]>=0)ok=false; else {pos_[s2]=b;own[b]=s2;u2=s2;} } if(ok)rec(i+1); if(u1>=0){own[pos_[u1]]=-1;pos_[u1]=-1;} if(u2>=0){own[pos_[u2]]=-1;pos_[u2]=-1;} if(s1<0&&s2<0)break; } }
void setup(vector<int> R){ H_=R.size(); mc_=0;nc=0; for(int i=0;i<H_;i++){L_[i]=R[i];base_[i]=nc;for(int c=0;c<R[i];c++){rowOf[nc+c]=i;colOf[nc+c]=c;}nc+=R[i];mc_=max(mc_,R[i]);} for(int i=0;i<nc;i++)for(int ds=0;ds<8;ds++){ int r=rowOf[i],c=colOf[i]; mv(r,c,ds); int it=0; while(c>=L_[r]&&++it<100)mv(r,c,ds); NX[i][ds]=c<L_[r]?base_[r]+c:-1; } }

int main(int ac,char**av){ mt19937 g(5); vector<vector<int>> O={{0,1,3,5,9,14,2,4,7,8,12,11,13,15,6,10,18,17,16,19,21,22,20},{9,14,13,15,8,12,11,2,4,7,0,1,3,5,6,10,18,17,16,19,21,22,20},{22,21,7,5,3,9,0,1,2,4,8,12,11,13,14,15,6,10,18,17,16,19,20},{5,3,9,14,13,15,8,12,11,2,4,7,0,1,6,10,18,17,16,19,21,22,20}};
 vector<int> Ws={0,23,2,21,22,4,3,1,19,5}; long long grand=0; for(int w:Ws){ W=w; setup({24}); auto eval=[&](const vector<int>&o,long long L){ ord=o; memset(pos_,-1,sizeof pos_); memset(own,-1,sizeof own); if(W!=0){pos_[0]=0; own[0]=0;} cnt=sols=0; lim=L; rec(0); return cnt; };
  long long best=1e18; vector<int> bo; for(auto&o:O){ long long c=eval(o,best); if(c<best){best=c;bo=o;} }
  auto t0=chrono::steady_clock::now(); long long it=0; while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<(w==0?25:4)){ it++; auto o=bo; int k=1+g()%3; while(k--){ int i=g()%23,j=g()%23; int x=o[i]; o.erase(o.begin()+i); o.insert(o.begin()+j,x);} long long c=eval(o,best); if(c<=best){best=c;bo=o;} }
  // needed prefix
  printf("W=%d best %lld it %lld order",W,best,it); for(int x:bo)printf(" %d,",x); puts(""); fflush(stdout); grand+=best; } printf("sum %lld\n",grand); }
