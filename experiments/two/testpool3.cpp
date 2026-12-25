#include "layq.h"
// testpool3 n file rows cells stride offset : no-sharing layout of n-node charts on all shapes with `rows` rows (nonempty first row or empty) and `cells` cells, spare cells skipped (cells==n)
int main(int ac,char**av){ int n=atoi(av[1]),H=atoi(av[3]); int stride=atoi(av[4]),off=atoi(av[5]);
 vector<int> R(H); function<void(int,int)> rec=[&](int i,int left){ if(i==H-1){R[i]=left;addShape(R);return;} for(int x=0;x<=left;x++){R[i]=x;rec(i+1,left-x);} }; rec(0,n);
 ifstream f(av[2]); string l; u64 lines=0,nodes=0,charts=0,idx=0; map<vector<int>,int> by; auto t0=chrono::steady_clock::now();
 while(getline(f,l)){ if((idx++)%stride!=off)continue; stringstream s(l); int k; s>>k; if(k!=n)continue; signed char T[40],F[40]; unsigned char o[40]; for(int i=0;i<k;i++){int a,b,d; s>>a>>b>>d; o[i]=a;T[i]=b;F[i]=d; if(a==HLT)T[i]=F[i]=-1;} lines++; bool any=false; for(auto&S:SHP){ LQ q; q.cnt=0; if(q.run(n,T,F,S)){ any=true; by[S.R]++; } nodes+=q.cnt; } charts+=any; if(lines%200==0){ fprintf(stderr,"t %.0f lines %llu fit %llu\n",chrono::duration<double>(chrono::steady_clock::now()-t0).count(),lines,charts); } }
 printf("shapes %zu charts %llu fit %llu nodes %llu %.1fs\n",SHP.size(),lines,charts,nodes,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); for(auto&p:by){ for(int x:p.first)printf("%d ",x); printf(": %d\n",p.second);} }
