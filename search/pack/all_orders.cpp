// 사용: ./all_orders 코드.aheui 8     서로 다른 수 n개(n = 1..8)를 늘어놓는 모든 순서를, 0의 순위까지 바꿔 가며 백준 판(-O2)을 옮긴 기계로 시험한다
#include "layout.h"
int main(int ac,char**av){ initLay(); jd::init(); string t=aheui::slurp(av[1]); while(!t.empty()&&t.back()=='\n')t.pop_back(); int N=atoi(av[2]); long long tot=0,badJ=0; vector<Case> B; for(int n=1;n<=N;n++)for(int z=0;z<=2*n;z++){ // z even: zero absent, z/2 numbers negative; odd: zero has rank z/2
  if(z%2&&z/2>=n)continue; vector<int> v(n); for(int i=0;i<n;i++)v[i]=z%2?i-z/2:(i<z/2?i-z/2:i-z/2+1); sort(v.begin(),v.end()); do{ addCase(v); tot++; if(tests.size()>=4000){ if(!jd::gridOK(t,tests))badJ++; tests.clear(); } }while(next_permutation(v.begin(),v.end())); }
 if(!tests.empty()&&!jd::gridOK(t,tests))badJ++; printf("cases %lld, failing batches %lld\n",tot,badJ); }
