// CPU 코어 하나로 같은 탐색을 돌린다
// host cpu 출발점.txt 줄수 초 시드 WL WH WE ET Tlo Thi 찾은것.txt [새 배치.txt] | host tests 시험.bin | host check 코드.txt (백준 판에서 옳은 것만 남긴다)
#include "hop.h"
int main(int ac,char**av){ string cmd=ac>1?av[1]:""; if(ac<3){puts("host cpu|tests|check ...");return 1;}
 if(cmd=="tests"){ auto T=mkT(); ofstream f(av[2],ios::binary); f.write((char*)T.data(),T.size()*sizeof(gp::Test)); return 0; }
 if(cmd=="check"){ initLay(); jd::init(); mkTests(); ::mode=3; int a=0,b=0; for(auto&s:readSols(av[2])){ a++; if(jd::gridOK(s.text,SM)&&jd::gridOK(s.text,FULL,2,2)){b++;printf("%s\n\n",s.text.c_str());} } fprintf(stderr,"%d programs, %d correct\n",a,b); return 0; }
 int N=atoi(av[3])/NL*NL; double SEC=atof(av[4]); unsigned sd=atoi(av[5]); auto g=[&](int i){return (float)atof(av[i]);}; gp::Par P; memset(&P,0,sizeof P); P.WL=g(6);P.WH=g(7);P.WE=g(8);P.ET=g(9);P.Tlo=g(10);P.Thi=g(11);P.target=21;P.maxbytes=67;P.probes=6;P.shapes=12;
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}; double T0=now(),nr=T0+60; Hop H(av[2],av[12],74,8,8,4,sd); long long fed=0; vector<gp::Chain> O(N); vector<gp::Work> W(N); mt19937 r(sd^999); int id=H.open(O.data(),N,{P.WL,P.WH,P.WE,P.ET}); long long acc=0; printf("출발점 %zu개, %s\n",H.S.size(),H.line().c_str());
 for(int k=0;now()-T0<SEC;k++){ for(int i=0;i<N;i++){ gp::u32 x=O[i].rng; gp::mutate(O[i],W[i],H.T.data(),P,x); O[i].rng=x; gp::alternatives(W[i],H.T.data()); }
  for(int in=0;in<40;in++)for(int i=0;i<N;i++){ gp::u32 x=O[i].rng; float t=gp::tempOf(P,i)*O[i].tf; gp::fill(O[i],W[i],P,t,x); if(gp::accept(O[i],W[i],H.T.data(),P,t,x)){ acc++; H.offer(O[i]); int q=i/NL,b=gp::bytesOf(O[i]); auto&s=H.side[id]; if(s.age[q]>=0&&b<s.mb[q]){s.mb[q]=b;s.age[q]=0;} } O[i].rng=x; }
  for(int i=k&1;i+1<N;i+=2)if(i%NL!=NL-1){ double d=(1/gp::tempOf(P,i)-1/gp::tempOf(P,i+1))/O[i].tf*(O[i].cost-O[i+1].cost); if(d>=0||exp(d)*4294967296.0>r())swap(O[i],O[i+1]); }
  if(ac>13&&k%10==0)fed=H.feed(av[13],fed); H.round(O.data(),N,id); if(H.news.size()){printf("%s",H.news.c_str());H.news.clear();fflush(stdout);} if(now()>nr){ nr+=60; printf("%.0f초, 초당 %.0f개 받아들임, %s\n",now()-T0,acc/(now()-T0),H.line().c_str()); fflush(stdout); } }
 printf("끝 accepted %lld per s %.0f\n",acc,acc/(now()-T0)); return 0; }
