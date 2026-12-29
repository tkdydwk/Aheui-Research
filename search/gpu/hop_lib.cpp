// gpu_search.py가 불러 쓰는 라이브러리: 보관함과 묶음 관리(hop.h)
#include "hop.h"
extern "C" {
void* hop_new(const char*seeds,const char*out,int bm,int rh,int rd,double hot,unsigned sd){ return new Hop(seeds,out,bm,rh,rd,hot,sd); }
int hop_open(void*p,gp::Chain*O,int N,float WL,float WH,float WE,int ET){ auto&h=*(Hop*)p; lock_guard<mutex> g(h.mu); return h.open(O,N,{WL,WH,WE,ET}); }
void hop_round(void*p,gp::Chain*O,int N,int id,gp::Chain*F,int nf){ auto&h=*(Hop*)p; lock_guard<mutex> g(h.mu); for(int i=0;i<nf;i++)h.offer(F[i]); h.round(O,N,id); }
long long hop_feed(void*p,const char*file,long long from){ auto&h=*(Hop*)p; lock_guard<mutex> g(h.mu); return h.feed(file,from); }
int hop_line(void*p,char*b,int n){ auto&h=*(Hop*)p; lock_guard<mutex> g(h.mu); string s=h.line(); if(h.news.size()){s=h.news+s;h.news.clear();} snprintf(b,n,"%s",s.c_str()); return h.A.size(); }
void hop_dump(void*p,const char*file){ auto&h=*(Hop*)p; lock_guard<mutex> g(h.mu); h.dump(file); }
int hop_verify(void*p,gp::Chain*O,int n){ auto&h=*(Hop*)p; lock_guard<mutex> g(h.mu); int k=0; for(int i=0;i<n;i++){ string t=toText(O[i]); k+=jd::gridOK(t,SM)&&jd::gridOK(t,FULL,2,2); } return k; }
int hop_tests(void*p,void*b){ auto&h=*(Hop*)p; size_t z=h.T.size()*sizeof(gp::Test); if(b)memcpy(b,h.T.data(),z); return z; }
void hop_sizes(int*o){ o[0]=sizeof(gp::Chain);o[1]=sizeof(gp::Work);o[2]=sizeof(gp::Test);o[3]=sizeof(gp::Par); }
}
