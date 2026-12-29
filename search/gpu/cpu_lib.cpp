// GPU 없이 gpu_search.py를 시험하려고 같은 커널을 CPU 반복문으로 돌리는 라이브러리
#include "repair_core.h"
extern "C" {
void k_mutate(Chain*c,Work*w,const Test*T,const Par*P,int n){ for(int i=0;i<n;i++){ u32 r=c[i].rng; mutate(c[i],w[i],T,*P,r); c[i].rng=r; } }
void k_alt(Work*w,const Test*T,int n){ for(int i=0;i<n;i++)alternatives(w[i],T); }
void k_fill(Chain*c,Work*w,const Par*P,int n){ for(int i=0;i<n;i++){ u32 r=c[i].rng; fill(c[i],w[i],*P,tempOf(*P,i)*c[i].tf,r); c[i].rng=r; } }
void k_accept(Chain*c,Work*w,const Test*T,const Par*P,int n,Chain*found,int*cnt,int*stat){ for(int i=0;i<n;i++){ u32 r=c[i].rng; stat[0]+=w[i].ok; bool ok=accept(c[i],w[i],T,*P,tempOf(*P,i)*c[i].tf,r); c[i].rng=r; if(ok){ stat[1]++; if(c[i].dn<0&&(c[i].L<=P->target||bytesOf(c[i])<=P->maxbytes)){ int k=(*cnt)++; if(k<P->nfound)found[k]=c[i]; } } } }
void k_swap(Chain*c,const Par*P,int n,int phase){ for(int i=phase;i+1<n;i+=2)if(i%NL!=NL-1){ Chain a=c[i],b=c[i+1]; u32 r=a.rng; float d=(1/tempOf(*P,i)-1/tempOf(*P,i+1))/a.tf*(a.cost-b.cost); if(d>=0||uni(r)<expf(d)){ a.rng=b.rng;b.rng=r;c[i]=b;c[i+1]=a; } else c[i].rng=r; } }
void k_sizes(int*o){ o[0]=sizeof(Chain);o[1]=sizeof(Work);o[2]=sizeof(Test);o[3]=sizeof(Par); }
}
