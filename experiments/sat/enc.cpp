// enc autofile rowlens(comma, first row first) out.cnf   ; also decode mode: enc autofile rows - < solution
#include <bits/stdc++.h>
using namespace std;
struct T{int op,r;vector<int>to;};
int main(int c,char**v){ ifstream f(v[1]); int Q; f>>Q; vector<vector<T>> tr(Q); vector<string> ops; map<string,int> oi; for(int k=0;k<Q;k++){int i,n;string nm;f>>i>>nm>>n; for(int j=0;j<n;j++){string o;int r,m;f>>o>>r>>m;T t;t.r=r;for(int z=0;z<m;z++){int x;f>>x;t.to.push_back(x);} if(!oi.count(o)){int q=oi.size();oi[o]=q;ops.push_back(o);} t.op=oi[o]; tr[i].push_back(t);} }
 vector<int> R; {stringstream s(v[2]);string t;while(getline(s,t,','))R.push_back(stoi(t));} int H=R.size(),mc=*max_element(R.begin(),R.end()); vector<pair<int,int>> cell; map<pair<int,int>,int> ci; for(int r=0;r<H;r++)for(int x=0;x<R[r];x++){ci[{r,x}]=cell.size();cell.push_back({r,x});} int P=cell.size(),O=ops.size();
 // ds: d*2+(s-1), d:0 right 1 down 2 left 3 up
 auto nxt=[&](int p,int ds){int d=ds/2,s=ds%2+1;auto[r,x]=cell[p]; while(1){ if(d==0){x+=s;if(x>mc)x=0;}else if(d==2){x-=s;if(x<0){x=mc;while(x>=R[r])x--;}}else if(d==1){r+=s;if(r>H-1){r=0;while(x>=R[r])r++;}}else{r-=s;if(r<0){r=H-1;while(x>=R[r])r--;}} if(x<R[r])return ci[{r,x}];}};
 auto OP=[&](int p,int o){return 1+p*(O+12)+o;}; auto VW=[&](int p,int w){return 1+p*(O+12)+O+w;}; int base=P*(O+12); auto VV=[&](int q,int p,int ds){return base+1+(q*P+p)*17+ds;}; auto XX=[&](int q,int p,int ds){return base+1+(q*P+p)*17+8+ds;}; auto YY=[&](int q,int p){return base+1+(q*P+p)*17+16;};
 static const char*VN[]={"ㅏ","ㅑ","ㅜ","ㅠ","ㅓ","ㅕ","ㅗ","ㅛ","ㅐ","ㅡ","ㅣ","ㅢ"};
 auto vf=[&](int w,int ds){ if(w<8)return w; int d=ds/2; if(w==8)return ds; bool vert=d&1; if(w==9&&!vert)return ds; if(w==10&&vert)return ds; return ((d+2)%4)*2+ds%2;};
 if(string(v[3])=="-"){ // decode
  set<int> tset; string t; while(cin>>t){ if(t=="v"||t=="s"||t=="c")continue; try{int x=stoi(t);if(x>0)tset.insert(x);}catch(...){} }
  string out; int r=0; for(int p=0;p<P;p++){ if(cell[p].first!=r){out+="\n";r=cell[p].first;} int o=-1,w=-1; for(int k=0;k<O;k++)if(tset.count(OP(p,k)))o=k; for(int k=0;k<12;k++)if(tset.count(VW(p,k)))w=k; // compose
   string s=ops[o]; int cp=((s[0]&15)<<12)|((s[1]&63)<<6)|(s[2]&63); int b=cp-0xAC00; static const int vi[]={0,2,13,17,4,6,8,12,1,18,20,19}; int L=b/588,Tt=b%28; bool used=false; for(int q=0;q<Q&&!used;q++)used=tset.count(YY(q,p)); if(!used){out+="·";continue;} cp=0xAC00+L*588+vi[w]*28+Tt; out+=char(0xE0|cp>>12);out+=char(0x80|((cp>>6)&63));out+=char(0x80|(cp&63)); }
  puts(out.c_str()); return 0;}
 FILE*o=fopen(v[3],"w"); long nc=0; string buf; auto cl=[&](initializer_list<int> l){for(int x:l){buf+=to_string(x);buf+=' ';}buf+="0\n";nc++; if(buf.size()>1<<20){fwrite(buf.data(),1,buf.size(),o);buf.clear();}}; int nv=base+Q*P*17; fprintf(o,"p cnf %d %-12ld\n",nv,0L);
 for(int p=0;p<P;p++){ for(int g=0;g<2;g++){int n=g?12:O; auto X=[&](int k){return g?VW(p,k):OP(p,k);}; for(int i=0;i<n;i++){buf+=to_string(X(i))+" ";}buf+="0\n";nc++; for(int i=0;i<n;i++)for(int j=0;j<i;j++)cl({-X(i),-X(j)});} }
 cl({VV(0,0,2)}); // Start world index0 at cell0 dir down step1
 for(int q=0;q<Q;q++)for(int p=0;p<P;p++){ int y=YY(q,p); for(int ds=0;ds<8;ds++){cl({-VV(q,p,ds),y}); for(int w=8;w<12;w++)cl({-VV(q,p,ds),-VW(p,w),XX(q,p,vf(w,ds))}); cl({-y,-VW(p,ds),XX(q,p,ds)});} 
  buf+=to_string(-y)+" ";for(auto&t:tr[q])buf+=to_string(OP(p,t.op))+" ";buf+="0\n";nc++; for(auto&t:tr[q])for(int ds=0;ds<8;ds++)for(size_t zi=0;zi<t.to.size();zi++){int e=(t.r==2||zi==1)?(ds+4)%8:ds; cl({-XX(q,p,ds),-OP(p,t.op),VV(t.to[zi],nxt(p,e),e)});} }
 fwrite(buf.data(),1,buf.size(),o); fseek(o,0,SEEK_SET); fprintf(o,"p cnf %d %-12ld\n",nv,nc); fclose(o); fprintf(stderr,"vars %d clauses %ld cells %d ops %d\n",nv,nc,P,O);
}
