// 나 + 밯 상 ㅅi ㅃ 맣 ㅊ : 글자 수 조건 없이(제어는 마음대로) 고른 입력들을 모두 푸는 전략이 있는가. 지식 상태의 AND-OR 탐색.
#include <bits/stdc++.h>
using namespace std;typedef string St; // 저장: 값+100
struct C{int j;St v[3];char la=100;}; // 0 기본 1 ㅅi 2 큐
struct G{int sel,ip,op,ex;vector<C> c;};
vector<string> in,out;int CAP,EX;bool pass=false;
string key(const G&g){string k;k.push_back(g.sel);k.push_back(g.ip);k.push_back(g.op);k.push_back(g.ex);for(auto&c:g.c){k.push_back(c.j);for(int z=0;z<3;z++){k+=c.v[z];k.push_back(0);}k.push_back(c.la);}return k;}
unordered_map<string,int> id;vector<G> gs;vector<vector<vector<int>>> mv;vector<char> win;vector<string> nm;
int val(char x){return (int)(unsigned char)x-100;}char enc(int v){return (char)(v+100);}
int fd(int q,int p){int r=q/p;if(q%p&&((q<0)!=(p<0)))r--;return r;}
bool okc(const G&g,const C&c){const string&o=out[c.j];const string&I=in[c.j];
 // 필요한 숫자가 남아 있는가, 스택에서 막히지 않는가
 vector<int> need;for(size_t t=g.op;t<o.size();t++)if(o[t]!='\n')need.push_back(o[t]);
 auto has=[&](const St&s,int d){for(char x:s)if(abs(val(x))==d)return true;return false;};
 auto un=[&](int d){for(size_t t=g.ip;t<I.size();t++)if(I[t]==d)return true;return false;};
 for(size_t a=0;a<need.size();a++){int d=need[a];bool u=un(d),h[3];h[0]=g.sel==0&&has(c.v[0],d);h[1]=has(c.v[1],d);bool L=abs(val(c.la))==d;if(L)continue;h[2]=has(c.v[2],d);if(!u&&!h[0]&&!h[1]&&!h[2])return false;
  // 뒤에 찍을 e 가 이 스택에서 모두 d 위에 있고 d 가 여기에만 있다
  if(!u&&!h[2]&&(h[0]!=h[1])){const St&s=c.v[h[0]?0:1];size_t top=0;for(size_t i=0;i<s.size();i++)if(abs(val(s[i]))==d)top=i;
   for(size_t b=a+1;b<need.size();b++){int e=need[b];if(e==d||un(e))continue;bool oth=abs(val(c.la))==e||(h[0]?has(c.v[1],e):(g.sel==0&&has(c.v[0],e)))||has(c.v[2],e);if(oth)continue;bool below=false;for(size_t i=0;i<top;i++)if(abs(val(s[i]))==e)below=true;if(!below)return false;}}}
 return true;}
int add(G g){if(g.sel)for(auto&c:g.c)c.v[0].clear();for(auto&c:g.c)if(!okc(g,c))return -1;string k=key(g);auto it=id.find(k);if(it!=id.end())return it->second;int n=gs.size();id[k]=n;gs.push_back(g);mv.emplace_back();win.push_back(g.op==(int)out[g.c[0].j].size());return n;}
int main(int ac,char**av){CAP=atoi(av[1]);EX=atoi(av[2]);size_t LIM=atol(av[3]);for(int a=4;a<ac;a++){string s=av[a];vector<int>v;stringstream ss(s);int x;while(ss>>x)v.push_back(x);string I=to_string(v.size())+"\n";for(int y:v)I+=to_string(y)+"\n";sort(v.begin(),v.end());string O;for(int y:v)O+=to_string(y)+"\n";O.pop_back();in.push_back(I);out.push_back(O);}
 G s;s.sel=s.ip=s.op=s.ex=0;for(size_t j=0;j<in.size();j++)s.c.push_back({(int)j,{}});add(s);
 for(size_t n=0;n<gs.size()&&n<LIM;n++){if(win[n])continue;G g=gs[n];int z=g.sel;size_t len=g.c[0].v[z].size(),tot=0;for(int q=0;q<3;q++)tot+=g.c[0].v[q].size();
  auto one=[&](G h){int r=add(h);if(r>=0)mv[n].push_back({r});};
  if(z!=1){G h=g;h.sel=1;one(h);}if(z!=2){G h=g;h.sel=2;one(h);}
  bool eof=g.ip>=(int)in[0].size();
  if((!eof||g.ex<EX)&&(int)tot<CAP){G h=g;for(auto&c:h.c){char q=eof?enc(-1):enc(in[c.j][g.ip]);c.v[z].push_back(q);if(z==1)c.la=q;}if(eof)h.ex++;else h.ip++;one(h);}
  if(!len)continue;
  auto front=[&](const C&c){return z==2?c.v[z][0]:c.v[z].back();};auto pop=[&](C&c){if(z==2)c.v[z].erase(0,1);else c.v[z].pop_back();};
  if((int)tot<CAP){G h=g;for(auto&c:h.c){char x=z==1?c.la:front(c);if(z==2)c.v[z].insert(0,1,x);else c.v[z].push_back(x);}one(h);}
  {bool ok=true;G h=g;for(auto&c:h.c){if(val(front(c))!=out[c.j][g.op])ok=false;pop(c);}if(ok){h.op++;one(h);}}
  {G a=g,b=g;a.c.clear();b.c.clear();for(auto c:g.c){bool t=val(front(c))!=0;pop(c);(t?a:b).c.push_back(c);}vector<int> r;bool ok=true;for(G*h:{&a,&b})if(h->c.size()){int q=add(*h);if(q<0)ok=false;else r.push_back(q);}if(ok)mv[n].push_back(r);}
  if(len>1){bool ok=true;G h=g;for(auto&c:h.c){int p=val(front(c));pop(c);int q=val(front(c));pop(c);if(!p){ok=false;break;}c.v[z].push_back(enc(fd(q,p)));}if(ok)one(h);}
 }
 bool ch=true;while(ch){ch=false;for(size_t n=gs.size();n--;)if(!win[n])for(auto&m:mv[n]){bool ok=true;for(int r:m)if(!win[r])ok=false;if(ok){win[n]=1;ch=true;break;}}}
 printf("상태 %zu%s 전략 %s\n",gs.size(),gs.size()>=LIM?" (한도)":"",win[0]?"있음":"없음");}
