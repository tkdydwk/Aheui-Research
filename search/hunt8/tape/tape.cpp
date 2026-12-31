// 스택 0 과 (쓰기만 하다가 고른 뒤 쓰는) 스택 i. 글자는 새로 만들 수 없다. 입력 순열 p 를 1..n 순으로 내보낼 수 있는가
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;
int n;bool R;long cap=3000000;
struct St{string a,b;/*top at back*/char r,ip,out,ph;bool operator<(const St&o)const{return tie(a,b,r,ip,out,ph)<tie(o.a,o.b,o.r,o.ip,o.out,o.ph);}string key()const{string k=a+"|"+b+"|";k+=char('0'+r);k+=char('0'+ip);k+=char('0'+out);k+=char('0'+ph);return k;}};
int solve(const vector<int>&p){ // p 끝에 0
 unordered_set<string> V;vector<St> st;St s{"","",0,0,0,0};st.push_back(s);V.insert(s.key());int m=p.size();
 auto need=[&](St&t){ // 이미 찍은 글자는 지워도 된다(남겨 두면 막기만 한다): 표로 바꿈
  // 살아 있는가
  for(int c=t.out;c<=n;c++){bool in=false;for(int j=t.ip;j<m;j++)if(p[j]==c)in=true;if(!in){if(t.ph==0)in=t.a.find(char('0'+c))!=string::npos;in=in||t.b.find(char('0'+c))!=string::npos||(R&&t.r==c&&t.r>0);}if(!in)return false;}return true;};
 auto add=[&](St t){ if(t.ph==1)t.a="";if(!need(t))return;
   // 찍은 글자는 'x' 로 (겹치면 하나)
   for(string*z:{&t.a,&t.b}){string o;for(char c:*z){if(c!='x'&&c-'0'<t.out)c='x';if(o.size()&&o.back()==c)continue;o+=c;}*z=o;}
   if(t.r&&t.r<t.out)t.r=0; if(t.b.size()>2*n+2)return; string k=t.key();if(V.insert(k).second)st.push_back(t);};
 while(st.size()){if((long)V.size()>cap)return -1;St t=st.back();st.pop_back();if(t.out==n+1)return 1;
  string&c=t.ph?t.b:t.a;
  if(t.ip<m){St q=t;(q.ph?q.b:q.a)+=char('0'+p[t.ip]);if(q.ph&&R)q.r=p[t.ip];q.ip++;add(q);}
  if(c.size()){char x=c.back();{St q=t;(q.ph?q.b:q.a).pop_back();add(q);}
   if(x!='x'&&x-'0'==t.out){St q=t;q.out++;add(q);}
   if(t.ph==0){St q=t;q.b+=x;if(R)q.r=x=='x'?0:x-'0';add(q);}
   else if(R){St q=t;q.r=x=='x'?0:x-'0';add(q);if(t.r){St w=t;w.b+=char('0'+t.r);add(w);}}}
  if(t.ph==0){St q=t;q.ph=1;add(q);}}
 return 0;}
int main(int ac,char**av){n=atoi(av[1]);R=atoi(av[2]);int show=atoi(av[3]);vector<int> p(n);iota(p.begin(),p.end(),1);int bad=0,tot=0,un=0;mt19937 r(1);bool rnd=ac>4;int T=rnd?atoi(av[4]):INT_MAX;
 do{if(rnd)shuffle(p.begin(),p.end(),r);vector<int> q=p;q.push_back(0);int z=solve(q);tot++;if(z==0){bad++;if(bad<=show){for(int x:p)printf("%d ",x);puts("");fflush(stdout);}}if(z<0)un++;if(tot>=T)break;}while(rnd||next_permutation(p.begin(),p.end()));
 printf("n%d R%d unsolvable %d / %d unknown %d\n",n,R,bad,tot,un);}
