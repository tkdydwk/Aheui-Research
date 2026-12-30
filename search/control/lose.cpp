// word-level check: run u v^w symbolically (all B nonzero), find loss by one digit (change 8) or two digits (small changes)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
struct E{ u64 c; vector<u64> k; };
static const int ND=40;
int main(int ac,char**av){ int NC=atoi(av[1]), ph=atoi(av[2]); // NC const chars first, then phase: index i>=NC is newline iff (i-NC+ph)%4==3
  ifstream f("lasso.txt"); string t,w; int cnt; map<string,map<string,int>> res; map<string,string> ex; int maxr=0,maxs=0; ofstream o("left_"+string(av[1])+"_"+av[2]+".txt");
  while(f>>t>>w>>cnt){ size_t b=w.find('|'); string u=w.substr(0,b),v=w.substr(b+1);
    deque<E> q; int rd=0; string out="none"; vector<int> dig; int st=0; 
    for(;st<900;st++){ char c=st<(int)u.size()?u[st]:v[(st-u.size())%v.size()];
      if(c=='R'){ E e; e.c=0; e.k.assign(ND,0); if(rd<NC) e.c=rd==NC-1?10:57; else if((rd-NC+ph)%4==3) e.c=10; else { if(rd-NC>=ND){out="reads";break;} e.k[rd-NC]=1; dig.push_back(rd-NC);} rd++; q.push_back(e); }
      else if(c=='D'){ if(!q.empty()) q.push_front(q[0]); }
      else if(c=='B'){ if(!q.empty()){ bool z=q[0].c==0; for(u64 x:q[0].k) z&=x==0; if(z){ out="zero"; break; } q.pop_front(); } }
      else if(c=='A'){ if(q.size()>=2){ E e=q[0]; e.c+=q[1].c; for(int i=0;i<ND;i++) e.k[i]+=q[1].k[i]; q.pop_front();q.pop_front();q.push_back(e);} }
      if(q.size()>400){ out="big"; break; }
      if(c=='B'||c=='A'){ bool L=false; for(int d:dig){ bool z=true; for(auto&e:q) if(e.k[d]*8!=0){z=false;break;} if(z){L=true; out="lost1"; break;} }
        if(!L) for(size_t a=0;a<dig.size()&&!L;a++) for(size_t bb=0;bb<dig.size()&&!L;bb++) if(a!=bb) for(u64 x=2;x<=8&&!L;x+=2) for(long long y=-8;y<=8&&!L;y+=2) if(y){ bool z=true; for(auto&e:q) if(e.k[dig[a]]*x+e.k[dig[bb]]*(u64)y!=0){z=false;break;} if(z){ L=true; out="lost2"; } }
        if(L){ maxr=max(maxr,rd); maxs=max(maxs,st); break; } } }
    // classify S / pair for the loop
    if(out!="lost1"&&out!="lost2"){ int h=1; auto step=[&](char c){ if(c=='D')h++; else if(c=='B')h=max(1,h-1); else if(c=='A')h=h<=3?1:h-2; }; for(int k=0;k<60;k++)for(char c:v)step(c); bool bad=false,pr=false; int uu=0; for(int k=0;k<3;k++)for(char c:v){ if(c=='D')h++; else if(c=='B'){ if(h==1){ if(k&&!uu)bad=true; uu=0;} else h--; } else if(c=='A'){ if(h==1){ if(k){pr=true; if(!uu)bad=true;} uu=0; } else { uu++; h-=2; if(!h){h=1;uu=0;} } } }
      string cl=bad?"bad":pr?"pair":"S"; res[t][out+" "+cl]++; ex[t+out+cl]=w; o<<t<<" "<<w<<" "<<out<<" "<<cl<<"\n"; } else res[t][out]++; }
  printf("NC %d ph %d maxreads %d maxsteps %d:",NC,ph,maxr,maxs); for(auto&a:res)for(auto&b:a.second)printf(" [%s %s %d]",a.first.c_str(),b.first.c_str(),b.second); puts(""); }
