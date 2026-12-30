// real grids, rpaheui advance(): find nz-cycles through B with growth>=1 etc, check words are in wall.txt
#include <bits/stdc++.h>
using namespace std; enum{B,R,A,D,S,P,H}; const char*NM="BRADSPH";
static string canon(const string&w){ string m=w; for(size_t i=1;i<w.size();i++){ string q=w.substr(i)+w.substr(0,i); if(q<m)m=q;} return m; }
int main(int c,char**v){ mt19937_64 g(atoi(v[1])); set<string> ok; {ifstream f("wall.txt"); string w,l; while(getline(f,l)){ ok.insert(l.substr(0,l.find(' '))); }}
 long n=0,cy=0,miss=0; set<string> seen; auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<45) for(int rep=0;rep<2000;rep++){ n++;
  int h=1+g()%5,w=1+g()%7; if(h*w<7)continue; vector<int> len(h); int mx=0; for(auto&x:len){x=1+g()%w;mx=max(mx,x);} // ragged rows
  vector<vector<int>> G(h); int tot=0; for(int i=0;i<h;i++){G[i].assign(len[i],-1);tot+=len[i];} if(tot<7)continue;
  int vow[7]; for(int k=0;k<7;k++){ int i,j; do{i=g()%h;j=g()%len[i];}while(G[i][j]>=0); G[i][j]=k; int bias=g()%3; vow[k]= (k==A||k==D)? (bias?8+g()%4:g()%8):(int)(g()%12); }
  // directions 0R 1D 2L 3U
  auto adv=[&](int&r,int&c,int d,int s){ if(d==0){ c=(mx<c+s)?0:c+s; } else if(d==2){ c=c<s?(int)len[r]-1:c-s; } else if(d==1){ if(h<=r+s){ int i=0; while(i<h&&!(c<len[i]))i++; r=i;} else r+=s; } else { if(r<s){ int i=h-1; while(i>=0&&!(c<len[i]))i--; r=i<0?0:i; } else r-=s; } };
  // B cell start states
  int br=-1,bc=-1; for(int i=0;i<h;i++)for(int j=0;j<len[i];j++)if(G[i][j]==B){br=i;bc=j;}
  for(int sd=0;sd<8;sd++){ int r=br,cc=bc,d=sd&3,s=1+(sd>>2); set<array<int,4>> vis; string word; vector<pair<array<int,4>,size_t>> tr; map<array<int,4>,size_t> at;
    for(int st=0;st<4000;st++){ int cell=(r>=0&&r<h&&cc>=0&&cc<len[r])?G[r][cc]:-1; if(cell==P||cell==H) break; array<int,4> key{r,cc,d,s}; 
      if(cell==B||cell>=0){ auto it=at.find(key); if(it!=at.end()){ string l=word.substr(it->second); int b=0,rr=0,a=0,dd=0; for(char x:l){b+=x=='B';rr+=x=='R';a+=x=='A';dd+=x=='D';}
          if(b&&rr&&a&&rr+dd-a-b>=1&&dd<=2*a+b-1){ cy++; string m=canon(l); if(seen.insert(m).second&&!ok.count(m)){ miss++; printf("MISS %s\n",m.c_str()); } } break; } at[key]=word.size(); }
      if(cell>=0){ if(cell!=S) word+=NM[cell]; int t=vow[cell]; if(t<8){ d=t&3; s=1+(t>>2);} else { bool vert=d&1; if(t==8){ if(vert)d^=2; } else if(t==9) d^=2; else if(t==10){ if(!vert)d^=2; } } }
      adv(r,cc,d,s); } } }
 printf("grids %ld cycles %ld distinct %zu missing %ld\n",n,cy,seen.size(),miss); }
