// Referee 3: B(n) directly from the definition over ALL labelled tournaments, n=3,5,7.
// B(T)=max over |X|=floor(n/2) of min(e(X,Y),e(Y,X)); also checks B(T)=k(k+1)/2-mu(T) for every T.
#include <bits/stdc++.h>
int main(){ for(int n=3;n<=7;n+=2){ int k=n/2; std::vector<std::pair<int,int>> E;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j});
  int m=E.size(); long long Bmin=1e9; long long bad=0;
  for(long long o=0;o<(1LL<<m);o++){ int adj[7][7]={0}; int out[7]={0};
    for(int e=0;e<m;e++){auto[i,j]=E[e]; if(o>>e&1){adj[i][j]=1;out[i]++;} else {adj[j][i]=1;out[j]++;}}
    int B=-1, mu=1e9;
    for(int X=0;X<(1<<n);X++) if(__builtin_popcount(X)==k){ int xy=0,yx=0,S=0;
      for(int i=0;i<n;i++)for(int j=0;j<n;j++) if(adj[i][j]){ bool a=X>>i&1,b=X>>j&1; if(a&&!b)xy++; if(!a&&b)yx++; }
      for(int i=0;i<n;i++) if(X>>i&1) S+=out[i]-k;
      B=std::max(B,std::min(xy,yx)); mu=std::min(mu,abs(S)); }
    if(B!=k*(k+1)/2-mu) bad++;
    Bmin=std::min<long long>(Bmin,B); }
  printf("n=%d tournaments=%lld B(n)=%lld reduction_failures=%lld\n",n,1LL<<m,Bmin,bad);} }
