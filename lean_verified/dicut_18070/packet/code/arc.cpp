// Arc-level: (a) exhaustive over ALL labelled tournaments of order n<=7; (b) P(T) for a tournament read from stdin.
#include <bits/stdc++.h>
using namespace std;
static int P_of(int n,const vector<uint32_t>&out){ int best=0; uint32_t full=(1u<<n)-1;
  for(uint32_t X=0;X<=full;++X){ int a=0,b=0; for(int v=0;v<n;++v){ if(X>>v&1) a+=__builtin_popcount(out[v]&~X&full); else b+=__builtin_popcount(out[v]&X);} best=max(best,min(a,b)); } return best;}
int main(int argc,char**argv){
  if(string(argv[1])=="all"){ for(int n=1;n<=7;n+=2){ vector<pair<int,int>> pr; for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)pr.push_back({i,j});
      int m=pr.size(), mn=INT_MAX; long cnt=0; for(long c=0;c<(1L<<m);++c){ vector<uint32_t> out(n,0); for(int e=0;e<m;++e){ auto[i,j]=pr[e]; if(c>>e&1) out[i]|=1u<<j; else out[j]|=1u<<i;} mn=min(mn,P_of(n,out)); ++cnt;}
      printf("n=%d tournaments=%ld minP=%d\n",n,cnt,mn);} return 0;}
  int n; while(cin>>n){ vector<uint32_t> out(n,0); for(int i=0;i<n;++i)for(int j=0;j<n;++j){int x;cin>>x; if(x) out[i]|=1u<<j;}
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j) if(((out[i]>>j)&1)==((out[j]>>i)&1)) {puts("not a tournament");return 1;}
    printf("n=%d P(T)=%d\n",n,P_of(n,out)); }
}
