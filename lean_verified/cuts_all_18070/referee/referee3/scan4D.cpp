// Referee 3: for all odd 23<=n<=10^6 compute C(n) exactly (per odd x<=sqrt(2n+1)+2, nearest odd y on
// both sides of n/x; cost is convex piecewise-linear in y), check facts (2), list n with k<=4D.
// Cross-check against brute force for n<=3001.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
ll Cfast(ll n){ ll b=LLONG_MAX; ll X=(ll)sqrtl(2*n+1)+3;
  for(ll x=1;x<=X;x+=2){ ll q=n/x; for(ll y=q-3;y<=q+3;y++) if(y>=1&&(y&1)) b=min(b,(x+y+llabs(n-x*y))/2);} return b;}
ll Cbrute(ll n){ ll b=LLONG_MAX; for(ll x=1;x<=n+1;x+=2)for(ll y=x;x+y<=n+1;y+=2)b=min(b,(x+y+llabs(n-x*y))/2); return b;}
int main(){ int mism=0; for(ll n=3;n<=3001;n+=2) if(Cfast(n)!=Cbrute(n)){mism++;printf("MISMATCH %lld\n",n);}
  printf("C cross-check n<=3001 mismatches=%d\n",mism);
  ll f2=0,cnt=0; vector<ll> R; double minratio=1e9;
  for(ll n=23;n<=1000000;n+=2){ ll k=n/2,C=Cfast(n),D=C-3; cnt++;
    if(!(D>=0 && k>2*D && 5*k-2*D>=(D+1)*(D+1))) f2++;
    if(((C-1-k)%2+2)%2) {printf("PARITY FAIL %lld\n",n);}
    if(k<=4*D) R.push_back(n);
    if(C<sqrtl((long double)n)-1e-9) printf("C<sqrt n at %lld\n",n);
  }
  printf("odd orders 23..10^6 scanned=%lld facts(2) failures=%lld\nk<=4D orders:",cnt,f2);
  for(ll n:R)printf(" %lld",n); printf("\n");
}
