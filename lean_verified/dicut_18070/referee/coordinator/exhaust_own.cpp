// Coordinator's own summary exhaustion for PROOF.md Section 7, written from the text.
#include <bits/stdc++.h>
typedef long long ll;
static ll Edirect(ll k){ ll best=LLONG_MAX; for(ll s=0; s<=k && (best==LLONG_MAX || s*s<=best); s++){ ll tmax=k/(2*s+1)+2; for(ll t=0;t<=tmax;t++){ ll c=s*s+t+llabs(k-2*s*t-s-t); if(c<best)best=c; } } return best; }
static ll fdiv(ll A,ll r){ ll v=A/r; if(A%r!=0 && ((A<0)!=(r<0))) v--; return v; }
// upper bound for the sum of the t smallest entries of an integer list of length r and sum A
static ll f(ll r,ll A,ll t){ if(t==0) return 0; ll v=fdiv(A,r), u=A-r*v; ll x=t-r+u; return t*v+(x>0?x:0); }
int main(int argc,char**argv){ ll lo=atoll(argv[1]),hi=atoll(argv[2]); int capH=argc>3?atoi(argv[3]):1000;
 for(ll k=lo;k<=hi;k++){ ll n=2*k+1, E=Edirect(k), D=E-2; if(D<0||k<2*D+1){ printf("k=%lld PRECOND_FAIL D=%lld\n",k,D); continue; }
  ll tuples=0,left=0; int maxh=0;
  for(ll a=1;a<=2*D+1;a++) for(ll b=(a+1)%2;b<a;b+=2){ ll s=(a-b-1)/2, m=n-a-b; if(m<0){ continue; }
   // level cap
   int H=0; for(int h=1;h<=capH;h++){ ll Dh=D+(ll)h*h+h; bool ok=(k>D+Dh); if(ok){ if(b==0) ok=((k-s)*(k-Dh)>(s+1)*k); else ok=(k>=s+2*b); } if(!ok) break; H=h; }
   for(ll L0=a*(a-1)/2;L0<=a*D;L0++) for(ll H0=b*(b-1)/2;H0<=b*D;H0++){ tuples++; ll M0=(a-b)*k-L0+H0; bool excl=false;
     for(int h=0;h<=H && !excl;h++){ ll Dh=D+(ll)h*h+h; for(int side=0;side<2 && !excl;side++){ ll x= side? k+1+h : k-h; for(ll q=0;q<=b && !excl;q++){ if(s+q>a) break; ll c=x-s-2*q; if(c<0||c>m) continue;
        ll Z=-s*k+f(a,L0,s+q)+(b? f(b,H0,b-q):0)-H0+(m? f(m,M0,c):0); if(2*Z<k-Dh){ excl=true; if(h>maxh) maxh=h; } } } }
     if(!excl) left++; } }
  printf("k=%lld n=%lld D=%lld tuples=%lld left=%lld maxh=%d\n",k,n,D,tuples,left,maxh); }
 return 0; }
