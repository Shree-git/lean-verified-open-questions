// AI checks only. Summary exhaustion for the P(n) lower bound (see PROOF.md, section "Residual orders").
#include <cstdio>
#include <cstdlib>
#include <algorithm>
typedef long long ll;
static ll fl(ll a, ll r){ ll q=a/r; if((a%r)!=0 && ((a<0)!=(r<0))) q--; return q; }
// upper bound on the sum of the t smallest of an integer list of length r and sum A
static ll f(ll r, ll A, ll t){ if(r==0) return 0; ll v=fl(A,r); ll u=A-r*v; return t*v+std::max(0LL,t-r+u); }
static ll Efun(ll k){ ll best=-1; for(ll s=0;s*s<=k+1;s++){ ll q=(k-s)/(2*s+1), r=(k-s)%(2*s+1); ll c=s*s+q+std::min(r,2*s+2-r); if(best<0||c<best) best=c;} return best; }
int main(int argc,char**argv){
  ll klo=atoll(argv[1]), khi=atoll(argv[2]);
  for(ll k=klo;k<=khi;k++){
    ll n=2*k+1, D=Efun(k)-2;
    if(!(k>=2*D+1)){ printf("k=%lld D=%lld PRECOND_FAIL\n",k,D); continue; }
    ll tuples=0, left=0; ll maxhused=0;
    for(ll a=1;a<=2*D+1;a++) for(ll b=0;b<a;b++){
      if(((a-b)&1)==0) continue;
      ll s=(a-b-1)/2, m=n-a-b;
      // largest h for which Lemma S' applies to this tuple
      ll H=0;
      bool okb = (b==0) || (k>=s+2*b);
      if(okb) for(ll h=1;;h++){ ll Dh=D+h*h+h; if(!(k>D+Dh)) break; if(b==0 && !((k-s)*(k-Dh)>(s+1)*k)) break; H=h; }
      for(ll L0=a*(a-1)/2; L0<=a*D; L0++) for(ll H0=b*(b-1)/2; H0<=b*D; H0++){
        tuples++;
        ll M0=(a-b)*k-L0+H0; bool ex=false;
        for(ll h=0;h<=H && !ex;h++){
          ll Dh=D+h*h+h; // exclusion if 2Z < k-Dh
          for(int side=0; side<2 && !ex; side++){
            ll x = side==0 ? k-h : k+1+h;
            for(ll q=0;q<=b && !ex;q++){
              ll c=x-s-2*q; if(c<0||c>m||s+q>a) continue;
              ll Z=-s*k+f(a,L0,s+q)+f(b,H0,b-q)-H0+f(m,M0,c);
              if(2*Z<k-Dh){ ex=true; if(h>maxhused) maxhused=h; }
            }
          }
        }
        if(!ex){ left++; if(left<=5) printf("  LEFT k=%lld a=%lld b=%lld L0=%lld H0=%lld H=%lld\n",k,a,b,L0,H0,H); }
      }
    }
    printf("k=%lld n=%lld D=%lld tuples=%lld left=%lld maxh=%lld\n",k,n,D,tuples,left,maxhused); fflush(stdout);
  }
}
