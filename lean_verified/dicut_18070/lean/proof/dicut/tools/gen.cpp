// Emits the box-split certificate trees (preorder; 0 = split, 1 + code = leaf) for every (a, b) of one k. AI checks only.
// usage: gen k [a]; build: g++ -O2 -o gen gen.cpp
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
typedef long long ll;
static ll fl(ll a, ll r){ ll q=a/r; if((a%r)!=0 && ((a<0)!=(r<0))) q--; return q; }
static ll f(ll r, ll A, ll t){ if(r==0) return 0; ll v=fl(A,r); ll u=A-r*v; return t*v+std::max(0LL,t-r+u); }
static ll Efun(ll k){ ll best=-1; for(ll s=0;s*s<=k+1;s++){ ll q=(k-s)/(2*s+1), r=(k-s)%(2*s+1); ll c=s*s+q+std::min(r,2*s+2-r); if(best<0||c<best) best=c;} return best; }
ll k,n,D,a,b,s,m,H; std::vector<ll> out; bool bad=false;
ll leaf(ll L1,ll L2,ll H1,ll H2){
  for(ll h=0;h<=H;h++){ ll Dh=D+h*h+h; for(int side=0;side<2;side++){ ll x= side==0? k-h : k+1+h;
    for(ll q=0;q<=b;q++){ ll c=x-s-2*q; if(c<0||c>m||s+q>a) continue;
      ll Z=-s*k+f(a,L2,s+q)+f(b,H2,b-q)-H1+f(m,(a-b)*k-L1+H2,c);
      if(2*Z<k-Dh) return (h*2+side)*64+q; }}}
  return -1; }
void rec(ll L1,ll L2,ll H1,ll H2){ ll c=leaf(L1,L2,H1,H2); if(c>=0){ out.push_back(1+c); return; }
  if(L1==L2&&H1==H2){ bad=true; return; } out.push_back(0);
  if(L2-L1>=H2-H1){ ll mid=fl(L1+L2,2); rec(L1,mid,H1,H2); rec(mid+1,L2,H1,H2);} else { ll mid=fl(H1+H2,2); rec(L1,L2,H1,mid); rec(L1,L2,mid+1,H2);} }
int main(int argc,char**argv){ k=atoll(argv[1]); ll aOnly=argc>2?atoll(argv[2]):-1; n=2*k+1; D=Efun(k)-2;
  for(a=1;a<=2*D+1;a++){ if(aOnly>=0&&a!=aOnly) continue; for(b=0;b<a;b++){ if(((a-b)&1)==0) continue; s=(a-b-1)/2; m=n-a-b; H=0;
    bool okb=(b==0)||(k>=s+2*b);
    if(okb) for(ll h=1;;h++){ ll Dh=D+h*h+h; if(!(k>D+Dh)) break; if(b==0 && !((k-s)*(k-Dh)>(s+1)*k)) break; H=h; }
    out.clear(); rec(a*(a-1)/2,a*D,b*(b-1)/2,b*D);
    printf("%lld %lld %zu :", a, b, out.size()); for(ll v:out) printf(" %lld",v); printf("\n"); }}
  if(bad) fprintf(stderr,"BAD\n"); }
