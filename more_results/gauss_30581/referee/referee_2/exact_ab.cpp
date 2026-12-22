// Independent exact test of assertions A and B.
// A sum of roots of unity sum_k zeta_n^{e_k} is zero iff sum_k x^{e_k} == 0 mod Phi_n(x) in Z[x].
// We keep the reduced integer vector (power basis of Z[zeta_n]) incrementally; no floats, no hashing.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
static ll md(ll a, ll m){ a%=m; if(a<0) a+=m; return a; }
static ll gcdl(ll a, ll b){ while(b){ ll t=a%b; a=b; b=t;} return llabs(a); }
static int mobius(ll n){ int r=1; for(ll p=2;p*p<=n;p++) if(n%p==0){ n/=p; if(n%p==0) return 0; r=-r; } if(n>1) r=-r; return r; }
static ll phi(ll n){ ll r=n; for(ll p=2;p*p<=n;p++) if(n%p==0){ while(n%p==0) n/=p; r-=r/p; } if(n>1) r-=r/n; return r; }
static ll inv(ll a, ll m){ a=md(a,m); for(ll x=1;x<m;x++) if(a*x%m==1) return x; if(m==1) return 0; fprintf(stderr,"noinv\n"); exit(1); }
struct Cyc { ll n, f; vector<ll> Phi; vector<vector<ll>> R; };
// Phi_n = prod_{d|n} (1-x^d)^{mu(n/d)} for n>1, truncated at degree phi(n) (exact).
static Cyc make(ll n){
  Cyc C; C.n=n; C.f=phi(n); ll f=C.f; vector<ll> p(f+1,0); p[0]=1;
  if(n==1){ C.Phi={-1,1}; } else {
    for(ll d=1; d<=n; d++) if(n%d==0){ int mu=mobius(n/d); if(mu==0) continue;
      if(mu==1){ for(ll i=f;i>=d;i--) p[i]-=p[i-d]; }
      else { for(ll i=d;i<=f;i++) p[i]+=p[i-d]; } }
    C.Phi=p; }
  if(C.Phi[f]!=1){ fprintf(stderr,"Phi not monic n=%lld\n",n); exit(1);} 
  C.R.assign(n, vector<ll>(f,0)); C.R[0][0]=1; if(f==1 && n==1){ /* zeta_1 = 1 */ }
  for(ll j=1;j<n;j++){ vector<ll>& a=C.R[j]; const vector<ll>& b=C.R[j-1]; ll top=b[f-1];
    for(ll i=f-1;i>=1;i--) a[i]=b[i-1]; a[0]=0; if(top) for(ll i=0;i<f;i++) a[i]-=top*C.Phi[i]; }
  // self-check: x^n == 1 mod Phi_n
  { const vector<ll>& b=C.R[n-1]; ll top=b[f-1]; vector<ll> a(f,0); for(ll i=f-1;i>=1;i--) a[i]=b[i-1]; if(top) for(ll i=0;i<f;i++) a[i]-=top*C.Phi[i];
    for(ll i=0;i<f;i++) if(a[i]!=(i==0)){ fprintf(stderr,"x^n!=1 n=%lld\n",n); exit(1);} }
  return C;
}
static int v2(ll W){ int a=0; while(W%2==0){W/=2;a++;} return a; }
struct Stat { ll tested=0, zeros=0, mism=0; };
// mode 0 = A (twist zeta_P^c), mode 1 = B (no twist, P=1)
static void run(const Cyc& C, int mode, ll W, ll P, ll c, ll u, ll b, ll Lmax, Stat& st, FILE* lg){
  ll n=C.n, f=C.f; int a=v2(W);
  ll T=W; if(mode==0){ if((a==1 && (b&1)) || (a>=2 && !(b&1))) T=W/2; }
  ll d=0; if(mode==1){ if(a>=2){ d=md((W/2-b)*inv(u,W),W); } else { ll nn=W/2; ll d0= nn==1?0: md(-b*inv(u,nn),nn); d = (d0%2==1)? d0 : d0+nn; d=md(d,W);} 
    if(d%2==0 || md(u*d+b,W)!=W/2){ fprintf(stderr,"bad d W=%lld u=%lld b=%lld d=%lld\n",W,u,b,d); exit(1);} }
  vector<ll> acc(f);
  for(ll A=-W/2; A<-W/2+W; A++){
    fill(acc.begin(),acc.end(),0); ll nz=0;
    for(ll L=1; L<=Lmax; L++){
      ll k=A+L-1; ll km=md(k,n);
      ll Qk = md(md(u,W)*md(km*km,W)%W + md(b,W)*md(km,W),W);
      ll e = mode==0 ? md(c*md(k,P)*W + P*Qk, n) : Qk;
      const vector<ll>& r=C.R[e];
      for(ll i=0;i<f;i++) if(r[i]){ bool was=acc[i]!=0; acc[i]+=r[i]; bool now=acc[i]!=0; nz+= (ll)now-(ll)was; }
      bool zero = (nz==0);
      bool pred;
      if(mode==0) pred = (L % (P*T) == 0);
      else { ll D=2*A+L-1; pred = (L%W==0) || (md(D-d,W)==0); }
      st.tested++; if(zero) st.zeros++;
      if(zero!=pred){ st.mism++; if(st.mism<=10) fprintf(lg,"MISMATCH mode=%d W=%lld P=%lld c=%lld u=%lld b=%lld A=%lld L=%lld zero=%d pred=%d\n",mode,W,P,c,u,b,A,L,(int)zero,(int)pred); }
    }
  }
}
int main(int argc,char**argv){
  // config lines from stdin: "A W P maxb" or "B W maxb"
  char kind[4]; ll W,P,nb;
  while(scanf("%3s",kind)==1){
    if(kind[0]=='A'){ if(scanf("%lld %lld %lld",&W,&P,&nb)!=3) break; if(gcdl(W,P)!=1||P<3){fprintf(stderr,"bad cfg\n");return 1;}
      Cyc C=make(W*P); Stat st; ll units[3]={1,-1,0}; // u values: 1, -1, and a further unit
      ll u3=1; for(ll x=2;x<W;x++) if(gcdl(x,W)==1){ u3=x; if(x>2) break; } units[2]=u3;
      vector<ll> bs; if(nb>=W) for(ll x=0;x<W;x++) bs.push_back(x); else { for(ll x=0;x<nb;x++) bs.push_back(x); bs.push_back(W-1); }
      vector<ll> cs={1}; if(P>2) cs.push_back(P-1);
      for(ll u:units){ ll uu=md(u,W); if(W==1) uu=1; if(gcdl(uu,W)!=1) continue; for(ll b:bs) for(ll c:cs) run(C,0,W,P,c,uu,b,P*W,st,stdout); }
      printf("A W=%lld P=%lld tested=%lld zeros=%lld mismatches=%lld\n",W,P,st.tested,st.zeros,st.mism); fflush(stdout);
    } else { if(scanf("%lld %lld",&W,&nb)!=2) break; Cyc C=make(W); Stat st; int a=v2(W); ll nn=W>>a;
      vector<ll> us; if(a>=2){ us.push_back(1); us.push_back(W-1); for(ll x=3;x<W;x+=2) if(gcdl(x,W)==1){ us.push_back(x); break; } }
      else { // a=1: u even, coprime to n
        for(ll x=2;x<W && us.size()<3;x+=2) if(gcdl(x,nn)==1) us.push_back(x); if(nn==1) us={0,2}; }
      vector<ll> bs; if(nb>=W) for(ll x=1;x<W;x+=2) bs.push_back(x); else { for(ll x=1;x<2*nb;x+=2) bs.push_back(x); bs.push_back(W-1); bs.push_back(W/2+ ((W/2)%2?0:1)); }
      for(ll u:us) for(ll b:bs) run(C,1,W,1,1,u,b,2*W,st,stdout);
      printf("B W=%lld tested=%lld zeros=%lld mismatches=%lld\n",W,st.tested,st.zeros,st.mism); fflush(stdout);
    }
  }
}
