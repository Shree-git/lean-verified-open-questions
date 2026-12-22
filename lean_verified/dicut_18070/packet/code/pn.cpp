// P(n) for odd n by Landau score enumeration; P(T) = max_X min(e(X,Y),e(Y,X)) evaluated
// via 2*min = |X|(n-|X|) - 2|sum_X d^+ - |X|k|  (all |X|, no bisection restriction).
// Independent of the bisection reduction / C(n) formula; no seeding.
#include <bits/stdc++.h>
using namespace std;
using I=int64_t; constexpr int N=25, W=320; using B=bitset<W>;
static I memo[N+1][N+1][N*N/2+N];
static B reach[N+1][N+1], mask[N+1];
static int last_[N],wit[N],n,k,best2; static I seen,pruned;
static int tri(int p){return p*(p-1)/2;}
static int lo(int p,int prev,int sum){return max(prev,tri(p+1)-sum);}
static int hi(int p,int sum){return min(n-1,(n*k-sum)/(n-p));}
static I ways(int p,int prev,int sum){ if(p==n)return sum==n*k; I&a=memo[p][prev][sum]; if(a!=-1)return a; a=0;
  for(int x=lo(p,prev,sum);x<=hi(p,sum);++x)a+=ways(p+1,x,sum+x); return a;}
static void setmask(){ // A with j(n-j)-2|A-jk| >= best2
  for(int j=0;j<=n;++j){mask[j].reset(); for(int A=0;A<W;++A) if(j*(n-j)-2*abs(A-j*k)>=best2) mask[j].set(A);} }
static bool hit(int p){ for(int j=0;j<=p;++j) if((reach[p][j]&mask[j]).any()) return true; return false;}
static int val2(int p){ int m=INT_MIN; for(int j=0;j<=n;++j) for(int A=0;A<W;++A) if(reach[p][j][A]) m=max(m,j*(n-j)-2*abs(A-j*k)); return m;}
static void dfs(int p,int prev,int sum){
  if(best2<INT_MAX && hit(p)){pruned+=ways(p,prev,sum);return;}
  if(p==n){ if(sum==n*k){++seen; int v=val2(p); if(v<best2){best2=v;copy(last_,last_+n,wit);setmask();}} return;}
  for(int x=lo(p,prev,sum);x<=hi(p,sum);++x){ if(!ways(p+1,x,sum+x))continue; last_[p]=x;
    reach[p+1][0]=reach[p][0];
    for(int j=1;j<=p+1;++j) reach[p+1][j]=reach[p][j]|(reach[p][j-1]<<x);
    dfs(p+1,x,sum+x);} }
int main(int argc,char**argv){ int nmax=argc>1?atoi(argv[1]):21; int nmin=argc>2?atoi(argv[2]):1;
  for(n=nmin;n<=nmax;n+=2){ k=n/2; memset(memo,-1,sizeof memo); for(auto&r:reach)for(auto&b:r)b.reset(); reach[0][0].set(0);
    best2=INT_MAX; seen=pruned=0; I cnt=ways(0,0,0); dfs(0,0,0);
    if(seen+pruned!=cnt) return 2;
    cout<<n<<" count="<<cnt<<" leaves="<<seen<<" 2P="<<best2<<" P="<<best2/2.0<<" wit:"; for(int i=0;i<n;++i)cout<<" "<<wit[i]; cout<<endl; }
}
