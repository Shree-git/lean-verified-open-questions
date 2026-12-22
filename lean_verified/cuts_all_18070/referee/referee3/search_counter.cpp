// Referee 3: adversarial search for Landau-valid score sequences with d = k-2mu < C(n)-1,
// i.e. mu > (k-C+1)/2, for odd 23<=n<=N. Two parts:
//  (S) structured: low block (a vertices), middle (m) and high block (b) built from balanced/near-balanced
//      values with all a<=2D+3,b<=a, low/high totals in range, middle values spread +-r; plus "construction
//      neighbourhoods" (perturb the extremal construction scores by random unit transfers);
//  (L) local search: random Landau sequences, hill-climb on (mu, -#near-zero k-sums) by unit transfers.
// mu computed exactly by bitset subset-sum DP over all k-subsets.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int n,k; mt19937_64 rng(12345);
ll Cn(ll n){ ll b=LLONG_MAX; ll X=(ll)sqrtl(2*n+1)+3; for(ll x=1;x<=X;x+=2){ll q=n/x; for(ll y=q-3;y<=q+3;y++) if(y>=1&&(y&1)) b=min(b,(x+y+llabs(n-x*y))/2);} return b;}
bool landau(vector<int> d){ sort(d.begin(),d.end()); ll s=0; for(int r=0;r<n;r++){ if(d[r]<0||d[r]>n-1) return false; s+=d[r]; if(s<(ll)(r+1)*r/2) return false;} return s==(ll)n*k; }
// returns mu and number of k-sums within [-(mu+2), mu+2] window (secondary score)
pair<int,int> mu_of(const vector<int>& d){
  int W=k*(n-1)+64; int words=(W+63)/64;
  vector<vector<uint64_t>> dp(k+1, vector<uint64_t>(words,0)); dp[0][0]=1;
  int cnt=0;
  for(int x:d){ cnt++; int ws=x/64, bs=x%64;
    for(int j=min(cnt,k);j>=1;j--){ auto &dst=dp[j]; auto &src=dp[j-1];
      for(int w=words-1;w>=ws;w--){ uint64_t v=src[w-ws]<<bs; if(bs && w-ws-1>=0) v|=src[w-ws-1]>>(64-bs); dst[w]|=v; } } }
  int T=k*k; auto bit=[&](int s){ return s>=0 && s<words*64 && (dp[k][s/64]>>(s%64)&1); };
  int mu=0; while(!bit(T+mu)&&!bit(T-mu)) mu++;
  int near=0; for(int z=-(mu+3);z<=mu+3;z++) near+=bit(T+z);
  return {mu,near};
}

int main(int argc,char**argv){ int N0=atoi(argv[1]),N1=atoi(argv[2]),mode=atoi(argv[3]),budget=atoi(argv[4]);
  rng.seed(1000+N0*7+mode);
  ll totalEval=0, found=0;
  for(n=N0;n<=N1;n+=2){ k=n/2; int C=Cn(n); int need=(k-C+1)/2; int D=C-3;
    int bestmu=-1; ll evals=0, attained=0;
    auto eval=[&](vector<int>& d)->pair<int,int>{ auto r=mu_of(d); evals++;
      if(r.first>bestmu)bestmu=r.first; if(r.first==need)attained++;
      if(r.first>need){found++; printf("COUNTEREXAMPLE n=%d mu=%d need=%d seq:",n,r.first,need); for(int x:d)printf(" %d",x); printf("\n");}
      return r; };
    if(mode==1){ // exhaustive balanced summaries: low a (balanced total L0), high b (balanced H0), middle balanced
      for(int a=1;a<=2*D+1;a++) for(int b=0;b<=a;b++){ int m=n-a-b; if(m<1) continue;
        for(int L0=a*(a-1)/2;L0<=a*D;L0++) for(int H0=b*(b-1)/2;H0<=b*D;H0++){
          vector<int> d; for(int i=0;i<a;i++) d.push_back(L0/a+(i<L0%a));
          for(int i=0;i<b;i++) d.push_back(2*k-(H0/b+(i<H0%b)));
          ll rest=(ll)n*k; for(int x:d) rest-=x; ll v=rest/m, u=rest-v*m; if(rest<0) continue;
          for(int i=0;i<m;i++) d.push_back(v+(i<u));
          if(!landau(d)) continue; eval(d);} }
    } else { // construction-seeded plateau local search, seeds from all odd pairs with cost<=C+1
      vector<vector<int>> seeds;
      for(int x=1;x<=n;x+=2) for(int y=x;y<=n;y+=2){ int cost=(x+y+abs(n-x*y))/2; if(cost>C+1) continue;
        int s=(x-1)/2,t=(y-1)/2,sig=(x*y<=n)?1:-1,e=abs(n-x*y)/2; if(sig==-1&&e>s*t) continue;
        for(int sw=0;sw<2;sw++){ int S=sw?t:s,Tt=sw?s:t; int A=sw?y:x; // a=2S+1
          if(A>n) continue; vector<int> d; for(int i=0;i<A;i++) d.push_back(S+Tt);
          for(int i=0;i<e;i++) d.push_back(k+S+sig); while((int)d.size()<n) d.push_back(k+S);
          if(landau(d)) seeds.push_back(d);} }
      for(auto &sd:seeds){ for(int rs=0;rs<budget;rs++){ vector<int> d=sd; auto cur=eval(d);
          for(int step=0;step<150;step++){ vector<int> e=d; int moves=1+rng()%4;
            for(int t=0;t<moves;t++){int i=rng()%n,j=rng()%n; int amt=1+(rng()%4==0); e[i]+=amt; e[j]-=amt;}
            if(!landau(e)) continue; auto r=eval(e);
            if(r.first>cur.first || (r.first==cur.first && (r.second<=cur.second || rng()%4==0))){d=e;cur=r;} } } }
    }
    totalEval+=evals;
    printf("n=%d k=%d C=%d predicted max mu=%d best found=%d attained_count=%lld evals=%lld %s\n",n,k,C,need,bestmu,attained,evals,bestmu>need?"COUNTEREXAMPLE":(bestmu==need?"attained":"below"));
    fflush(stdout);
  }
  printf("range %d..%d mode %d: total evaluations=%lld counterexamples=%lld\n",N0,N1,mode,totalEval,found);
}
