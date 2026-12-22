// Referee 3: exact max mu over all tournament score sequences of odd order n (Landau), own code.
// mu(T) = min over k-subsets X of |sum_{v in X} (d(v)-k)|;  B(n) = k(k+1)/2 - max mu.
// Enumerates nondecreasing sequences with prefix sums >= C(r,2), total n*k.
// Pruning (sound): once a prefix has a k-subset with |sum-k^2| <= best, no completion beats best.
// Also counts ALL score sequences by a separate memoized count to report the number.
#include <bits/stdc++.h>
using namespace std;
typedef bitset<1024> BS;
int n,k; long long best=-1; vector<int> seq, wit; long long leaves=0;
map<tuple<int,int,int>,long long> memo;
long long cnt(int r,int last,int A){ // number of completions
  if(r==n) return A==n*k;
  auto key=make_tuple(r,last,A); auto it=memo.find(key); if(it!=memo.end())return it->second;
  long long c=0; int lo=max(last,(r+1)*r/2-A), hi=min(n-1,(n*k-A)/(n-r));
  for(int x=lo;x<=hi;x++) c+=cnt(r+1,x,A+x);
  return memo[key]=c;
}
void rec(int r,int last,int A,vector<BS>&dp){
  // dp[j] = reachable sums of j entries of the prefix
  if(r>=k){ // check k-subsets
    BS &b=dp[k]; long long m=LLONG_MAX;
    for(int s=0;s<1024;s++) if(b[s]) m=min(m,(long long)llabs(s-(long long)k*k));
    if(m<=best) return;          // prune
    if(r==n){ if(A==n*k){ leaves++; best=m; wit=seq; } return; }
  }
  if(r==n) return;
  int lo=max(last,(r+1)*r/2-A), hi=min(n-1,(n*k-A)/(n-r));
  for(int x=lo;x<=hi;x++){
    vector<BS> nd(dp);
    for(int j=min(r+1,k);j>=1;j--) nd[j]|= (dp[j-1]<<x);
    seq.push_back(x); rec(r+1,x,A+x,nd); seq.pop_back();
  }
}
int Cn(int n){int b=INT_MAX; for(int x=1;x<=n+1;x+=2)for(int y=x;x+y<=n+1;y+=2)b=min(b,(x+y+abs(n-x*y))/2); return b;}
int main(int argc,char**argv){
  int N=atoi(argv[1]);
  int N0=argc>2?atoi(argv[2]):3; for(n=N0;n<=N;n+=2){ k=(n-1)/2; best=-1; leaves=0; memo.clear(); wit.clear();
    vector<BS> dp(k+1); dp[0][0]=1;
    auto t0=chrono::steady_clock::now();
    rec(0,0,0,dp);
    // Re-verify witness mu by full subset-sum
    vector<BS> d2(k+1); d2[0][0]=1; for(int x:wit) for(int j=k;j>=1;j--) d2[j]|=(d2[j-1]<<x);
    long long m=LLONG_MAX; for(int s=0;s<1024;s++) if(d2[k][s]) m=min(m,(long long)llabs(s-(long long)k*k));
    int C=Cn(n); long long Bn=(long long)k*(k+1)/2-best; long long formula=((long long)k*k+C-1)/2;
    double dt=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("n=%d k=%d scoreseqs=%lld maxmu=%lld (witness recheck %lld) d=%lld C=%d B(n)=%lld formula=%lld %s  witness:",
      n,k,cnt(0,0,0),best,m,k-2*best,C,Bn,formula,(Bn==formula&&m==best)?"MATCH":"MISMATCH");
    for(int x:wit)printf(" %d",x); printf("  [%.1fs]\n",dt); fflush(stdout);
  }
}
