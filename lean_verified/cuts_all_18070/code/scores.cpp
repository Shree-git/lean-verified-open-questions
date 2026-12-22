// Independent Landau enumeration; no product formula used to seed the optimum.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using U=__uint128_t;
using I=int64_t;
constexpr int N=23;
static I memo[N+1][N+1][N*N+1];
static U reach[N+1][N+1];
static int last[N],witness[N],n,k,best;
static I seen,pruned;
static int tri(int p){return p*(p-1)/2;}
static int lo(int p,int prev,int sum){return max(prev,tri(p+1)-sum);}
static int hi(int p,int sum){return min(n-1,(n*k-sum)/(n-p));}
static I ways(int p,int prev,int sum){
    if(p==n)return sum==n*k;
    auto &ans=memo[p][prev][sum];
    if(ans!=-1)return ans;
    ans=0;
    for(int x=lo(p,prev,sum);x<=hi(p,sum);++x)ans+=ways(p+1,x,sum+x);
    return ans;
}
static U target(int b){
    // The dummy zero bounds adjacent gaps by k, so 2 mu <= k.
    if(b>k/2){cerr<<"crossing bound failure\n";exit(24);}
    return ((U(1)<<(2*b+1))-1)<<(k*k-b);
}
static void dfs(int p,int prev,int sum){
    if(best>=0 && (reach[p][k]&target(best))){
        pruned+=ways(p,prev,sum);
        return;
    }
    if(p==n){
        if(sum==n*k){
            ++seen;
            int z=0;
            while(z<=k/2 && !(reach[p][k]&target(z)))++z;
            if(z>k/2){cerr<<"unreachable sum\n";exit(21);}
            if(z>best){best=z;copy(last,last+n,witness);}
        }
        return;
    }
    for(int x=lo(p,prev,sum);x<=hi(p,sum);++x){
        if(!ways(p+1,x,sum+x))continue;
        last[p]=x;
        reach[p+1][0]=1;
        for(int j=1;j<=min(k,p+1);++j)
            reach[p+1][j]=reach[p][j]|(reach[p][j-1]<<x);
        dfs(p+1,x,sum+x);
    }
}
int main(int argc,char**){
    if(argc!=1 || N/2*(N/2)+(N/2)/2>=128)return 20;
    for(n=1;n<=N;n+=2){
        k=n/2;
        for(auto &a:memo)for(auto &b:a)fill(begin(b),end(b),I(-1));
        for(auto &row:reach)fill(begin(row),end(row),U(0));
        reach[0][0]=1;
        best=-1;seen=pruned=0;
        I count=ways(0,0,0);
        dfs(0,0,0);
        if(seen+pruned!=count || best<0 || best>k*k)return 22;
        cout<<n<<" "<<count<<" "<<seen<<" "<<best<<" "<<k*(k+1)/2-best;
        for(int i=0;i<n;++i)cout<<" "<<witness[i];
        cout<<"\n";
    }
    return cout?0:23;
}
