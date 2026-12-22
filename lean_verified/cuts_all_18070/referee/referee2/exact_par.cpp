// Independent exact B(n), odd n<=23: all Landau score sequences (no pruning on mu),
// exact min_{|X|=k} |sum_X d+ - k^2| by bitset subset-sum; OpenMP over prefixes.
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <omp.h>
using namespace std;
typedef bitset<256> BS;
int n,k,tot,P;
struct Pre{vector<int> s;};
vector<Pre> pres;
void gen(vector<int>&s,int sum){
  int p=s.size(); if(p==P){pres.push_back({s});return;}
  int prev=p?s.back():0; int rem=n-p; int hi=(tot-sum)/rem; if(hi>n-1)hi=n-1;
  for(int d=prev;d<=hi;++d){int ns=sum+d; if(ns<(p+1)*p/2)continue; s.push_back(d); gen(s,ns); s.pop_back();}
}
struct W{ BS dp[32][16]; long long leaves=0; int best=-1; vector<int> seq,bestseq;
  void rec(int p,int prev,int sum){
    if(p==n){ if(sum!=tot)return; ++leaves; int mu=1<<30; const BS&b=dp[p][k];
      for(int s=0;s<256;++s) if(b[s]){int v=abs(s-k*k); if(v<mu)mu=v;}
      if(mu>best){best=mu;bestseq=seq;} return; }
    int rem=n-p; int hi=(tot-sum)/rem; if(hi>n-1)hi=n-1;
    for(int d=prev;d<=hi;++d){ int ns=sum+d; if(ns<(p+1)*p/2)continue;
      for(int j=0;j<=k;++j){dp[p+1][j]=dp[p][j]; if(j)dp[p+1][j]|=dp[p][j-1]<<d;}
      seq.push_back(d); rec(p+1,d,ns); seq.pop_back(); } }
};
int main(int argc,char**argv){
  n=atoi(argv[1]); P=argc>2?atoi(argv[2]):5; k=(n-1)/2; tot=n*(n-1)/2;
  vector<int> s; gen(s,0);
  long long leaves=0; int best=-1; vector<int> bestseq;
  #pragma omp parallel
  { W *w=new W; 
    #pragma omp for schedule(dynamic,1)
    for(long i=0;i<(long)pres.size();++i){
      for(int j=0;j<16;++j)w->dp[0][j].reset(); w->dp[0][0][0]=1;
      w->seq.clear(); int sum=0;
      for(int p=0;p<P;++p){int d=pres[i].s[p]; for(int j=0;j<=k;++j){w->dp[p+1][j]=w->dp[p][j]; if(j)w->dp[p+1][j]|=w->dp[p][j-1]<<d;} w->seq.push_back(d); sum+=d;}
      w->rec(P,pres[i].s[P-1],sum);
    }
    #pragma omp critical
    { leaves+=w->leaves; if(w->best>best){best=w->best;bestseq=w->bestseq;} }
    delete w; }
  long long B=(long long)k*(k+1)/2-best;
  int C=1<<30; for(int a=1;a<=3*n;a+=2)for(int b=a;b<=3*n;b+=2){int c=(a+b+abs(n-a*b))/2; if(c<C)C=c;}
  printf("n=%d prefixes=%zu sequences=%lld maxmu=%d B=%lld formula=%d C=%d witness:",n,pres.size(),leaves,best,B,(k*k+C-1)/2,C);
  for(int x:bestseq)printf(" %d",x); printf("  %s\n",(2*B==(long long)k*k+C-1)?"MATCH":"DIFFER");
}
