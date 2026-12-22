/* Independent shell statistics for R(k) (written from PROOF.md / STATEMENT.md of extO_v2).
   E_s(k) exact in 64-bit integers: E_s = s^2 + b + min(r, d+1-r), k - s = d b + r, d = 2s+1 (s <= k),
   which is the direct minimum over t of s^2 + t + |k - s - d t| (piecewise linear, minimum at floor/ceil).
   A(k) = 3 kappa^2 - kappa in long double (only used against thresholds; ties have measure zero).
   For each complete shell m^3 <= 2k+1 < (m+1)^3 and each z: F_m(z) = Pr(R <= z m^{2/3}),
   X = #{s : E_s - A <= z m^{2/3}}, and the empirical E X, E X(X-1). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static ll Es(ll k, ll s){ ll d=2*s+1; ll b=(k-s)/d, r=(k-s)%d; ll t=(r < d+1-r)? r : d+1-r; return s*s+b+t; }
int main(int argc, char **argv){
  int nz=6; long double zs[6]={0.05L,0.1L,0.2L,0.5L,1.0L,2.0L};
  for(int ai=1; ai<argc; ai++){
    ll m=atoll(argv[ai]);
    ll klo=(m*m*m-1+1)/2;               /* smallest k with 2k+1 >= m^3 */
    if(2*klo+1<m*m*m) klo++;
    ll khi=((m+1)*(m+1)*(m+1)-2)/2;     /* largest k with 2k+1 < (m+1)^3 */
    while(2*khi+1>=(m+1)*(m+1)*(m+1)) khi--;
    ll K=khi-klo+1;
    long double m23=powl((long double)m,2.0L/3.0L);
    long double cntF[6]={0}, sX[6]={0}, sXX[6]={0}; long double minR=1e30L, maxR=-1e30L; ll kmax=0;
    long double sumW=0, sumW2=0;
    for(ll k=klo;k<=khi;k++){
      long double kap=cbrtl((long double)k/4.0L), A=3*kap*kap-kap;
      ll a=llroundl(kap-0.5L); if(a<0)a=0;
      ll best=Es(k,a); long double brem;
      for(ll j=1;;j++){
        ll s1=a-j, s2=a+j;
        if(s1>=0 && s1<=k){ ll e=Es(k,s1); if(e<best)best=e; }
        if(s2<=k){ ll e=Es(k,s2); if(e<best)best=e; }
        brem=(long double)best-A;
        if((long double)j*j-0.5L > brem) break;
      }
      long double R=brem;
      if(R<minR)minR=R; if(R>maxR){maxR=R;kmax=k;}
      long double W=(R>0?R:0)/m23; sumW+=W; sumW2+=W*W;
      for(int zi=0;zi<nz;zi++){
        long double thr=zs[zi]*m23;
        if(R<=thr) cntF[zi]+=1;
        /* X: all s with E_s - A <= thr lie in |x-kappa| <= 1/2 + sqrt(thr+1/2) (proved lower bound) */
        long double rad=0.5L+sqrtl(thr+0.5L)+2;
        ll slo=(ll)floorl(kap-0.5L-rad), shi=(ll)ceill(kap-0.5L+rad); if(slo<0)slo=0;
        ll X=0; for(ll s=slo;s<=shi && s<=k;s++){ if((long double)Es(k,s)-A<=thr) X++; }
        sX[zi]+=X; sXX[zi]+=(long double)X*(X-1);
      }
    }
    printf("shell m=%lld  k in [%lld,%lld]  K=%lld  minR=%.6Lf  maxR=%.4Lf (k=%lld)  maxR/m^(3/4)=%.4Lf  E[W]=%.4Lf E[W^2]=%.4Lf\n",
      m,klo,khi,K,minR,maxR,kmax,maxR/powl((long double)m,0.75L),sumW/K,sumW2/K);
    printf("  %5s %9s %9s %9s %9s | %9s %9s | %9s %9s\n","z","lambda","lam/(1+l)","F_m(z)","min(1,l)","E X","lambda","E X(X-1)","lambda^2");
    for(int zi=0;zi<nz;zi++){
      long double z=zs[zi], lam=8*powl(z,1.5L)/(3*sqrtl(3.0L));
      printf("  %5.2Lf %9.5Lf %9.5Lf %9.5Lf %9.5Lf | %9.5Lf %9.5Lf | %9.5Lf %9.5Lf %s\n",z,lam,lam/(1+lam),cntF[zi]/K,(lam<1?lam:1),
        sX[zi]/K,lam,sXX[zi]/K,lam*lam,
        (cntF[zi]/K >= lam/(1+lam) && cntF[zi]/K <= (lam<1?lam:1))?"inside":"OUTSIDE");
    }
    fflush(stdout);
  }
  return 0;
}
