/* Referee's independent re-implementation of the Section 7 summary exhaustion (written from PROOF.md text). */
#include <stdio.h>
#include <stdlib.h>
typedef long long L;
static L fdiv(L a,L b){L q=a/b; if((a%b) && ((a<0)!=(b<0))) q--; return q;}
static L topt(L r,L A,L t){ /* max possible sum of the t smallest entries of an integer list of length r, sum A */
  if(r==0) return 0; L v=fdiv(A,r), u=A-r*v; L extra=t-(r-u); return t*v+(extra>0?extra:0);}
static L Ek(L k){L b=-1; for(L s=0;s*s<=k+2;s++){L q=(k-s)/(2*s+1),r=(k-s)%(2*s+1); L m=r<2*s+2-r?r:2*s+2-r; L c=s*s+q+m; if(b<0||c<b)b=c;} return b;}
static L Ebr(L k){L b=-1; for(L s=0;s<=k;s++) for(L t=0;t<=k;t++){L x=k-2*s*t-s-t; if(x<0)x=-x; L c=s*s+t+x; if(b<0||c<b)b=c;} return b;}
int main(int argc,char**argv){
  L k0=atoll(argv[1]),k1=atoll(argv[2]);
  for(L k=k0;k<=k1;k++){
    L D=Ek(k)-2; if(Ek(k)!=Ebr(k)){printf("E mismatch %lld\n",k);return 1;}
    if(D<0||k<2*D+1){printf("k=%lld N1 fails D=%lld\n",k,D);continue;}
    L n=2*k+1,tot=0,surv=0;
    for(L b=0;b<=2*D;b++) for(L s=0;2*s+b<=2*D;s++){
      L a=b+2*s+1, m=n-a-b; if(a>2*D+1) continue;
      /* levels h usable: h=0 always (A4); h>=1 needs B1 and B2 */
      L Hmax=0;
      for(L h=1;h<=k;h++){L Dh=D+h*h+h; if(k<=D+Dh) break;
        int ok = b==0 ? ((k-s)*(k-Dh)>(s+1)*k) : (k>=s+2*b); if(!ok) break; Hmax=h;}
      for(L L0=a*(a-1)/2;L0<=a*D;L0++) for(L H0=b*(b-1)/2;H0<=b*D;H0++){
        tot++; L M0=(a-b)*k-L0+H0; int dead=0;
        for(L h=0;h<=Hmax&&!dead;h++){ L nu2=k-(D+h*h+h);
          L sizes[2]={k-h,k+1+h};
          for(int z=0;z<2&&!dead;z++) for(L q=0;q<=b&&!dead;q++){
            L c=sizes[z]-s-2*q; if(c<0||c>m||s+q>a) continue;
            /* least S over sets: s+q lowest lows, q highest-indegree highs, c lowest middles */
            L Smax_lows = topt(a,L0,s+q) - (s+q)*k;          /* >= min sum of z over s+q lows */
            L Smax_highs= q*k - (H0 - topt(b,H0,b-q));        /* >= min sum of z over q highs */
            L Smax_mid  = topt(m,M0,c);
            L Z=Smax_lows+Smax_highs+Smax_mid;
            if(2*Z<nu2) dead=1;
          }}
        if(!dead){surv++; if(surv<4) printf(" survivor k=%lld a=%lld b=%lld L0=%lld H0=%lld\n",k,a,b,L0,H0);}
      }}
    printf("k=%lld D=%lld tuples=%lld survivors=%lld\n",k,D,tot,surv); fflush(stdout);
  }
  return 0;}
