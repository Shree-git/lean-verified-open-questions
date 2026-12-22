// Own check of parameter facts (2) and k>4D for odd n in [23, NMAX]; C(n) by per-x convexity.
#include <cstdio>
#include <cstdlib>
#include <cmath>
typedef long long L;
L Cof(L n){ L k=n/2, C=k+1;
  for(L x=1; x*x<=n+2*C; x+=2){ L y0=n/x; if(y0%2==0) y0--; if(y0<1) y0=1;
    for(L y=y0; y<=y0+2; y+=2){ L c=(x+y+llabs(n-x*y))/2; if(c<C)C=c; } }
  return C; }
// brute reference for small n
L Cbrute(L n){ L C=1LL<<60; for(L x=1;x<=n+2;x+=2)for(L y=1;y<=n+2;y+=2){L c=(x+y+llabs(n-x*y))/2; if(c<C)C=c;} return C;}
int main(int argc,char**argv){ L NMAX=atoll(argv[1]); int bad=0;
  for(L n=1;n<=3001;n+=2) if(Cof(n)!=Cbrute(n)){printf("Cmismatch %lld\n",n);bad++;}
  printf("C(n) fast==brute for odd n<=3001: %s\n",bad?"NO":"yes");
  L minslack4=1LL<<60, nres=0; 
  for(L n=23;n<=NMAX;n+=2){ L k=n/2, C=Cof(n), D=C-3;
    if(D<0||k<=2*D||((C-1-k)%2)!=0||5*k-2*D<(D+1)*(D+1)){printf("FACT(2) FAILS n=%lld C=%lld\n",n,C);bad++;}
    if(k<=4*D){printf("residual n=%lld k=%lld C=%lld D=%lld\n",n,k,C,D);nres++;}
    if(n>=121 && k-4*D<minslack4) minslack4=k-4*D;
    double w=sqrt((double)n); if(n>=121 && D>13*w/10+1e-9){printf("13w/10 fails %lld\n",n);bad++;}
  }
  printf("odd n in [23,%lld]: residual count=%lld, min(k-4D) for n>=121 = %lld, failures=%d\n",NMAX,nres,minslack4,bad);
}
