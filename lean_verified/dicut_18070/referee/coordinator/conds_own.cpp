// Coordinator's own check of the numeric hypotheses of PROOF.md Section 6, written from the text.
// Exact integer arithmetic (__int128). Checks EVERY integer b in [0,b*] and both endpoints of l.
// Extra checks beyond the text: K4D (k >= 4D) and ACTB (k >= 2s + 2(2D-2s) for every s <= s*).
#include <bits/stdc++.h>
typedef __int128 I; typedef long long ll;
static ll Edirect(ll k){ ll best=LLONG_MAX; for(ll s=0; s<=k && (best==LLONG_MAX || s*s<=best); s++){ ll tmax=k/(2*s+1)+2; for(ll t=0;t<=tmax;t++){ ll c=s*s+t+llabs(k-2*s*t-s-t); if(c<best)best=c; } } return best; }
int main(int argc,char**argv){ ll lo=atoll(argv[1]),hi=atoll(argv[2]); ll fails=0,nk=0; ll worstS=0; long long evals=0;
 for(ll k=lo;k<=hi;k++){ nk++; ll E=Edirect(k), D=E-2; const char*why=0; ll ws=-1,wb=-1;
  if((E-k)%2!=0){why="PARITY";}
  if(!why && D<0) why="Dneg";
  if(!why && !(k>=2*D+1)) why="N1";
  if(!why && !(k>=4*D)) why="K4D";
  if(!why){
   ll sstar=D; for(ll h=1; k>2*D+h*h+h; h++){ ll Dh=D+h*h+h; if(k>=4*D+h && (I)(k-D)*(k-Dh) > (I)(D+1)*k){ ll c=(D+h*h)/(2*h); if(c<sstar) sstar=c; } }
   if(sstar>worstS) worstS=sstar;
   for(ll s=0;s<=sstar && !why;s++){ ll Ds=D+s*s+s; I p,q; // l* = p/q
    if(s==0){p=D;q=1;} else { ll den=k-2*s*s-2*s; if(!(den>0)){why="N3";ws=s;break;} I num=(I)k*(D-s*s)-(I)s*Ds; if(num < (I)D*den){p=num;q=den;} else {p=D;q=1;} }
    if(!(k>=2*s+2*(2*D-2*s))){why="ACTB";ws=s;break;}
    if(!(k>D+Ds && (I)(k-s)*(k-Ds) > (I)(s+1)*k)){why="LEMB";ws=s;break;} // Lemma B at level s, needed before Lemma D may exclude s
    if(p < (I)s*q) continue; // this s is impossible (by Lemma D)
    I fl=(2*p-2*(I)s*q)/q; ll bstar=(ll)fl; if(bstar>2*D-2*s) bstar=2*D-2*s;
    if(!(k>=2*s+2*(2*D-2*s))){why="ACTB";ws=s;break;}
    if(!(k>=2*s+2*bstar && k>D+Ds && (I)(k-s)*(k-Ds) > (I)(s+1)*k && k>=s+2*bstar)){why="N4";ws=s;break;}
    for(ll b=0;b<=bstar && !why;b++){ for(int e=0;e<2;e++){ I lp,lq; if(e==0){lp=2*s+b;lq=2;} else {lp=p;lq=q;}
      if(lp*q > p*lq) continue; // l endpoint above l*: empty range
      evals++;
      I UL=(I)4*s*(s+1)*k*lq + (I)(k-2*s-2*b)*((I)2*(s+1)*lp + (I)(k-Ds)*lq); I UR=(I)2*k*((I)Ds*lq-lp);
      if(!(UL>UR)){why="U";ws=s;wb=b;break;}
      if(s>=1){ I Wn=(I)(k-Ds)*lq + (I)2*s*((I)k*lq-lp); // W*2*lq*(k-2s)
        I VL=(I)(k-2*b)*Wn - (I)(k-2*s-2*b)*(s-1)*2*lq*(k-2*s); I VR=((I)Ds*lq-lp)*2*(k-2*s);
        if(!(VL>VR)){why="V";ws=s;wb=b;break;} } } } } }
  if(why){ fails++; if(fails<=40) printf("FAIL k=%lld E=%lld %s s=%lld b=%lld\n",k,E,why,ws,wb); } }
 printf("range %lld %lld ks=%lld fails=%lld max_sstar=%lld evals=%lld\n",lo,hi,nk,fails,worstS,evals); return 0; }
