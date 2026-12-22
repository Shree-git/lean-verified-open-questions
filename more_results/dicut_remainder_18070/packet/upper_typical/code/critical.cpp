// AI checks only. C++17, GMP. Integer decisions, including all record comparisons.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
#include <gmpxx.h>
using U = unsigned long;
using I = __int128;
static_assert(sizeof(U)==8);
constexpr I L=1L<<21, D=4*L*L;
I cube(I x) {return x*x*x;}
I trend(I m) {return 3*m*m-2*m*L;}
struct Point {U k,e; I lo,hi;};
Point evaluate(U k) {
    I v=2*I(k)*cube(L);
    I m=I(cbrtl(2.L*k)*L);
    while(cube(m)>v) --m;
    while(cube(m+1)<=v) ++m;
    U a=m/(2*L), best=k;
    auto visit=[&](U s){
        U d=2*s+1,q=(k-s)/d,r=(k-s)%d;
        best=std::min(best,s*s+q+std::min(r,d+1-r));
    };
    for(U j=0;;++j) {
        if(a+j<=k) visit(a+j);
        if(j && a>=j) visit(a-j);
        if((I(j)*j-1)*D>=I(best)*D-trend(m)) break;
    }
    return {k,best,I(best)*D-trend(m+1),I(best)*D-trend(m)};
}
const mpz_class B=mpz_class(1)<<128;
mpz_class root(mpz_class a,int p){
    mpz_class r;
    mpz_root(r.get_mpz_t(),a.get_mpz_t(),p);
    return r;
}
mpz_class power(mpz_class a,int p) {
    mpz_class r;
    mpz_pow_ui(r.get_mpz_t(),a.get_mpz_t(),p);
    return r;
}
struct Record {
    int p;
    Point win{};
    mpz_class low,high;
    explicit Record(int exponent):p(exponent){}
    void add(Point x) {
        // Increasing k: if the winner has positive R, a challenger needs larger R.
        if(win.k && win.lo>0 && x.hi<=win.lo) return;
        mpz_class m=root(2*x.k*power(B,3),3);
        mpz_class z=root(mpz_class(x.k)*x.k*power(B,p),p);
        auto num=[&](mpz_class y)->mpz_class{return 4*x.e*B*B-3*y*y+2*y*B;};
        mpz_class l=num(m+1),h=num(m);
        mpz_class dl=4*(z+(l>=0)),dh=4*(z+(h<0));
        mpz_fdiv_q(l.get_mpz_t(),l.get_mpz_t(),dl.get_mpz_t());
        mpz_cdiv_q(h.get_mpz_t(),h.get_mpz_t(),dh.get_mpz_t());
        if(win.k && h<low) return;
        if(win.k && l<=high) std::abort();
        win=x; low=l; high=h;
    }
    void print(){
        auto rounded=[](mpz_class n)->mpz_class{return (n*1000000000+B/2)>>128;};
        if(rounded(low)!=rounded(high)) std::abort();
        long r=rounded(low).get_si();
        printf(",%lu,%lu,%s%ld.%09ld",win.k,win.e,r<0?"-":"",labs(r)/1000000000,labs(r)%1000000000);
    }
};
// floor((sqrt(5)-1)/6 * 2^128), certified by integer square root.
int main(){
    mpz_class frac=(root(5*B*B,2)-B)/6;
    puts("m,mid_k,first,last,count,k_2_9,E_2_9,max_2_9,k_2_7,E_2_7,max_2_7,k_1_4,E_1_4,max_1_4");
    for(U m: {256UL,625UL,1024UL,2048UL,4096UL,8192UL,16384UL,28561UL,32768UL,65536UL,131072UL,194481UL,262144UL}){
        mpz_class x=power(m*B+frac,3)/(2*power(B,3));
        mpz_class upper=power(m*B+frac+1,3)/(2*power(B,3));
        if(upper!=x) std::abort();
        U mid=x.get_ui(), a=mid-m,b=mid+m;
        Record r9(9),r7(7),r8(8);
        for(U k=a;k<=b;++k){
            Point p=evaluate(k);
            r9.add(p);r7.add(p);r8.add(p);
        }
        printf("%lu,%lu,%lu,%lu,%lu",m,mid,a,b,b-a+1);
        r9.print(); r7.print(); r8.print(); puts(""); fflush(stdout);
    }
}
