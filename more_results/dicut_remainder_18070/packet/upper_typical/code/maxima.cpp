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
constexpr I L=1L<<25, D=4*L*L;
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
int main(){
    std::mt19937_64 rng(236);
    puts("first,last,mode,count,k_2_9,E_2_9,max_2_9,k_2_7,E_2_7,max_2_7,k_1_4,E_1_4,max_1_4");
    constexpr U end=1000000000000UL;
    for(U a=1;a<=end;a*=2){
        U b=std::min(2*a-1,end), count=0;
        Record r9(9),r7(7),r8(8);
        auto visit=[&](U k){
            Point x=evaluate(k);
            r9.add(x); r7.add(x); r8.add(x); ++count;
        };
        bool all=a<(1UL<<27);
        if(all){
            for(U i=a;i<=b;++i) visit(i);
        }else{
            std::vector<U> v={a,b};
            for(U i=0;i<(1UL<<18);++i) v.push_back(a+rng()%(b-a+1));
            std::sort(v.begin(),v.end());
            v.erase(std::unique(v.begin(),v.end()),v.end());
            for(U k:v) visit(k);
        }
        printf("%lu,%lu,%s,%lu",a,b,all?"all":"sample",count);
        r9.print(); r7.print(); r8.print(); puts(""); fflush(stdout);
    }
}
