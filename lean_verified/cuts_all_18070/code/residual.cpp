// For each possible group summary exhibit a profile whose best possible
// minimum score is below the required threshold. No floating point.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;

static int least(int size,int total,int take){
    if(take<0 || take>size || (size==0 && total!=0))exit(31);
    if(!size)return 0;
    int q=total/size;
    if(total%size<0)--q;
    return q*take+max(0,take-size+(total-q*size));
}

static bool exclude(ostream &f,int k,int D,int a,int b,int L,int H){
    const int s=(a-b-1)/2,m=2*k+1-a-b,M=k*(a-b)-L+H;
    for(int q=0;q<=b;++q){
        for(int i=0;i<=1;++i){
            int t=k+i-s-2*q;
            if(t<0 || t>m)continue;
            int z=-s*k+least(a,L,s+q)+least(b,H,b-q)-H+least(m,M,t);
            if(2*z<k-D){
                f<<a<<" "<<b<<" "<<L<<" "<<H<<" "<<q<<" "<<i<<" "<<z<<"\n";
                return true;
            }
        }
    }
    return false;
}

int main(int argc,char**){
    if(argc!=1)return 30;
    int residual=0;
    for(int n=23;n<121;n+=2){
        const int k=n/2;
        int C=k+1;
        for(int x=1;x<=n;x+=2)
            for(int y=x;x+y<=n+1;y+=2)
                C=min(C,(x+y+abs(n-x*y))/2);
        int D=C-3;
        if(D<0 || k<=2*D || (C-1-k)%2!=0 || 5*k-2*D<(D+1)*(D+1))return 32;
        if(k>4*D)continue;
        ofstream f("order-"+to_string(n)+".txt");
        if(!f)return 33;
        f<<n<<" "<<C<<" "<<D<<"\n";
        for(int a=1;a<=2*D+1;++a)for(int b=0;b<a;++b){
            if((a-b)%2==0)continue;
            for(int L=a*(a-1)/2;L<=a*D;++L)
                for(int H=b*(b-1)/2;H<=b*D;++H)
                    if(!exclude(f,k,D,a,b,L,H)){
                        cerr<<"Unexcluded "<<n<<" "<<a<<" "<<b<<" "<<L<<" "<<H<<"\n";
                        return 34;
                    }
        }
        f.close();
        if(!f)return 35;
        ++residual;
    }
    return residual==7?0:36;
}
