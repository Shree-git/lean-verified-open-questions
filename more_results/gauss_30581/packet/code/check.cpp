// Exact integral cyclotomic coordinates, with a linear functional as a rejection filter.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using Wide = __int128_t;
using Count = long long;
int mod(Count a,int n){ return (a%n+n)%n; }
struct Factor {
    int p,h,m;
    vector<Count> val;
};
struct Ring {
    int n;
    vector<Factor> factors;
    vector<Wide> weights;
    explicit Ring(int N):n(N),weights(N,1){
        assert(n<=3600);
        int rest=n;
        mt19937 gen(30581);
        for(int p=2;p<=rest;++p) if(rest%p==0){
            int m=1;
            while(rest%p==0) m*=p,rest/=p;
            int h=m/p;
            vector<Count> vals(m);
            for(int i=0;i<m-h;++i){
                vals[i]=int(gen()%2001)-1000;
                vals[m-h+i%h]-=vals[i];
            }
            for(int i=0;i<n;++i) weights[i]*=vals[i%m];
            factors.push_back({p,h,m,move(vals)});
        }
    }
    bool zero(vector<int> a) const {
        assert(int(a.size())==n);
        for(const Factor &f:factors){
            int step=n/f.p;
            // The p indices separated by n/p share the other coordinates.
            for(int j=0;j<step;++j){
                int last=j;
                while(last%f.m < f.m-f.h) last+=step;
                int t=a[last];
                for(int i=j;i<n;i+=step) a[i]-=t;
            }
        }
        return all_of(a.begin(),a.end(),[](int x){return x==0;});
    }
};
bool squarefree(int n){
    for(int i=2;i*i<=n;++i) if(n%(i*i)==0) return false;
    return true;
}
struct Stats {Count cases=0, tested=0, checked=0, zeros=0;};
void scan(int w,int P,Stats &st,int u=1,int linear=0,int mode=0){
    int n=w*P;
    Ring ring(n);
    int d=0;
    if(mode==2){
        d=1;
        while(d<w && (u*d+linear)%w!=w/2) d+=2;
        assert(d<w);
    }
    int period=w;
    if(mode==1 && w%2==0 && (w/2+linear)%2==0) period/=2;
    vector<int> exp(n+w);
    vector<Wide> pre(n+w+1);
    map<Wide,vector<int>> positions;
    for(int i=0;i<n+w;++i){
        exp[i]=mod(Count(P)*i*(u*i+linear)+Count(w)*i,n);
        pre[i+1]=pre[i]+ring.weights[exp[i]];
        positions[pre[i+1]].push_back(i+1);
    }
    ++st.cases;
    for(int a=0;a<w;++a){
        st.tested+=n;
        int got=0;
        auto predict=[&](int L){
            if(mode==1) return L%(period*P)==0;
            if(mode==2) return L==w || mod(2*a+L-1-d,w)==0;
            return L==n || (P==2 && L%2==0 && (2*a+L-1)%w==0);
        };
        for(int b:positions[pre[a]]){
            int L=b-a;
            if(L<1 || L>n) continue;
            ++st.checked;
            vector<int> c(n);
            for(int i=a;i<b;++i) ++c[exp[i]];
            bool vanish=ring.zero(move(c));
            bool predicted=predict(L);
            if(vanish!=predicted){
                cerr<<"Mismatch w P start L "<<w<<" "<<P<<" "<<a<<" "<<L<<endl;
                exit(1);
            }
            got+=vanish;
        }
        int expected=mode==1 ? w/period :
            (mode==2 ? 1+(mod(2*a-1-d,w)!=0) : 1+(P==2 && (2*a-1)%w!=0));
        assert(got==expected);
        st.zeros+=got;
    }
}
void table(int q,int a,int u,int v){
    int n=q*v;
    Ring ring(n);
    int tested=0;
    for(int L=n/u;L<=(n+u-1)/u;++L)
        for(int sign:{-1,1}) for(int s=0;s<q;++s){
            vector<int> c(n);
            for(Count i=s;i<s+L;++i) ++c[mod(a*v*i*i+sign*u*i,n)];
            assert(!ring.zero(move(c)));
            ++tested;
        }
    cout<<"table q="<<q<<" a="<<a<<" u/v="<<u<<"/"<<v<<" L="<<n/u<<".."<<(n+u-1)/u
        <<" checked="<<tested<<" zero=0\n";
}
int main(){
    table(45,2,24,7); table(325,1,533,3); table(35,1,29,3);
    table(15,1,17,16); table(28,1,61,15); table(8,1,17,15); table(77,1,29,4);
    set<pair<int,int>> seen;
    Stats st[2][2];
    for(int q=1;q<=300;++q) for(int v=2;v<=12;++v){
        int w=q;
        while(gcd(w,v)>1) w/=gcd(w,v);
        int P=v*q/w;
        if(w%2 && seen.emplace(w,P).second) scan(w,P,st[P==2][squarefree(w)]);
    }
    for(int t=0;t<2;++t) for(int sf=0;sf<2;++sf){
        Stats x=st[t][sf];
        cout<<"T"<<t+1<<" squarefree="<<sf<<" cases="<<x.cases<<" tested="<<x.tested
            <<" full_coordinate_checks="<<x.checked<<" zeros="<<x.zeros<<" mismatches=0\n";
    }
    Stats A,B;
    for(int W=1;W<=300;++W) for(int P=3;P<=12;++P) if(gcd(W,P)==1)
        for(int b=0;b<=(W%2==0);++b) scan(W,P,A,1,b,1);
    for(int W=2;W<=1200;W+=2) scan(W,1,B,W%4==2?2:1,1,2);
    for(int W:{1260,1764,1800,2700,3528,3600}) scan(W,1,B,1,1,2);
    for(auto pair:{make_pair("A",A),make_pair("B",B)}){
        auto x=pair.second;
        cout<<pair.first<<" cases="<<x.cases<<" tested="<<x.tested
            <<" full_coordinate_checks="<<x.checked<<" zeros="<<x.zeros<<" mismatches=0\n";
    }
}
