// Exhaust all realizable score lists with at most five runs. No gap hypotheses.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
struct Run {int d, c;};
Run runs[5], witness[5];
int n,k,goal,best;
long long visited[6],ties;
int choose2(int x) {return x*(x-1)/2;}
 
// For size k-h, min h(h+1)+2|sum(d-k)|. Complementation gives other sizes.
int exact2(const Run *r,int len) {
    Run tmp[5]={};
    Run *a=tmp+1;
    for(int i=0;i<len;++i) {
        int j=i+5-len;
        tmp[j]=r[i];
        while(j>0 && tmp[j].c<tmp[j-1].c) {swap(tmp[j],tmp[j-1]);--j;}
    }
    if(a[2].d>a[3].d) swap(a[2],a[3]);
    int span=a[3].d-a[2].d;
    int loss=k*(k+1);
    for(int h=0;h<=k && h*(h+1)<loss;++h){
        int cap=h*(h+1);
      for(int w=min(k-h,tmp[0].c);w>=0 && loss>cap;--w) {
        int x=k-h-w;
        for(int i=min(x,a[0].c);i>=0 && loss>cap;--i){
            int start=max(0,x-i-a[2].c-a[3].c);
            for(int j=min(x-i,a[1].c);j>=start && loss>cap;--j) {
                int c=x-i-j, lo=max(0,c-a[2].c), hi=min(c,a[3].c);
                int base=i*a[0].d+j*a[1].d+c*a[2].d+w*tmp[0].d-(k-h)*k;
                // Take v from the last group: imbalance base + v*span, lo<=v<=hi.
                int dist;
                if(base+lo*span>=0) dist=base+lo*span;
                else if(base+hi*span<=0) dist=-(base+hi*span);
                else {int mod=(-base)%span; dist=min(mod,span-mod);}
                loss=min(loss,cap+2*dist);
            }
        }
      }
    }
    return k*(k+1)-loss;
}
void show(const Run *p) {
    for(int i=0;i<5 && p[i].c;++i) printf(" %dx%d",p[i].d,p[i].c);
    puts("");
}
void test(int len){
    ++visited[len];
    int val=exact2(runs,len);
    if(val<goal){printf("FAIL n=%d 2P=%d goal=%d:",n,val,goal);show(runs);exit(1);}
    if(val<best){
        best=val; ties=0;
        for(int j=0;j<5;++j) witness[j]=j<len?runs[j]:Run{0,0};
    }
    ties+=(val==best);
}
// At state (used, total, next), try every possible next score d and run
// length c; a terminal run is forced by the total. Landau suffices at run ends.
void gen(int used,int total,int next,int depth){
    int rem=n-used, need=n*k-total;
    if(need%rem==0){
        int d=need/rem;
        if(d>=next && d<n){runs[depth]={d,rem};test(depth+1);}
    }
    if(depth==4) return;
    for(int d=next;d*rem<need;++d){
        for(int c=1;c<rem;++c){
            int t=total+d*c;
            if(t<choose2(used+c)) break;
            if(n*k-t>(rem-c)*(n-1)) break;
            if(n*k-t<(rem-c)*(d+1)) continue;
            runs[depth]={d,c};
            gen(used+c,t,d+1,depth+1);
        }
    }
}
int main(int argc,char**argv){
    int first=argc>1?atoi(argv[1]):27, last=argc>2?atoi(argv[2]):61;
    for(n=first;n<=last;n+=2){
        k=n/2;
        int e=k;
        // A larger s or t cannot improve the value k.
        for(int s=0;s<=k;++s) for(int t=0;t<=k;++t)
            e=min(e,s*s+t+abs(k-2*s*t-s-t));
        goal=k*k+e;
        best=1000000;
        fill(visited,visited+6,0LL);
        gen(0,0,0,0);
        printf("n=%d goal=%d best=%d counts=%lld,%lld,%lld,%lld,%lld ties=%lld witness:",n,goal,best,visited[1],visited[2],visited[3],visited[4],visited[5],ties);
        show(witness);
        fflush(stdout);
    }
}
