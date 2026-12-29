// Exact prefix-pruned census of positive log-concave cyclotomic products
// without prime-index factors. C++17, GCC or Clang with __int128.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <numeric>
#include <stdexcept>
#include <vector>

using I = __int128;
using U = unsigned __int128;
using L = long long;
constexpr int Max = 144;
constexpr int Cut = 12;
int bound;
struct Factor { int n, deg, sign; std::array<int,Max/2+1> s; };
std::vector<Factor> rows[Cut+2][2];
const Factor* path[Max/2+1];
int used=0, deriv[Max/2+1]={};
L first[Cut+1]={1}, visited[Cut+2]={}, terminal[Max+1]={};
L good[Max+1]={}, strict[Max+1]={};
void check(bool ok) { if(!ok) throw std::logic_error("arithmetic check failed"); }
int phi(int n){
    int a=n;
    for(int p=2;p*p<=n;p++)if(n%p==0){
        a-=a/p;
        while(n%p==0)n/=p;
    }
    return n>1?a-a/n:a;
}
int mu(int n){
    int a=1;
    for(int p=2;p*p<=n;p++)if(n%p==0){
        n/=p; a=-a;
        if(n%p==0)return 0;
    }
    return n>1?-a:a;
}
// Multiply two 128-bit nonnegative numbers to four base 2^64 digits.
using Words = std::array<uint64_t,4>;
Words mul(U a,U b){
    uint64_t a0=a,a1=a>>64,b0=b,b1=b>>64;
    U z=U(a0)*b0;
    U x=U(a0)*b1+(z>>64);
    U y=U(a1)*b0+uint64_t(x);
    U t=U(a1)*b1+(x>>64)+(y>>64);
    return {uint64_t(t>>64),uint64_t(t),uint64_t(y),uint64_t(z)};
}
void finish(int deg){
    terminal[deg]++;
    int mid=deg/2;
    I p[Max/2+1]={1};
    bool st=true;
    for(int k=1;k<=mid;k++){
        int sk=0;
        for(int i=0;i<used;i++)sk+=path[i]->s[k];
        if(k<=Cut)check(deriv[k]==sk);else deriv[k]=sk;
        I t=0;
        for(int j=1;j<=k;j++)t+=deriv[j]*p[k-j];
        check(t%k==0);p[k]=t/k;
        if(k<=Cut)check(first[k]==p[k]);
        if(p[k]<p[k-1])return;
        if(p[k]==p[k-1] && k==mid)st=false;
        if(k>=2){
            auto a=mul(p[k-1],p[k-1]),b=mul(p[k],p[k-2]);
            if(a<b)return;
            if(a==b)st=false;
        }
    }
    good[deg]++; strict[deg]+=st;
    std::printf("HIT %d %d",deg,int(st));
    for(int i=0;i<used;i++)std::printf(" %d",path[i]->n);
    std::printf("\n");std::fflush(stdout);
}
void late(int deg,int begin){
    // Degrees below 24 are already excluded by the unimodal census.
    if(deg>=2*Cut)finish(deg);
    const auto &v=rows[Cut+1][0];
    for(int i=begin;i<int(v.size());i++){
        const auto &f=v[i];
        if(deg+f.deg>bound)break;
        path[used++]=&f;
        late(deg+f.deg,i);
        used--;
    }
}
void visit(int w,int deg);
void extend(int w,int deg,L now,L lo,L hi,int side,int start){
    // In one group take all positive contributions before the negative ones.
    if(side==0){
        if(now>=lo)extend(w,deg,now,lo,hi,1,0);
    }else{
        if(now<=hi){
            first[w]=now;
            visited[w]++;
            visit(w+1,deg);
        }
        if(now<=lo)return;
    }
    const auto &v=rows[w][side];
    for(int i=start;i<int(v.size());i++){
        const auto& f=v[i]; int next=deg+f.deg;
        if(next>bound)break;
        L a=now+f.sign;
        if(side==0 && a<lo && L(bound-next)<I(lo-a)*f.deg)break;
        if(side==1 && a>hi && L(bound-next)<I(a-hi)*f.deg)break;
        path[used++]=&f;
        for(int k=w;k<=Cut;k+=w)deriv[k]+=f.s[k];
        extend(w,next,a,lo,hi,side,i);
        for(int k=w;k<=Cut;k+=w)deriv[k]-=f.s[k];
        used--;
    }
}
void visit(int w,int deg){
    if(w>Cut){late(deg,0);return;}
    I t=0;
    for(int k=1;k<=w;k++)t+=I(deriv[k])*first[w-k];
    check(t%w==0);
    L a=L(t/w);
    L lo=w==1?2:first[w-1];
    L hi=w==1?bound:L(std::min<I>(I(first[w-1])*first[w-1]/first[w-2],I(1)<<60));
    if(a+bound-deg<lo || a-(bound-deg)>hi)return;
    extend(w,deg,a,lo,hi,0,0);
}
int main(int argc,char**argv){
    bound=argc>1?std::atoi(argv[1]):120;
    check(bound>=2*Cut && bound<=Max);
    int count=0;
    for(int n=4;n<=2*bound*bound;n++){
        int d=phi(n);
        if(d>bound || d==n-1)continue;
        Factor f{n,d,0,{}};
        int w=Cut+1;
        // The coefficients of z Phi'_n/Phi_n are negative Ramanujan sums.
        for(int j=1;j<=bound/2;j++){
            int r=n/std::gcd(n,j);
            f.s[j]=-mu(r)*(d/phi(r));
            if(j<=Cut && f.s[j] && w>Cut)w=j;
        }
        if(w<=Cut){
            f.sign=f.s[w]/w;
            check(std::abs(f.sign)==1 && f.s[w]==w*f.sign);
            for(int k=1;k<=Cut;k++)if(k%w)check(f.s[k]==0);
        }
        // Verify ||Phi_n||_1 <= 3^(d/2) using the full coefficient list.
        // By reciprocity it suffices to compute through d/2.
        I p[Max/2+1]={1},norm=2,pow3=1;
        for(int j=1;j<=d/2;j++){
            I t=0;
            for(int k=1;k<=j;k++)t+=p[j-k]*f.s[k];
            check(t%j==0);p[j]=t/j;
            norm+=(p[j]<0?-p[j]:p[j])*(j==d/2?1:2);
            pow3*=3;
        }
        check(norm<=pow3);
        rows[w][f.sign<0].push_back(f);count++;
    }
    for(auto& g:rows)for(auto& v:g)
        std::sort(v.begin(),v.end(),[](auto& x,auto& y){
            return x.deg!=y.deg?x.deg<y.deg:x.n<y.n;
        });
    std::printf("factors %d up to degree %d\n",count,bound);
    visit(1,0);
    for(int i=1;i<=Cut;i++)std::printf("prefix %d %lld\n",i,visited[i]);
    std::printf("degree tested log_concave strict\n");
    for(int d=2*Cut;d<=bound;d+=2)
        std::printf("%d %lld %lld %lld\n",d,terminal[d],good[d],strict[d]);
}
