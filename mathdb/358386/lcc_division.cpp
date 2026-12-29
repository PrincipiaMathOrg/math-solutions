// Second census: divide x^n-1, convolve coefficient lists, compare ratios.
// Fixed public cutoff. Build with GCC or Clang and -std=c++17 -O3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;

using Z = __int128;
using S = int64_t;
constexpr int D=116, K=9, R=D/2;
using Poly = vector<S>;
using Prefix = array<S,K+1>;
struct Factor {int n,d; vector<pair<int,S>> terms;};
vector<Factor> block[K+2];
map<int,Poly> cache;
const Factor *chosen[R+1];
Prefix pref[R+1];
long long reached[K+2], completed[D+1];
void check(bool ok){if(!ok)throw logic_error("failed check");}

// All divisions are monic polynomial long divisions with zero remainder.
const Poly &cyclo(int n){
    auto it=cache.find(n);
    if(it!=cache.end())return it->second;
    Poly f(n+1); f.front()=-1;f.back()=1;
    for(int m=1;m<n;m++)if(n%m==0){
        const auto &a=cyclo(m);
        check(a.back()==1 && a.size()<=f.size());
        Poly q(f.size()-a.size()+1);
        for(int i=int(q.size())-1;i>=0;i--){
            q[i]=f[i+a.size()-1];
            for(int j=0;j<int(a.size());j++){
                Z y=Z(f[i+j])-Z(q[i])*a[j];
                check(INT64_MIN<=y && y<=INT64_MAX);
                f[i+j]=S(y);
            }
        }
        for(S x:f)check(x==0);
        f.swap(q);
    }
    return cache.emplace(n,move(f)).first->second;
}
// Sign of a/b-c/d for strictly positive entries, with no cross product.
int cmp(Z a,Z b,Z c,Z d){
    int s=1;
    for(;;){
        Z u=a/b,v=c/d;
        if(u!=v)return u>v?s:-s;
        a%=b;c%=d;
        if(!a || !c)return (a!=0)*s-(c!=0)*s;
        swap(a,b);swap(c,d);s=-s;
    }
}
void finish(int k,int d){
    if(!d)return;
    completed[d]++;
    // Partial sums are bounded by binom(d,j), by the unit-circle root bound
    // and Vandermonde's identity at each multiplication.
    Z c[R+1]={1};
    int len=0,mid=d/2;
    for(int h=0;h<k;h++){
        const auto &f=*chosen[h];
        int lim=min(mid,len+f.d);
        for(int j=lim;j>0;--j)
            for(auto [i,x]:f.terms){
                if(i>j)break;
                if(j-i<=len)c[j]+=x*c[j-i];
            }
        len=lim;
    }
    bool strict=true;
    for(int j=1;j<=mid;j++){
        if(c[j]<c[j-1])return;
        if(j>1){
            int s=cmp(c[j-1],c[j-2],c[j],c[j-1]);
            if(s<0)return;
            strict=strict && s>0;
        }
    }
    strict=strict && c[mid]>c[mid-1];
    vector<int> ids;
    for(int i=0;i<k;i++)ids.push_back(chosen[i]->n);
    sort(ids.begin(),ids.end());
    printf("HIT %d %d",d,int(strict));
    for(int n:ids)printf(" %d",n);
    printf("\n");
}
void tail(int j,int k,int d){
    if(d>=2*K)finish(k,d);
    const auto &v=block[K+1];
    for(;j<int(v.size()) && d+v[j].d<=D;j++){
        chosen[k]=&v[j];
        tail(j,k+1,d+v[j].d);
    }
}
void search_by_weight(int w,int first,int k,int d){
    if(w>K){tail(0,k,d);return;}
    auto &p=pref[k];
    S x=p[w],lo=p[w-1];
    Z hi=w==1?Z(D):Z(lo)*lo/p[w-2];
    if(x>=lo && x<=hi){
        reached[w]++;
        search_by_weight(w+1,0,k,d);
    }
    // Each remaining factor at this weight changes x by exactly 1 in
    // absolute value. They are ordered by degree, without a sign split.
    Z need=max(Z(1),max(Z(lo)-x,Z(x)-hi));
    const auto &v=block[w];
    for(int j=first;j<int(v.size());j++){
        const auto &f=v[j];
        if(d+need*f.d>D)break;
        auto &t=pref[k+1];
        t=p;
        for(auto [i,b]:f.terms){
            if(i>K)break;
            for(int r=i;r<=K;r++)t[r]+=b*p[r-i];
        }
        chosen[k]=&f;
        search_by_weight(w,j,k+1,d+f.d);
    }
}
void short_cases(const vector<const Factor*> &v,int j,int k,int d){
    finish(k,d);
    for(;j<int(v.size());j++)if(d+v[j]->d<2*K){
        chosen[k]=v[j];short_cases(v,j,k+1,d+v[j]->d);
    }
}
int main(){
    vector<int> phi(2*D*D+1);iota(phi.begin(),phi.end(),0);
    for(int p=2;p<int(phi.size());p++)if(phi[p]==p)
        for(int n=p;n<int(phi.size());n+=p)phi[n]-=phi[n]/p;
    int nf=0;
    for(int n=4;n<int(phi.size());n++){
        int d=phi[n];if(d>D || d==n-1)continue;
        const auto &a=cyclo(n);
        check(int(a.size())==d+1 && equal(a.begin(),a.end(),a.rbegin()) && a[0]==1);
        Factor f{n,d,{}};
        for(int j=1;j<=d;j++)if(a[j])f.terms.emplace_back(j,a[j]);
        auto [w,v]=f.terms.front();
        check(v==1 || v==-1);
        block[min(w,K+1)].push_back(move(f));nf++;
    }
    for(auto &v:block)sort(v.begin(),v.end(),[](auto &u,auto &v){return u.d<v.d;});
    printf("factors %d up to degree %d\n",nf,D);
    vector<const Factor*> small;
    for(const auto &v:block)for(const auto &f:v)if(f.d<2*K)small.push_back(&f);
    short_cases(small,0,0,0);
    pref[0][0]=1;
    search_by_weight(1,0,0,0);
    for(int i=1;i<=K;i++)printf("prefix %d %lld\n",i,reached[i]);
    for(int d=2;d<=D;d+=2)printf("degree %d %lld\n",d,completed[d]);
}
