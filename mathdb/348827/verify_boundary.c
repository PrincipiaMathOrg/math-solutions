/* Integer certificate for the boundary of the distinct-odd-part product.
   GCC or Clang with 64-bit unsigned long long and unsigned __int128.
   Compile with -O3. No input data and no third-party libraries. */
extern int printf(const char *, ...);
typedef unsigned long long u64;
typedef unsigned __int128 u128;
enum { N=200000, K=12000, START=279, J0=39, W=14 };
typedef struct { u64 d[W]; } Num;
_Static_assert(sizeof(u64)==8 && sizeof(u128)==16,"unexpected word size");
static Num a[N+2], upper[N+2], prefix[N+2];

/* x <- x + m*y. Every carry must fit, or the certificate fails. */
static inline int add(Num *x, const Num *y, unsigned m) {
    u64 carry=0;
    for(int i=0;i<W;i++) {
        u128 z=(u128)y->d[i]*m+x->d[i]+carry;
        x->d[i]=(u64)z;
        carry=(u64)(z>>64);
    }
    return carry==0;
}
static int less(const Num *x,const Num *y) {
    for(int i=W-1;i>=0;i--) {
        if(x->d[i]!=y->d[i])return x->d[i]<y->d[i];
    }
    return 0;
}
static inline u64 scaled(const Num *a0,int s) {
    int i=s/64, j=s%64;
    u64 v=a0->d[i]>>j;
    if(j && i+1<W)v|=a0->d[i+1]<<(64-j);
    return v;
}
/* Sufficient inequality via outward rounding at a common power of 2.
   The largest of the three quotients has at most 62 bits. */
static inline int strict(const Num *x,const Num *y,const Num *z) {
    int i=W-1;
    u64 top;
    do {
        top=x->d[i]|y->d[i]|z->d[i];
        if(top)break;
    } while(--i>=0);
    if(i<0)return 0;
    int s=64*i+64-__builtin_clzll(top)-62;
    if(s<0)s=0;
    u64 l=scaled(x,s)+(s>0), m=scaled(y,s), r=scaled(z,s)+(s>0);
    return (u128)m*m>(u128)l*r;
}
int main(void) {
    a[0].d[0]=1;
    u64 checks=0, tail=0;
    for(int j=1;j<=K;j++) {
        int w=2*j-1;
        int hi=j*j<N+1?j*j:N+1;
        for(int n=hi;n>=w;n--) {
            if(!add(&a[n],&a[n-w],1)){
                printf("overflow %d %d\n",j,n);return 1;
            }
        }
        if(j<J0)continue;
        int last=j*j/2<N?j*j/2:N;
        for(int n=START;n<=last;n++) {
            if(!strict(&a[n-1],&a[n],&a[n+1])) {
                printf("uncertified finite comparison %d %d\n",j,n);return 1;
            }
            checks++;
        }
    }
    /* For any longer product, condition on the largest added odd part.
       There are at most N+1 choices. Each leaves index at most n-2K-1. */
    for(int n=0;n<=N+1;n++) {
        upper[n]=a[n];
        if(n>=2*K+1 && !add(&upper[n],&prefix[n-2*K-1],N+1)){
            printf("upper overflow %d\n",n);return 1;
        }
        prefix[n]=(n && less(&upper[n],&prefix[n-1]))?prefix[n-1]:upper[n];
    }
    for(int n=START;n<=N;n++) {
        if(!strict(&upper[n-1],&a[n],&upper[n+1])) {
            printf("uncertified tail comparison %d\n",n);return 1;
        }
        tail++;
    }
    printf("boundary=%d cutoff=%d rows=%d..%d\n",START,N,J0,K);
    printf("finite=%llu uniform=%llu\n",checks,tail);
    return 0;
}
