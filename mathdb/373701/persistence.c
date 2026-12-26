/* Fixed-point certificate for the N=10000 persistence profile.
   Compile with GCC or Clang (unsigned __int128 required).
   No floating point, external tables or numerical libraries. */
extern int printf(const char *, ...);
typedef unsigned long long u64;
typedef unsigned __int128 U;
#define S ((U)1 << 96)
#define MASK (((U)1 << 48)-1)
#define CHECK(expr) do { if (!(expr)) { printf("failed at line %d\n",__LINE__); return 1; } } while(0)

static U tab[8][4096];

/* floor(a*b / S), for 0 <= a,b <= S. */
static U mul(U a,U b) {
    U ah=a>>48, al=a&MASK, bh=b>>48, bl=b&MASK;
    return ah*bh + ((ah*bl+al*bh+((al*bl)>>48))>>48);
}

/* Largest integer y with y^2 < x*S. */
static U root(U x) {
    U a=0,b=S;
    while (a+1<b) {
        U m=(a+b)>>1;
        if (mul(m,m)<x) a=m;
        else b=m;
    }
    return a;
}
static void prepare(void) {
    U v=S/10;
    for(int i=0;i<8;i++) {
        tab[i][0]=S;
        for(int j=11;j>=0;j--) {
            v=root(v);
            for(int k=0;k<4096;k+=2<<j)
                tab[i][k+(1<<j)]=mul(tab[i][k],v);
        }
    }
}

/* Return T close to S*10^(-n/d), with absolute error < 12000. */
static U value(unsigned n,unsigned d) {
    if(n==d) return S/10;
    U bits=((U)n<<96)/d, result=S;
    for(int i=0;i<8;i++) result=mul(result,tab[i][(bits>>(84-12*i))&4095]);
    return result;
}
static void show(const char *name,U v) {
    printf("%s %llu %llu\n",name,(u64)(v>>64),(u64)v);
}

int main(void) {
    const int N=10000, h=92103;
    const U err=12000, K=30397487, totalErr=2*K*err;
    U D=0;
    prepare();
    for(int pass=0;pass<2;pass++) {
        /* Consecutive fractions a/b, p/q of the Farey sequence of order N.
           At a/b=1/1 the next fraction is just a sentinel. */
        int a=0,b=1,p=1,q=N;
        U J=0, measure=0, count=0;
        for(;;) {
            int s=(h/b+1)*b;
            int r=b==1 ? 1 : b-q%b;
            CHECK(0<=a && a<=b && 1<=b && b<=N);
            CHECK(b==1 || (0<r && r<b && a*r%b==1));
            unsigned dl=b*(s+r), dr=b*(s+b-r);
            CHECK(dl<(1U<<31) && dr<(1U<<31));
            U left=a==0 ? S/10 : value((b-a)*(s+r)+1,dl);
            U right=a==b ? S : value((b-a)*(s+b-r)-1,dr);
            CHECK(left>=S/11 && right<=S && right>left+2*err);
            if(pass) {
                if(a==b) {
                    show("min_x",left);
                    show("min_prefix",J);
                } else {
                    /* All other left endpoints give a ratio above 0.12537. */
                    CHECK(D+9*J>10*totalErr);
                    CHECK((D+9*J-10*totalErr)*100000>9*(left+err)*12537);
                }
            }
            J+=right-left;
            if(a!=0) measure+=S/dl;
            if(a!=b) measure+=S/dr;
            count++;
            CHECK(count<=K && J<=S && measure<=S);
            if(pass) {
                if(a==0) {
                    show("max_x",right);
                    show("max_prefix",J);
                } else {
                    /* All other right endpoints give a ratio below 0.12541. */
                    CHECK((D+9*J+10*totalErr)*100000<9*(right-err)*12541);
                }
            }
            if(a==b) break;
            CHECK(b*p-a*q==1 && b+q>N);
            int k=(N+b)/q;
            int u=k*p-a, v=k*q-b;
            a=p; b=q; p=u; q=v;
        }
        CHECK(count==K);
        if(!pass) {
            D=J;
            show("count",count);
            show("measure",measure);
            show("D",D);
        } else CHECK(D==J);
    }
    return 0;
}
