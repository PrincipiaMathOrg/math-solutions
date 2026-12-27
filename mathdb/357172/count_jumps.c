/* Count Garcia's jumps for n = 4,...,LIMIT. ANSI C, no libraries beyond
   printf. Each lane processes a different modulus. For j <= n+1,
   2*j-1 < 4*n-1 and a single subtraction reduces the next square.
   The Python program checks the counts against the defining inequality. */
extern int printf(const char *, ...);
#ifndef LIMIT
#define LIMIT 400000
#endif
#if LIMIT < 4 || LIMIT > 1000000
#error "LIMIT must lie in [4,1000000]"
#endif
#define LANES 32

int main(void) {
    for (unsigned base = 4; base <= LIMIT; base += LANES) {
        unsigned residue[LANES] = {0}, hits[LANES] = {0};
        for (unsigned j = 1; j <= base+1; ++j) {
            for (unsigned k = 0; k < LANES; ++k) {
                unsigned n = base+k;
                unsigned q = 4*n-1;
                unsigned v = residue[k] + 2*j-1;
                v -= (v >= q ? q : 0);
                residue[k] = v;
                hits[k] += (v+j >= 3*n-2);
            }
        }
        for (unsigned k = 0; k < LANES && base+k <= LIMIT; ++k) {
            unsigned n = base+k;
            unsigned q = 4*n-1;
            for (unsigned j = base+2; j <= n+1; ++j) {
                unsigned v = residue[k] + 2*j-1;
                v -= (v >= q ? q : 0);
                residue[k] = v;
                hits[k] += (v+j >= 3*n-2);
            }
            if (printf("%u %u\n", n, hits[k]) < 0) return 1;
        }
    }
    return 0;
}
