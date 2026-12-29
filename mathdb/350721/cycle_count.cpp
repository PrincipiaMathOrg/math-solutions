// Independent degree-n enumeration for the simultaneous obstruction.
// Uses no path states, determinants, or pruning by sign.
// Build with a C++17 compiler providing __builtin_ctz (e.g. GCC or Clang).
#include <cstdint>
#include <iostream>

namespace {
constexpr int limit = 14;
int n, image[limit + 1];
std::uint64_t hist[limit + 1][limit + 1][limit + 1], total;

void record(int r) {
    unsigned seen = 0;
    int cycles = 0, shortest = n;
    for (int i = 1; i <= n; ++i) {
        if (seen & (1u << i)) continue;
        int length = 0, v = i;
        do {
            seen |= 1u << v;
            ++length;
            v = image[v];
        } while (v != i);
        ++cycles;
        if (length < shortest) shortest = length;
    }
    ++hist[r][cycles][shortest];
    ++total;
}

// In degree n each deficiency has to be the smallest unused value.
// All counts are bounded by 14!, strictly below 2^64.
void visit(int i, unsigned unused, int r) {
    if (i > n) {
        record(r);
        return;
    }
    unsigned choices = unused & ~((1u << (i+1)) - 1);
    const int v = __builtin_ctz(unused);  // At least one bit is set.
    if (v < i) choices |= 1u << v;
    while (choices) {
        const int j = __builtin_ctz(choices);
        choices &= choices - 1;
        image[i] = j;
        visit(i+1, unused ^ (1u << j), r + (j < i));
    }
}
}  // namespace

int main() {
    std::cout << "n,r,cycles,min_cycle,count\n";
    for (n = 2; n <= limit; ++n) {
        for (auto &a : hist)
            for (auto &b : a)
                for (auto &v : b) v = 0;
        total = 0;
        visit(1, ((1u << (n+1)) - 1) ^ 1u, 0);
        for (int r = 1; r < n; ++r)
            for (int c = 1; c <= n; ++c)
                for (int m = 2; m <= n; ++m)
                    if (hist[r][c][m])
                        std::cout << n << ',' << r << ',' << c << ',' << m
                                  << ',' << hist[r][c][m] << '\n';
        std::cerr << "n=" << n << " degree_n_derangements=" << total << '\n';
    }
}
