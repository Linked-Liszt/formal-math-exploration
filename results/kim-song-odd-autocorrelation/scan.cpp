// Optional faster generator. Stream one representative per complement pair.
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    const int n = std::atoi(argv[1]);
    if (n < 4 || n > 32 || n % 2) return 1;
    const uint64_t mask = (uint64_t{1} << n) - 1;
    for (uint64_t w = 0; w < (mask+1)/2; ++w) {
        const uint64_t doubled = w | ((mask ^ w) << n);
        bool optimal = true;
        for (int t = 1; t < n/2; ++t) {
            const int mismatch = std::popcount((w ^ (doubled >> t)) & mask);
            if (std::abs(n - 2*mismatch) > 2) {
                optimal = false;
                break;
            }
        }
        if (optimal) std::cout << w << '\n';
    }
}
