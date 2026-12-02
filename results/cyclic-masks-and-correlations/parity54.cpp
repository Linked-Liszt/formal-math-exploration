// Independent check of the (54,21) exclusion by binary linear algebra.
// No even-lag target lookup. Independent generation of the smaller row.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>

using Mask = uint32_t;
constexpr Mask mask27 = (1u << 27) - 1;

Mask shift(Mask b, int j) {
    return ((b << j) & mask27) | (b >> (27 - j));
}

bool canonical(Mask b) {
    for (int u = 1; u < 27; ++u) {
        if (std::gcd(u, 27) != 1) continue;
        Mask scaled = 0;
        for (int i = 0; i < 27; ++i)
            if (b & (1u << i)) scaled |= 1u << (u * i % 27);
        for (int j = 0; j < 27; ++j)
            if (shift(scaled, j) < b) return false;
    }
    return true;
}

bool solution(Mask a, Mask b) {
    if (std::popcount(a) != 12 || std::popcount(a & b) != 4) return false;
    // Reconstruct the ordinary 54-bit word, then use direct rotated overlaps.
    uint64_t word = 0;
    for (int i = 0; i < 54; ++i)
        if (((i % 2 ? b : a) >> (i % 27)) & 1) word |= uint64_t(1) << i;
    int low = 0;
    for (int s = 1; s <= 53; ++s) {
        int count = std::popcount(word & ((word >> s) | (word << (54 - s))));
        if (count != 7 && count != 8) return false;
        low += count == 7;
    }
    return low == 4;
}

int main() {
    std::array<int, 27> bits{};
    std::fill(bits.end() - 9, bits.end(), 1);
    std::array<unsigned, 14> byRank{};
    uint64_t tested = 0;
    do {
        Mask b = 0;
        for (int i = 0; i < 27; ++i) b |= Mask(bits[i]) << i;
        if (!canonical(b)) continue;

        // All odd shifts have even overlap. Over F2 this is a homogeneous
        // system with 13 rows on A. Put it in reduced row echelon form.
        std::array<Mask, 13> eq{};
        for (int h = 1; h <= 13; ++h)
            eq[h-1] = shift(b, h) ^ shift(b, 27-h);
        std::array<int, 27> pivot;
        pivot.fill(-1);
        int rank = 0;
        for (int i = 0; i < 27; ++i) {
            int r = rank;
            while (r < 13 && !(eq[r] & (1u << i))) ++r;
            if (r == 13) continue;
            std::swap(eq[rank], eq[r]);
            for (int j = 0; j < 13; ++j)
                if (j != rank && (eq[j] & (1u << i))) eq[j] ^= eq[rank];
            pivot[i] = rank++;
        }
        ++byRank[rank];
        std::array<Mask, 27> basis{};
        int dimension = 0;
        for (int i = 0; i < 27; ++i) {
            if (pivot[i] >= 0) continue;
            Mask v = 1u << i;
            for (int j = 0; j < 27; ++j)
                if (pivot[j] >= 0 && (eq[pivot[j]] & (1u << i))) v |= 1u << j;
            basis[dimension++] = v;
        }
        Mask a = 0;
        const Mask bound = 1u << dimension;
        tested += bound;
        for (Mask i = 1; i < bound; ++i) {
            a ^= basis[std::countr_zero(i)];
            if (solution(a, b)) {
                std::cout << "FOUND A=" << a << " B=" << b << "\n";
                return 1;
            }
        }
    } while (std::next_permutation(bits.begin(), bits.end()));
    for (int i = 0; i <= 13; ++i)
        if (byRank[i]) std::cout << "rank " << i << " representatives " << byRank[i] << "\n";
    std::cout << "EXHAUST including zero vectors " << tested << "\n";
}
