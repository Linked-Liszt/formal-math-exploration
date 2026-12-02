// Exact meet-in-the-middle on integer odd-lag equations. C++20, below 40 MB.
// Optional arguments stripe and total stripes for independent checkpoints.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>

using Word = uint32_t;
using Key = unsigned __int128;
struct KeyHash {
    size_t operator()(Key x) const { return uint64_t(x) ^ (uint64_t(x >> 64) * 0x9e3779b97f4a7c15ULL); }
};
int stripe, stripes;
unsigned classes, processed;
uint64_t matches, solutions;
std::vector<bool> marked(1u << 27);

void solve(Word b) {
    if (marked[b]) return;
    // Every 9-subset has an image containing 0. Mark all affine images
    // containing 0 by choosing the preimage of 0 among the occupied sites.
    for (int u = 1; u < 27; ++u) if (std::gcd(u,27) == 1) {
        for (int anchor = 0; anchor < 27; ++anchor) if (b >> anchor & 1) {
            Word image = 0;
            for (int j = 0; j < 27; ++j) if (b >> j & 1)
                image |= 1u << ((j + 27 - anchor) * u % 27);
            marked[image] = true;
        }
    }
    if (classes++ % stripes != unsigned(stripe)) return;
    ++processed;
    // Base-32 digits 0..13 encode 14 exact cross-correlations.
    // Digit 14 counts occupied sites. No sum of two partials carries.
    std::array<Key,27> column{};
    Key target = Key(12) << 70;
    for (int h = 0; h < 14; ++h) {
        target += Key(8) << (5*h);
        for (int i = 0; i < 27; ++i) {
            auto at = [&](int j){ return (b >> ((27+j)%27)) & 1u; };
            column[i] += Key(at(i+h) + at(i-h)) << (5*h);
        }
    }
    for (auto &c : column) c += Key(1) << 70;
    auto sums = [&](int first, int n) {
        std::vector<Key> keys(1u << n);
        for (unsigned i = 1; i < keys.size(); ++i)
            keys[i] = keys[i & (i-1)] + column[first + std::countr_zero(i)];
        return keys;
    };
    const auto left = sums(0,13), right = sums(13,14);
    std::unordered_multimap<Key,Word,KeyHash> lookup;
    lookup.reserve(left.size());
    for (Word l = 0; l < left.size(); ++l) lookup.emplace(left[l],l);
    for (Word r = 0; r < right.size(); ++r) {
        auto [begin,end] = lookup.equal_range(target-right[r]);
        for (auto it = begin; it != end; ++it) {
            ++matches;
            Word a = it->second | (r << 13);
            uint64_t mask = 0;
            for (int i = 0; i < 54; ++i)
                if (((i%2 ? b : a) >> (i%27)) & 1) mask |= uint64_t(1) << i;
            int sevens = 0, eights = 0;
            for (int h = 1; h < 54; ++h) {
                int v = std::popcount(mask & ((mask << h) | (mask >> (54-h))));
                sevens += v == 7;
                eights += v == 8;
                if (v != 7 && v != 8) break;
            }
            if (sevens == 4 && eights == 49) ++solutions;
        }
    }
}
void choose(int start, int need, Word b) {
    if (!need) { solve(b); return; }
    for (int j = start; j <= 27-need; ++j) choose(j+1,need-1,b | (1u<<j));
}
int main(int argc, char **argv) {
    stripe = argc == 3 ? std::atoi(argv[1]) : 0;
    stripes = argc == 3 ? std::atoi(argv[2]) : 1;
    if (stripe < 0 || stripe >= stripes) return 2;
    choose(1,8,1);
    std::cout << classes << " classes; " << processed << " tested; " << matches
              << " integer matches; " << solutions << " ADS\n";
    return solutions != 0;
}
