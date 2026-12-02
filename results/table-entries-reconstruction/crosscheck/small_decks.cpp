// Full literal pattern histograms, with point-by-point cross-checks of the
// submitted reductions.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U = uint64_t;
struct Card {
  int pattern, inv;
  U marked;
};
int main(int argc, char **argv) {
  int n = stoi(argv[1]), k = stoi(argv[2]);
  assert(n >= 1 && n <= 10 && k >= 1 && k <= 5 && k <= n);
  int choose[11][11] = {};
  for (int i = 0; i <= n; i++) {
    choose[i][0] = 1;
    for (int j = 1; j <= i; j++)
      choose[i][j] = choose[i - 1][j - 1] + choose[i - 1][j];
  }
  map<array<int, 4>, U> weights;
  U seed = 12345;
  for (int a = 0; a < k; a++)
    for (int b = 0; b < k - a; b++)
      for (int c = 0; c < k - a - b; c++) {
        seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        weights[{a, b, c, k - 1 - a - b - c}] = seed ^ (seed >> 33);
      }
  vector<int> q(k);
  iota(q.begin(), q.end(), 0);
  map<vector<int>, Card> patterns;
  map<int, int> digitControl;
  do {
    U score = 0;
    int inv = 0, digits = 0;
    for (int i = 0; i < k; i++) {
      array<int, 4> counts{};
      for (int j = 0; j < k; j++)
        if (i != j)
          counts[2 * (j > i) + (q[j] > q[i])]++;
      inv += counts[1];
      digits = digits * (i + 1) + counts[1];
      score += weights.at(counts);
    }
    int id = patterns.size();
    assert(digitControl.emplace(digits, id).second);
    patterns.emplace(q, Card{id, inv, score});
  } while (next_permutation(q.begin(), q.end()));
  vector<vector<int>> slots;
  vector<Card> lookup(1 << (4 * k));
  for (int s = 1; s < 1 << n; s++)
    if (__builtin_popcount(s) == k) {
      vector<int> indices;
      for (int i = 0; i < n; i++)
        if (s >> i & 1)
          indices.push_back(i);
      slots.push_back(indices);
      auto vals = indices;
      do {
        vector<int> ranks;
        int addr = 0;
        for (int v : vals) {
          ranks.push_back(lower_bound(indices.begin(), indices.end(), v) -
                          indices.begin());
          addr = 16 * addr + v;
        }
        lookup[addr] = patterns.at(ranks);
      } while (next_permutation(vals.begin(), vals.end()));
    }
  // Deleting each position from every card should recover the literal lower
  // deck.
  const bool subdeckCheck = (n >= 7 && n <= 9 && k >= 3);
  vector<vector<int>> deletions(patterns.size()), lowerSlots;
  vector<int> lowerLookup(1 << (4 * (k - 1))), appendMax;
  if (subdeckCheck) {
    map<vector<int>, int> lowerId;
    vector<int> lp(k - 1);
    iota(lp.begin(), lp.end(), 0);
    do {
      int id = lowerId.size();
      lowerId.emplace(lp, id);
      auto lifted = lp;
      lifted.push_back(k - 1);
      appendMax.push_back(patterns.at(lifted).pattern);
    } while (next_permutation(lp.begin(), lp.end()));
    for (auto &[pat, card] : patterns) {
      for (int d = 0; d < k; d++) {
        auto sub = pat;
        sub.erase(sub.begin() + d);
        for (int &x : sub)
          x -= x > pat[d];
        deletions[card.pattern].push_back(lowerId.at(sub));
      }
    }
    for (int m = 1; m < (1 << n); m++)
      if (__builtin_popcount(m) == k - 1) {
        vector<int> indices;
        for (int i = 0; i < n; i++)
          if (m >> i & 1)
            indices.push_back(i);
        lowerSlots.push_back(indices);
        auto values = indices;
        do {
          vector<int> ranks;
          int addr = 0;
          for (int v : values) {
            ranks.push_back(lower_bound(indices.begin(), indices.end(), v) -
                            indices.begin());
            addr = 16 * addr + v;
          }
          lowerLookup[addr] = lowerId.at(ranks);
        } while (next_permutation(values.begin(), values.end()));
      }
  }
  U point[11][11][11] = {};
  for (int i = 0; i < n; i++)
    for (int v = 0; v < n; v++)
      for (int past = max(0, i + v - n + 1); past <= min(i, v); past++)
        for (auto [m, w] : weights)
          point[i][v][past] += w * choose[past][m[0]] * choose[i - past][m[1]] *
                               choose[v - past][m[2]] *
                               choose[n - 1 - i - v + past][m[3]];
  vector<int> p(n);
  iota(p.begin(), p.end(), 0);
  map<vector<unsigned char>, int> fibers;
  vector<int> byInv(1 + n * (n - 1) / 2);
  vector<long long> slicePairs(byInv.size());
  do {
    vector<unsigned char> hist(patterns.size());
    U score = 0, check = 0;
    int inv = 0, cardInv = 0;
    for (auto &s : slots) {
      int addr = 0;
      for (int j : s)
        addr = 16 * addr + p[j];
      auto card = lookup[addr];
      hist[card.pattern]++;
      score += card.marked;
      cardInv += card.inv;
    }
    if (subdeckCheck) {
      vector<int> lower(appendMax.size()), recovered(appendMax.size());
      vector<unsigned char> extension(patterns.size());
      for (auto &s : lowerSlots) {
        int addr = 0;
        for (int j : s)
          addr = 16 * addr + p[j];
        int id = lowerLookup[addr];
        lower[id]++;
        if (p.back() == n - 1 && s.back() != n - 1)
          extension[appendMax[id]]++;
      }
      for (size_t id = 0; id < hist.size(); id++)
        for (int smaller : deletions[id])
          recovered[smaller] += hist[id];
      for (size_t id = 0; id < lower.size(); id++)
        assert(recovered[id] == (n - k + 1) * lower[id]);
      if (p.back() == n - 1) {
        for (auto &s : slots)
          if (s.back() != n - 1) {
            int addr = 0;
            for (int j : s)
              addr = 16 * addr + p[j];
            extension[lookup[addr].pattern]++;
          }
        assert(extension == hist);
      }
    }
    for (int i = 0; i < n; i++) {
      int smaller = 0;
      for (int j = 0; j < i; j++)
        smaller += p[j] < p[i];
      inv += i - smaller;
      check += point[i][p[i]][smaller];
    }
    assert(score == check && (k == 1 || cardInv == inv * choose[n - 2][k - 2]));
    byInv[inv]++;
    slicePairs[inv] += fibers[hist]++;
  } while (next_permutation(p.begin(), p.end()));
  int classes = 0;
  long long pairs = 0;
  for (auto &f : fibers) {
    classes += f.second > 1;
    pairs += 1LL * f.second * (f.second - 1) / 2;
  }
  cout << n << " " << k << " " << fibers.size() << " " << classes << " "
       << pairs;
  for (int i : byInv)
    cout << " " << i;
  for (long long c : slicePairs)
    cout << " " << c;
  cout << endl;
}
