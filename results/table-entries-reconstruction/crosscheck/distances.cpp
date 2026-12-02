// Outer eight cells at either end determine the largest eight lag counts.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U = uint64_t;
int lag(U x, int d) { return __builtin_popcountll(x & (x >> d)); }
int rev(int x, int n) {
  int y = 0;
  while (n--) {
    y = y * 2 + (x & 1);
    x >>= 1;
  }
  return y;
}
int main(int argc, char **argv) {
  int n = stoi(argv[1]), mid = n + 1 - 16;
  assert(n >= 16 && n <= 33);
  map<vector<int>, vector<pair<int, int>>> buckets;
  for (int a = 1; a < 256; a += 2)
    for (int b = a; b < 256; b += 2) {
      U x = a | (U(rev(b, 8)) << (n - 7));
      vector<int> profile;
      for (int d = n - 7; d <= n; d++)
        profile.push_back(lag(x, d));
      buckets[profile].emplace_back(a, b);
    }
  U pairs = 0, visited = 0;
  map<U, int> laterMatchesAt26;
  vector<int> opposite(1 << mid);
  for (int i = 0; i < (1 << mid); i++)
    opposite[i] = rev(i, mid);
  for (auto &bucket : buckets) {
    vector<pair<U, U>> group;
    for (auto [a, b] : bucket.second) {
      U outer = a | (U(rev(b, 8)) << (n - 7));
      for (int i = 0; i < (1 << mid); i++) {
        if (a == b && i > opposite[i])
          continue;
        U x = outer | (U(i) << 8), key = 0;
        for (int d = 1; d <= 10; d++)
          key = (key << 6) | lag(x, d);
        group.emplace_back(key, x);
      }
    }
    visited += group.size();
    sort(group.begin(), group.end());
    for (size_t i = 0; i < group.size(); i++)
      for (size_t j = i + 1;
           j < group.size() && group[i].first == group[j].first; j++) {
        bool equal = true;
        for (int d = 11; d < n - 7; d++)
          if (lag(group[i].second, d) != lag(group[j].second, d)) {
            equal = false;
            break;
          }
        pairs += equal;
        if (n == 26 && equal)
          laterMatchesAt26[group[i].second]++;
      }
  }
  if (n == 26) {
    // Each size-m fiber has one representative with each of 1..m-1
    // later matches. Recover the published four-class control.
    map<int, int> hist;
    for (const auto &entry : laterMatchesAt26)
      hist[entry.second]++;
    const map<int, int> expected = {{1, 5770}, {2, 1}, {3, 1}};
    assert(hist == expected);
  }
  assert(visited == ((U(1) << (n - 1)) + (U(1) << (n / 2))) / 2);
  cout << n << " " << visited << " " << pairs << endl;
}
