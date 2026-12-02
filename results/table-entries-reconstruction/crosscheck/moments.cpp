// Split positions into halves. A point and an inverted pair contribute
// polynomial moments.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U = uint64_t;
U coeff[16][16][16], pointWeight[12][12], pairWeight[12][12][12];
struct Half {
  int slice;
  U score, word;
};
int n, all;
U randomWord() {
  static U x = 1171;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  return x;
}
U polynomial(int a, int b, int c, int degree) {
  U sum = 0, ap = 1;
  for (int i = 0; i <= degree; i++, ap *= a) {
    U bp = 1;
    for (int j = 0; j <= degree - i; j++, bp *= b) {
      U cp = 1;
      for (int k = 0; k <= degree - i - j; k++, cp *= c)
        sum += coeff[i][j][k] * ap * bp * cp;
    }
  }
  return sum;
}
// Every inversion is charged at its right endpoint. Earlier left-half values
// enter the right half only through their set, never their order.
vector<Half> half(int mask, int previous, int pos) {
  vector<int> p;
  for (int v = 0; v < n; v++)
    if (mask >> v & 1)
      p.push_back(v);
  vector<Half> result;
  do {
    int used = previous, m = 0, i = pos;
    U word = 0, score = 0;
    for (int v : p) {
      score += pointWeight[i][v];
      for (int bits = used >> (v + 1); bits; bits &= bits - 1)
        score += pairWeight[i][v][v + 1 + __builtin_ctz(bits)];
      m += i * v;
      used |= 1 << v;
      word = word * 16 + v;
      i++;
    }
    result.push_back({m % 16, score, word});
  } while (next_permutation(p.begin(), p.end()));
  return result;
}
map<vector<int>, int> deck(U word) {
  vector<int> p(n);
  for (int i = n - 1; i >= 0; i--) {
    p[i] = word % 16;
    word /= 16;
  }
  map<vector<int>, int> counts;
  for (int s = 1; s <= all; s++)
    if (__builtin_popcount(s) == 5) {
      vector<int> pattern;
      for (int i = 0; i < n; i++)
        if (s >> i & 1) {
          int rank = 0;
          for (int j = 0; j < n; j++)
            rank += (s >> j & 1) && p[j] < p[i];
          pattern.push_back(rank);
        }
      counts[pattern]++;
    }
  return counts;
}
int main(int argc, char **argv) {
  n = stoi(argv[1]);
  int target = stoi(argv[2]);
  assert(n >= 7 && n <= 12 && target >= 0 && target < 16);
  all = (1 << n) - 1;
  for (auto &plane : coeff)
    for (auto &row : plane)
      for (U &v : row)
        v = randomWord();
  for (int i = 0; i < n; i++)
    for (int v = 0; v < n; v++) {
      pointWeight[i][v] = polynomial(i, v, 0, 4);
      for (int u = v + 1; u < n; u++)
        pairWeight[i][v][u] = polynomial(i, v, u, 3);
    }
  vector<pair<U, U>> records;
  for (int mask = 1; mask < all; mask++)
    if (__builtin_popcount(mask) == n / 2) {
      auto left = half(mask, 0, 0);
      array<vector<Half>, 16> right;
      for (auto entry : half(all ^ mask, mask, n / 2))
        right[entry.slice].push_back(entry);
      for (auto a : left)
        for (auto b : right[(16 + target - a.slice) % 16])
          records.emplace_back(a.score + b.score,
                               a.word << (4 * (n - n / 2)) | b.word);
    }
  sort(records.begin(), records.end());
  long ties = 0, collisions = 0;
  for (size_t i = 0; i < records.size(); i++)
    for (size_t j = i + 1;
         j < records.size() && records[j].first == records[i].first; j++) {
      ties++;
      collisions += deck(records[i].second) == deck(records[j].second);
    }
  cout << n << " " << target << " " << records.size() << " " << ties << " "
       << collisions << endl;
}
