// Six occupied interval rows, unequal outer row lengths, mirrored around
// their common endpoint-centre line (an integral affine reflection).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Row = array<long long, 6>;
long long candidates = 0, convex = 0, hits = 0;
long long moment(const Row &w, const Row &d, int h) {
  long long s = 0;
  for (int j = h; j < 6; j++)
    s += w[j] * w[j - h] * (d[j] - d[j - h]);
  return s;
}
bool symmetric(const Row &w, const Row &d, int h) {
  vector<int> pos, neg;
  for (int j = h; j < 6; j++) {
    int i = j - h, shift = d[j] - d[i];
    for (int u : {-1, 1})
      for (int v : {-1, 1}) {
        int z = shift + u * w[i] + v * w[j];
        auto &plus = u * v > 0 ? pos : neg;
        auto &minus = u * v > 0 ? neg : pos;
        plus.push_back(z);
        minus.push_back(-z);
      }
  }
  sort(pos.begin(), pos.end());
  sort(neg.begin(), neg.end());
  return pos == neg;
}
void test(const Row &w, const Row &d) {
  if (abs(d[2]) > w[2] || abs(d[3]) > w[3])
    return;
  for (int h = 1; h <= 4; h++)
    if (moment(w, d, h) != 0)
      return;
  ++candidates;
  int s = (w[5] - w[0]) % 2;
  Row lo, hi;
  for (int j = 0; j < 6; j++) {
    int left = w[0] + s * j + d[j] - w[j];
    if (left % 2)
      return;
    lo[j] = left / 2;
    hi[j] = lo[j] + w[j] - 1;
  }
  for (int i = 0; i < 6; i++)
    for (int k = i + 1; k < 6; k++)
      for (int j = k + 1; j < 6; j++) {
        if ((j - k) * lo[i] + (k - i) * lo[j] <= (j - i) * (lo[k] - 1))
          return;
        if ((j - k) * hi[i] + (k - i) * hi[j] >= (j - i) * (hi[k] + 1))
          return;
      }
  ++convex;
  for (int h = 1; h <= 4; h++)
    if (!symmetric(w, d, h))
      return;
  ++hits;
  for (auto x : w)
    cout << x << " ";
  for (auto x : d)
    cout << x << " ";
  cout << '\n';
}
void search(int N) {
  candidates = convex = hits = 0;
  for (int m = 1; 2 * m < N; m++)
    for (int n = m + 1; m + n + 4 <= N; n++)
      for (int z = 1; z <= N - m - n; z++) {
        // (a,b,p,s) are lengths and positive doubled displacements at
        // opposing inner rows; the highest relevant lag fixes a permutation.
        set<array<int, 4>> choices{{m, n, z, z}, {z, z, m, n}, {z, n, m, z}};
        for (auto [a, b, p, s] : choices) {
          int rem = N - m - n - a - b;
          if (rem < 2 || p > a || s > b)
            continue;
          for (int c = 1; c < rem; c++) {
            int e = rem - c;
            // The first two interior displacements both zero.
            test({m, c, a, b, e, n}, {0, 0, p, s, 0, 0});
            // Otherwise solve the first moments of lags three and two.
            Row w{m, a, c, e, b, n}, d{0, p, 0, 0, s, 0};
            long long A = -n * c, B = m * e, C = c * (m - b), D = e * (a - n);
            long long rhs3 = -a * b * (s - p), rhs2 = a * e * p - c * b * s;
            long long den = A * D - B * C;
            if (den) {
              long long q = rhs3 * D - B * rhs2, r = A * rhs2 - C * rhs3;
              if (q % den || r % den)
                continue;
              d[2] = q / den;
              d[3] = r / den;
              test(w, d);
            } else {
              for (int q = -c; q <= c; q++) {
                long long r = rhs3 - A * q;
                if (r % B)
                  continue;
                d[2] = q;
                d[3] = r / B;
                test(w, d);
              }
            }
          }
        }
      }
  cerr << N << " moment " << candidates << " convex " << convex << " exact "
       << hits << '\n';
}
int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++)
    search(atoi(argv[i]));
}
