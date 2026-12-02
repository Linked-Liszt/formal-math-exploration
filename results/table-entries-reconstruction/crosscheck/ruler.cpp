// Place the last two interior marks first, then fill from the left.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
using namespace std;
int x[20], freq[60], span;
long long visited, solutions;
bool stopFirst;
int order[] = {18, 17, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
int loss(int i) {
  // Only the first two gaps at either end have coefficients smaller than six.
  const int boundaryDistance = min(i, 18 - i);
  if (boundaryDistance == 0)
    return 3;
  if (boundaryDistance == 1)
    return 1;
  return 0;
}
bool search(int level, int room) {
  visited++;
  if (level == 18) {
    solutions++;
    return stopFirst;
  }
  int i = order[level], lo = i, hi = span - (19 - i);
  for (int j = 0; j < 20; j++)
    if (x[j] >= 0) {
      if (j < i)
        lo = max(lo, x[j] + i - j);
      if (j > i)
        hi = min(hi, x[j] - (j - i));
    }
  for (int v = lo; v <= hi; v++) {
    int cost = 0;
    for (int j = 0; j < 20; j++)
      if (x[j] >= 0) {
        int d = abs(x[j] - v), gap = abs(i - j);
        cost += gap <= 3 ? max(0, d - 11) : max(0, 11 - d);
        if (gap == 1)
          cost += loss(min(i, j)) * (d - 1);
      }
    if (cost > room)
      continue;
    bool ok = true;
    for (int z : x)
      if (z >= 0) {
        if (++freq[abs(z - v)] > 5)
          ok = false;
      }
    x[i] = v;
    if (ok && search(level + 1, room - cost))
      return true;
    x[i] = -1;
    for (int z : x)
      if (z >= 0)
        --freq[abs(z - v)];
  }
  return false;
}
int main(int argc, char **argv) {
  span = atoi(argv[1]);
  assert(span == 55 || span == 56);
  stopFirst = span == 56;
  fill(x, x + 20, -1);
  x[0] = 0;
  x[19] = span;
  freq[span] = 1;
  search(0, 6 * span - 319 - 8); // 54 near pairs; 11*54 - 5*(1+...+10) = 319.
  cout << span << " " << visited << " " << solutions;
  if (solutions)
    for (int v : x)
      cout << " " << v;
  cout << endl;
}
