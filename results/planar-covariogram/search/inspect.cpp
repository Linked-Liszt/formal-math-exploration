#define INSPECT
#include "grow.cpp"
#include <cstdint>
#include <iomanip>
#include <limits>
#include <map>
// Expected working memory below 10 MB. Positive angular order from hull().
struct Frame {
  P r, u;
  int sign, k;
  P apply(P d) const {
    int y = sign * det(u, d);
    return {dot(r, d) - k * y, y};
  }
};
Poly oriented(Poly h) {
  // CCW, first vertex lexicographically least, translated to the origin.
  if (det(h[1] - h[0], h[2] - h[1]) < 0)
    reverse(h.begin(), h.end());
  rotate(h.begin(), min_element(h.begin(), h.end()), h.end());
  P a = h[0];
  for (P &p : h)
    p = p - a;
  return h;
}
Poly points(const Poly &h) {
  int mx = 0, lo = 0, hi = 0, n = h.size();
  Poly a;
  for (P p : h) {
    mx = max(mx, p.x);
    lo = min(lo, p.y);
    hi = max(hi, p.y);
  }
  for (int x = 0; x <= mx; x++)
    for (int y = lo; y <= hi; y++) {
      P p{x, y};
      bool ok = true;
      for (int j = 0; j < n && ok; j++)
        ok = det(h[(j + 1) % n] - h[j], p - h[j]) >= 0;
      if (ok)
        a.push_back(p);
    }
  return a;
}
void inspect(const Poly &h, int expected) {
  Poly diff;
  for (P p : h)
    for (P q : h)
      diff.push_back(p - q);
  Poly d = hull(diff);
  int n = d.size();
  Poly bestBody;
  int bestWidth = numeric_limits<int>::max();
  vector<Frame> frames;
  for (int i = 0; i < n; i++)
    for (int sign : {1, -1}) {
      P u = primitive(d[(i + sign + n) % n] - d[i]);
      P r = bez(u), v = d[(i - sign + n) % n] - d[i];
      Frame f{r, u, sign, fl(dot(r, v), sign * det(u, v))};
      Poly a;
      int radius = 0;
      for (int j = 0; j < n; j++) {
        P p = f.apply(d[(i + j * sign + n) % n]);
        a.push_back(p);
        radius = max(radius, max(abs(p.x), abs(p.y)));
      }
      if (radius < bestWidth || (radius == bestWidth && a < bestBody)) {
        bestWidth = radius;
        bestBody = a;
        frames.clear();
      }
      if (radius == bestWidth && a == bestBody)
        frames.push_back(f);
    }
  // Every simultaneous GL alignment attaining this difference polygon is
  // represented. Keep all relative orientations that attain the minimum g.
  vector<unsigned char> bestG;
  set<Poly> shapes, seen;
  int w = 0, hh = 0;
  for (P p : bestBody) {
    w = max(w, p.x);
    hh = max(hh, p.y);
  }
  for (Frame f : frames) {
    Poly a;
    for (P p : h)
      a.push_back(f.apply(p));
    a = oriented(a);
    Poly m = a;
    for (P &p : m)
      p = p * (-1);
    a = min(a, oriented(m));
    if (!seen.insert(a).second)
      continue;
    Poly pts = points(a);
    assert((int)pts.size() == expected && expected < 256);
    vector<unsigned char> g((2 * w + 1) * (2 * hh + 1));
    for (P p : pts)
      for (P q : pts)
        g[(p.x - q.x + w) * (2 * hh + 1) + p.y - q.y + hh]++;
    if (bestG.empty() || g < bestG) {
      bestG = g;
      shapes.clear();
    }
    if (g == bestG)
      shapes.insert(a);
  }
  // Hash for external sorting, followed by exact rechecking of every collision.
  uint64_t digest = 14695981039346656037ULL;
  for (int z : {w, hh})
    digest = (digest ^ (unsigned)z) * 1099511628211ULL;
  for (unsigned char z : bestG)
    digest = (digest ^ z) * 1099511628211ULL;
  for (const Poly &a : shapes) {
    cout << hex << setw(16) << setfill('0') << digest << dec << ' ';
    print(a);
  }
}
#ifndef POLYGON_LIBRARY
int main(int argc, char **argv) {
  assert(argc == 2);
  int n = atoi(argv[1]);
  ios::sync_with_stdio(false);
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    Poly h;
    int x, y;
    while (in >> x >> y)
      h.push_back({x, y});
    inspect(h, n);
  }
  return 0;
}
#endif
