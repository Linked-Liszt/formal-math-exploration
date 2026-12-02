// Filled Newton polygons screen both signed and unsigned possible factors.
#define POLYGON_LIBRARY
#include "inspect.cpp"
#include <array>
#include <fstream>
Poly negative(Poly h) {
  for (P &p : h)
    p = p * (-1);
  return oriented(h);
}
int sizeByPick(const Poly &h) {
  int twiceArea = 0, boundary = 0;
  for (size_t i = 0; i < h.size(); i++) {
    P a = h[i], b = h[(i + 1) % h.size()], e = b - a;
    twiceArea += det(a, b);
    boundary += gcd(e.x, e.y);
  }
  return (twiceArea + boundary) / 2 + 1;
}
Poly sumHull(const Poly &p, const Poly &q, int sign) {
  Poly a;
  for (P v : p)
    for (P w : q)
      a.push_back(v + w * sign);
  return oriented(hull(a));
}
array<long long, 3> moments(const Poly &pts) {
  long long x = 0, y = 0, xx = 0, xy = 0, yy = 0, n = pts.size();
  for (P p : pts) {
    x += p.x;
    y += p.y;
    xx += p.x * p.x;
    xy += p.x * p.y;
    yy += p.y * p.y;
  }
  return {n * xx - x * x, n * xy - x * y, n * yy - y * y};
}
vector<int> counts(const Poly &pts, int w, int h) {
  vector<int> g((2 * w + 1) * (2 * h + 1));
  for (P p : pts)
    for (P q : pts) {
      P d = p - q;
      g[(d.x + w) * (2 * h + 1) + d.y + h]++;
    }
  return g;
}
set<Poly> catalog(int maxN) {
  set<Poly> out;
  for (int n = 3; n <= maxN; n++) {
    ifstream in("layer" + to_string(n));
    assert(in);
    string line;
    while (getline(in, line)) {
      istringstream row(line);
      int x, y;
      Poly h;
      while (row >> x >> y)
        h.push_back({x, y});
      h = oriented(h);
      if (h != negative(h))
        out.insert(h);
    }
  }
  return out;
}
int main(int argc, char **argv) {
  assert(argc == 5);
  int pMax = atoi(argv[1]), qMax = atoi(argv[2]), bound = atoi(argv[3]),
      scale = atoi(argv[4]);
  auto ps = catalog(pMax), qs = catalog(qMax);
  set<Poly> rel; // factor shapes only; search outputs are streamed
  for (const auto &q : qs)
    for (int i = -bound; i <= bound; i++)
      for (int j = -bound; j <= bound; j++)
        for (int k = -bound; k <= bound; k++)
          for (int l = -bound; l <= bound; l++) {
            if (abs(i * l - j * k) != 1)
              continue;
            for (int s = 1; s <= scale; s++) {
              Poly r;
              for (P v : q)
                r.push_back({s * (i * v.x + j * v.y), s * (k * v.x + l * v.y)});
              r = oriented(r);
              rel.insert(min(r, negative(r)));
            }
          }
  long long tried = 0, sameSize = 0, sameMom = 0, hits = 0;
  int largest = 0;
  for (const Poly &p : ps)
    for (const Poly &q : rel) {
      ++tried;
      Poly a = sumHull(p, q, 1), b = sumHull(p, q, -1);
      int n = sizeByPick(a);
      if (n != sizeByPick(b))
        continue;
      ++sameSize;
      auto u = points(a), v = points(b);
      assert((int)u.size() == n && (int)v.size() == n);
      if (moments(u) != moments(v))
        continue;
      ++sameMom;
      int w = 0, h = 0;
      for (Poly *pts : {&u, &v}) {
        int lo = 0, hi = 0;
        for (P pt : *pts) {
          w = max(w, pt.x);
          lo = min(lo, pt.y);
          hi = max(hi, pt.y);
        }
        h = max(h, hi - lo);
      }
      if (counts(u, w, h) != counts(v, w, h))
        continue;
      assert(a != b && a != negative(b));
      ++hits;
      largest = max(largest, n);
      print(a);
      print(b);
      print(p);
      print(q);
    }
  cerr << ps.size() << " base P, " << rel.size() << " oriented/scaled Q; "
       << tried << " combinations; " << sameSize << " equal sizes; " << sameMom
       << " equal moments; " << hits << " hits, largest " << largest << '\n';
}
