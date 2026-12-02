// Stream one size layer. Working storage is one polygon and its children.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <optional>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
struct P {
  int x, y;
  auto operator<=>(const P &) const = default;
  P operator+(P b) const { return {x + b.x, y + b.y}; }
  P operator-(P b) const { return {x - b.x, y - b.y}; }
  P operator*(int k) const { return {x * k, y * k}; }
};
using Poly = vector<P>;
int det(P a, P b) { return a.x * b.y - a.y * b.x; }
int dot(P a, P b) { return a.x * b.x + a.y * b.y; }
P primitive(P e) {
  int g = gcd(e.x, e.y);
  return {e.x / g, e.y / g};
}
P bez(P u) {
  int a = abs(u.x), b = abs(u.y);
  P r{1, 0}, s{0, 1};
  while (b) {
    int q = a / b;
    int c = a % b;
    a = b;
    b = c;
    P t = r - s * q;
    r = s;
    s = t;
  }
  return {u.x < 0 ? -r.x : r.x, u.y < 0 ? -r.y : r.y};
}
int fl(int d, int m) {
  assert(m > 0);
  return d >= 0 ? d / m : -((-d + m - 1) / m);
}
Poly hull(Poly pts) {
  sort(pts.begin(), pts.end());
  Poly h;
  for (int pass = 0; pass < 2; ++pass) {
    int start = h.size();
    for (P p : pts) {
      while ((int)h.size() >= start + 2 &&
             det(h.back() - h[h.size() - 2], p - h.back()) <= 0)
        h.pop_back();
      h.push_back(p);
    }
    h.pop_back();
    reverse(pts.begin(), pts.end());
  }
  return h;
}
Poly canon(const Poly &h) {
  Poly best;
  int n = h.size();
  for (int i = 0; i < n; i++)
    for (int sign : {1, -1}) {
      P u = primitive(h[(i + sign + n) % n] - h[i]);
      P r = bez(u), v = h[(i - sign + n) % n] - h[i];
      int k = fl(dot(r, v), sign * det(u, v));
      Poly a;
      for (int j = 0; j < n; j++) {
        P d = h[(i + j * sign + n) % n] - h[i];
        int y = sign * det(u, d);
        a.push_back({dot(r, d) - k * y, y});
      }
      if (best.empty() || a < best)
        best = a;
    }
  return best;
}
void print(const Poly &h) {
  for (P p : h)
    cout << p.x << ' ' << p.y << ' ';
  cout << '\n';
}
#ifdef PREFERRED_VERTEX
// Reverse-search filter. Keep a child when the added vertex has the maximum
// invariant priority among vertices whose removal leaves the set planar.
bool preferred(const Poly &h, P added) {
  int n = h.size();
  std::array<int, 5> best{-1, -1, -1, -1, -1}, chosen = best;
  for (int i = 0; i < n; i++) {
    P prev = h[(i - 1 + n) % n], v = h[i], next = h[(i + 1) % n];
    P a = v - prev, b = next - v, base = next - prev;
    int area = det(a, b);
    if (n == 3 && area == gcd(base.x, base.y))
      continue;
    int l = gcd(a.x, a.y), r = gcd(b.x, b.y);
    int t = det(prev - h[(i - 2 + n) % n], a),
        u = det(b, h[(i + 2) % n] - next);
    std::array<int, 5> rank{area, min(l, r), max(l, r), min(t, u), max(t, u)};
    if (v == added)
      chosen = rank;
    best = max(best, rank);
  }
  return chosen == best;
}
#endif
void grow(const Poly &h) {
  int n = h.size();
  set<P> extra;
  for (int i = 0; i < n; i++) {
    P u = primitive(h[(i + 1) % n] - h[i]), r = bez(u);
    P p = h[i] + P{r.y, -r.x};
    optional<int> lo, hi;
    bool feasible = true;
    for (int j = 0; j < n; j++) {
      P v = primitive(h[(j + 1) % n] - h[j]);
      int a = det(v, u), b = det(v, p - h[j]) + 1;
      if (a > 0)
        lo = lo ? max(*lo, -fl(b, a)) : -fl(b, a);
      if (a < 0)
        hi = hi ? min(*hi, fl(b, -a)) : fl(b, -a);
      if (a == 0 && b < 0) {
        feasible = false;
        break;
      }
    }
    if (!feasible)
      continue;
    assert(lo && hi); // the other edges bound both sides of this line
    for (int k = *lo; k <= *hi; k++)
      extra.insert(p + u * k);
  }
  for (P p : extra) {
    Poly pts = h;
    pts.push_back(p);
    Poly child = hull(pts);
#ifdef PREFERRED_VERTEX
    if (!preferred(child, p))
      continue;
#endif
    print(canon(child));
  }
}
#ifndef INSPECT
int main() {
  ios::sync_with_stdio(false);
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    Poly h;
    int x, y;
    while (in >> x >> y)
      h.push_back({x, y});
    grow(h);
  }
}
#endif
