// Four-way diagrams. Values at leaves are completion counts, saturated at two.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using Node = array<int, 4>;
struct Hash {
  size_t operator()(Node const &a) const {
    U h = 7;
    for (unsigned i : a)
      h = (h + i) * 1000000007;
    return h ^ (h >> 27);
  }
};
struct Diagram {
  vector<Node> nodes = {{0, 0, 0, 0}, {1, 1, 1, 1}, {2, 2, 2, 2}};
  unordered_map<Node, int, Hash> ids;
  unordered_map<U, int> memo;
  int node(Node ns) {
    if (ns[0] < 3 && count(ns.begin(), ns.end(), ns[0]) == 4)
      return ns[0];
    auto [it, fresh] = ids.emplace(ns, nodes.size());
    if (fresh)
      nodes.push_back(ns);
    return it->second;
  }
  int combine(int a, int b, bool plus) {
    if (plus) {
      if (!a || b == 2)
        return b;
      if (!b || a == 2)
        return a;
      if (a == 1 && b == 1)
        return 2;
    } else {
      if (!a || b == 1 || a == b)
        return a;
      if (!b || a == 1)
        return b;
    }
    if (a > b)
      swap(a, b);
    U key = U(a) << 32 | b;
    auto it = memo.find(key);
    if (it != memo.end())
      return it->second;
    Node ns;
    for (int i = 0; i < 4; i++)
      ns[i] = combine(nodes[a][i], nodes[b][i], plus);
    int id = node(ns);
    memo.emplace(key, id);
    return id;
  }
};
Diagram columns, grids;
int height;
map<array<int, 4>, int> ordinalCache;
// Positive state encodes number of ones still needed and previous bit.
// Once the ordinal is seen, 0 means run start, -1 means continuation.
int advance(int s, int bit) {
  if (s <= 0)
    return s;
  int needed = s / 2, prev = s % 2;
  if (bit && needed == 1)
    return -prev;
  return 2 * (needed - bit) + bit;
}
int ordinal(int rem, int a, int b) {
  if (a <= 0 && b <= 0)
    return a == b;
  if (!rem)
    return (a > 0) == (b > 0);
  array<int, 4> key = {rem, a, b, 0};
  auto it = ordinalCache.find(key);
  if (it != ordinalCache.end())
    return it->second;
  Node ns;
  for (int t = 0; t < 4; t++)
    ns[t] = ordinal(rem - 1, advance(a, t & 1), advance(b, t >> 1));
  int id = columns.node(ns);
  ordinalCache[key] = id;
  return id;
}
unordered_map<U, int> productCache;
// For each original row word return the number (0, 1, or >=2) of
// alternative row words accepted by both single-column comparators.
int project(int rem, int a, int b) {
  if (a == 0 || b == 0)
    return 0;
  if (!rem)
    return 1;
  U key = (U(a) << 32 | b) * 32 + rem;
  auto it = productCache.find(key);
  if (it != productCache.end())
    return it->second;
  Node ns{};
  for (int x = 0; x < 4; x++)
    for (int y = 0; y < 4; y++)
      if (__builtin_popcount(x) == __builtin_popcount(y)) {
        int l = columns.nodes[a][(x & 1) + 2 * (y & 1)];
        int r = columns.nodes[b][(x >> 1) + 2 * (y >> 1)];
        ns[x] = grids.combine(ns[x], project(rem - 1, l, r), true);
      }
  int id = grids.node(ns);
  productCache[key] = id;
  return id;
}
map<pair<int, int>, U> totals;
U singles(int rem, int node) {
  if (node < 3)
    return node == 1 ? U(1) << (2 * rem) : 0;
  auto key = make_pair(rem, node);
  auto it = totals.find(key);
  if (it != totals.end())
    return it->second;
  U count = 0;
  for (int c : grids.nodes[node])
    count += singles(rem - 1, c);
  return totals[key] = count;
}
int main(int argc, char **argv) {
  height = stoi(argv[1]);
  assert(height >= 0 && height <= 23);
  int relation = 1;
  for (int j = 1; j <= height; j++) {
    ordinalCache.clear();
    columns.memo.clear();
    relation = columns.combine(relation, ordinal(height, 2 * j, 2 * j), false);
  }
  assert(columns.nodes.size() < (1ULL << 27));
  int root = project(height, relation, relation);
  cout << height << " " << singles(height, root) << " " << columns.nodes.size()
       << " " << grids.nodes.size() << endl;
}
