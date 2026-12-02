#define POLYGON_LIBRARY
#include "inspect.cpp"
// A proper closed subset of the asymmetric oriented edge-length differences
// is necessary to move any edges without globally reversing the polygon.
bool possible(const Poly &h) {
  vector<pair<P, int>> dirs;
  for (size_t j = 0; j < h.size(); j++) {
    P e = h[(j + 1) % h.size()] - h[j], u = primitive(e);
    int g = gcd(e.x, e.y);
    if (u.x < 0 || (u.x == 0 && u.y < 0)) {
      u = u * (-1);
      g = -g;
    }
    auto it = find_if(dirs.begin(), dirs.end(),
                      [&](const auto &a) { return a.first == u; });
    if (it == dirs.end())
      dirs.emplace_back(u, g);
    else
      it->second += g;
  }
  Poly v;
  vector<int> sign;
  for (auto [u, g] : dirs)
    if (g != 0) {
      v.push_back(u * g);
      sign.push_back(g > 0 ? 1 : -1);
    }
  if (v.size() < 6)
    return false;
  // Include a distinguished vector. A zero sum omitting it is covered by
  // its complement. At least three directions must be left out.
  vector<bool> swap(v.size());
  swap[0] = true;
  auto equalArea = [&]() {
    long long diff = 0;
    for (size_t i = 0; i < v.size(); i++)
      if (swap[i]) {
        for (size_t j = 0; j < v.size(); j++)
          if (!swap[j])
            diff += sign[i] * sign[j] * abs(det(v[i], v[j]));
      }
    return diff == 0;
  };
  auto search = [&](auto &self, int j, P sum, int count) -> bool {
    if (count >= 3 && sum == P{0, 0} && equalArea())
      return true;
    if (count + 3 >= (int)v.size())
      return false;
    for (; j < (int)v.size(); j++) {
      swap[j] = true;
      if (self(self, j + 1, sum + v[j], count + 1))
        return true;
      swap[j] = false;
    }
    return false;
  };
  return search(search, 1, v[0], 1);
}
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
    if (possible(h))
      inspect(h, n);
  }
}
