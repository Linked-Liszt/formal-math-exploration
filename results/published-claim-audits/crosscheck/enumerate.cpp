// Visit every n-edge subset of K_n once. A component supports a free
// alternating kernel vector exactly when breadth-first two-colouring succeeds.
#include <cassert>
#include <cstdio>

struct Census {
    int n, adj[8]{}, u[28]{}, v[28]{}, edges=0, tested=0, good=0;
    explicit Census(int size): n(size) {
        for (int i=0;i<n;i++) for (int j=0;j<i;j++) {
            u[edges]=i; v[edges++]=j;
        }
    }
    bool full() const {
        int remaining=(1<<n)-1;
        while (remaining) {
            int frontier=remaining & -remaining, seen=frontier;
            bool odd=false;
            while (frontier) {
                int near=0;
                for (int work=frontier;work;work &= work-1)
                    near |= adj[__builtin_ctz(work)];
                // BFS levels alternate parity. An edge inside a level
                // certifies an odd cycle; otherwise all edges cross levels.
                odd |= bool(near & frontier);
                frontier=near & ~seen;
                seen |= frontier;
            }
            if (!odd) return false;
            remaining &= ~seen;
        }
        return true;
    }
    void visit(int first,int left) {
        if (!left) { ++tested; good+=full(); return; }
        for (int k=first;k<=edges-left;k++) {
            adj[u[k]] ^= 1<<v[k]; adj[v[k]] ^= 1<<u[k];
            visit(k+1,left-1);
            adj[u[k]] ^= 1<<v[k]; adj[v[k]] ^= 1<<u[k];
        }
    }
};
int main() {
    Census square(4);
    for (int i=0;i<4;i++) square.adj[i]=(1<<((i+1)%4))|(1<<((i+3)%4));
    assert(!square.full());
    for (int n=4;n<=8;n+=4) {
        Census c(n); c.visit(0,n);
        std::printf("%d: %d of %d\n",n,c.good,c.tested);
        assert(c.good==(n==4?12:937440) && c.tested==(n==4?15:3108105));
    }
}
