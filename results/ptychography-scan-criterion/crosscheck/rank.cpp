// Rank of a byte-packed matrix over a small prime field, independently in NTL.
#include <NTL/mat_lzz_p.h>
#include <iostream>
#include <vector>
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const long p = std::stol(argv[1]), rows = std::stol(argv[2]), cols = std::stol(argv[3]);
    NTL::zz_p::init(p);
    NTL::mat_zz_p a;
    a.SetDims(rows, cols);
    std::vector<unsigned char> buf(cols);
    for (long i = 0; i < rows; ++i) {
        if (!std::cin.read(reinterpret_cast<char *>(buf.data()), cols)) return 3;
        for (long j = 0; j < cols; ++j) a[i][j] = buf[j];
    }
    std::cout << NTL::gauss(a) << std::endl;
}
