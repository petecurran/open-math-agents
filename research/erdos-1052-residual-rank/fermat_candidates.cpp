// Exhaust all candidates 1000 <= p < 10^11 for the exceptional Fermat divisor.
// Composite candidates can safely pass the modular test; the Python replay screens them.
#include <cstdint>
#include <iostream>

using integer = std::uint64_t;
using wide = __uint128_t;

int main() {
    constexpr integer bound = 100000000000ULL;
    for (unsigned k = 6; k <= 34; ++k) {
        const integer step = integer(1) << (k + 2);
        const integer start = step % 3 == 1 ? 1 : 2;
        for (integer p = 1 + start * step; p < bound; p += 3 * step) {
            if (p < 1000 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0)
                continue;
            integer r = 2;
            for (unsigned j = 0; j < k; ++j)
                r = static_cast<wide>(r) * r % p;
            if (r == p - 1)
                std::cout << k << " " << p << '\n';
        }
    }
}
