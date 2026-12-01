// List every odd prime p up to the argument with 2^(p-1) = 1 modulo p^2.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Word = std::uint64_t;

Word power_mod(Word base, Word exponent, Word modulus) {
    Word answer = 1;
    while (exponent) {
        if (exponent & 1)
            answer = (__uint128_t(answer) * base) % modulus;
        base = (__uint128_t(base) * base) % modulus;
        exponent >>= 1;
    }
    return answer;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::string_view argument(argv[1]);
    Word limit = 0;
    auto [end, error] = std::from_chars(argument.begin(), argument.end(), limit);
    if (error != std::errc{} || end != argument.end() || limit < 3 || limit > 500000000)
        return 2;

    std::vector<bool> composite(limit / 2 + 1, false);
    for (Word p = 3; p * p <= limit; p += 2)
        if (!composite[p / 2])
            for (Word odd = p * p; odd <= limit; odd += 2 * p)
                composite[odd / 2] = true;

    Word tested = 0;
    for (Word p = 3; p <= limit; p += 2) {
        if (composite[p / 2]) continue;
        ++tested;
        if (power_mod(2, p - 1, p * p) == 1) std::cout << "lift " << p << '\n';
    }
    std::cout << "completed " << limit << ' ' << tested << '\n';
}
