// Split exact integer valuation debts over all primes through a fixed limit.
#include <charconv>
#include <gmpxx.h>
#include <iostream>
#include <string_view>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    unsigned long limit = 0;
    std::string_view argument(argv[1]);
    auto [end, error] = std::from_chars(argument.begin(), argument.end(), limit);
    if (error != std::errc{} || end != argument.end() || limit < 3 || limit > 500000000)
        return 2;
    mpz_class primorial, n;
    mpz_primorial_ui(primorial.get_mpz_t(), limit);
    while (std::cin >> n) {
        if (n < 1) return 2;
        mpz_class small, g;
        mpz_gcd(small.get_mpz_t(), n.get_mpz_t(), primorial.get_mpz_t());
        g = small;
        while (g > 1) {
            n /= g;
            mpz_gcd(g.get_mpz_t(), n.get_mpz_t(), g.get_mpz_t());
        }
        unsigned lower_count = n == 1 ? 0 : 1;
        if (n > 1 && !mpz_perfect_power_p(n.get_mpz_t())) {
            const mpz_class exponent = n - 1;
            for (unsigned base : {2, 3, 5, 7}) {
                mpz_class residue;
                mpz_class witness(base);
                mpz_powm(residue.get_mpz_t(), witness.get_mpz_t(),
                         exponent.get_mpz_t(), n.get_mpz_t());
                if (n > base && residue != 1) {
                    lower_count = 2;
                    break;
                }
            }
        }
        std::cout << small << ' ' << n << ' ' << lower_count << std::endl;
    }
}
