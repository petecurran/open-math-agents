// Independent traversal: a reachable proper power is dyadic, or an odd prime
// power of a Mersenne prime. Test squares and precompute the latter exceptions.
#include <gmpxx.h>
#include <iostream>
#include <set>
#include <string>
#include <vector>

bool prime_exponent(int n) {
    if (n < 2) return false;
    for (int d = 2; d*d <= n; ++d) if (n%d == 0) return false;
    return true;
}

bool possible_prime(const mpz_class& n, const mpz_class& wheel) {
    if (n < 509) return prime_exponent(n.get_si());
    mpz_class common;
    mpz_gcd(common.get_mpz_t(), n.get_mpz_t(), wheel.get_mpz_t());
    if (common != 1) return false;
    mpz_class e = n-1, a, v;
    for (int witness : {2, 3}) {
        a = witness;
        mpz_powm(v.get_mpz_t(), a.get_mpz_t(), e.get_mpz_t(), n.get_mpz_t());
        if (v != 1) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int height = std::stoi(argv[1]);
    if (height < 2 || height > 22000) return 2;
    const mpz_class limit = mpz_class(1) << height;
    mpz_class wheel = 1;
    for (int i = 2; i < 509; ++i) if (prime_exponent(i)) wheel *= i;
    std::set<mpz_class> odd_powers, found;
    for (int m = 3; m <= height/3+1; m += 2) {
        if (!prime_exponent(m)) continue;
        mpz_class p = (mpz_class(1) << m)-1;
        if (!possible_prime(p, wheel)) continue;
        mpz_class q = p*p*p, square = p*p;
        for (int e = 3; q < limit; e += 2, q *= square)
            if (prime_exponent(e)) odd_powers.insert(q);
    }
    // The search even allows reused bases. Any additional paths are harmless.
    std::vector<mpz_class> pending{1,3};
    unsigned long long visited = 0;
    while (!pending.empty()) {
        mpz_class x = std::move(pending.back());
        pending.pop_back();
        for (mpz_class q = 2*x-1; q < limit; q = (q+1)*2-1) {
            if (q < 5) continue;
            unsigned rem = mpz_fdiv_ui(q.get_mpz_t(), 3);
            if (rem == 0 || (rem == 2 && x != 3)) continue;
            bool is_power = odd_powers.count(q);
            if (mpz_fdiv_ui(q.get_mpz_t(), 8) == 1 && mpz_perfect_square_p(q.get_mpz_t())) {
                mpz_class r = q;
                do { mpz_sqrt(r.get_mpz_t(), r.get_mpz_t()); }
                while (mpz_perfect_square_p(r.get_mpz_t()));
                if (possible_prime(r, wheel)) is_power = true;
            }
            if (is_power) found.insert(q);
            if (is_power || possible_prime(q, wheel)) {
                ++visited;
                pending.push_back(q);
            }
        }
    }
    for (const auto& q : found) std::cout << q << '\n';
    std::cout << "Checked height " << height << " nodes " << visited << std::endl;
}
