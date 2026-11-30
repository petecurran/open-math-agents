// Enumerate ordinary paths from 1 and 3 in the presence of a missing 3.
// Compositeness and non-power tests are used only to prune impossible vertices.
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Search {
    unsigned height;
    mpz_class limit;
    unsigned long long visited = 0;
    unsigned long long candidates = 0;
    std::vector<mpz_class> path, bases;

    void visit(const mpz_class& parent) {
        for (mpz_class q = 2*parent-1; q < limit; q = 2*q+1) {
            const unsigned mod3 = mpz_fdiv_ui(q.get_mpz_t(), 3);
            if (q <= 3 || mod3 == 0 || (mod3 == 2 && parent != 3)) continue;
            ++candidates;
            const bool power = mpz_perfect_power_p(q.get_mpz_t()) != 0;
            mpz_class base(q);
            unsigned exponent = 1;
            if (power) {
                // Extract the maximal exponent, leaving a non-power base.
                for (unsigned e = mpz_sizeinbase(q.get_mpz_t(), 2); e >= 2; --e) {
                    if (mpz_root(base.get_mpz_t(), q.get_mpz_t(), e)) {
                        exponent = e;
                        break;
                    }
                }
                if (exponent == 1) std::abort();
            }
            if (mpz_probab_prime_p(base.get_mpz_t(), 17) == 0) continue;
            if (std::find(bases.begin(), bases.end(), base) != bases.end()) continue;
            ++visited;
            if (power) {
                std::cout << base << "^" << exponent << " " << q << " via";
                for (const auto& v : path) std::cout << " " << v;
                std::cout << std::endl;
            }
            path.push_back(q);
            bases.push_back(base);
            visit(q);
            bases.pop_back();
            path.pop_back();
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int height = std::stoi(argv[1]);
    if (height < 2 || height > 22000) return 2;
    Search search{static_cast<unsigned>(height), mpz_class(1) << height, 0, 0, {}, {}};
    for (unsigned root : {1, 3}) {
        search.path = {root};
        search.visit(mpz_class(root));
    }
    std::cout << "Height " << height << " nodes " << search.visited
              << " candidates " << search.candidates << '\n';
}
