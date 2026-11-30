// Independent sieve: recover candidate indices from gcd(q-1, primorial).
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

struct PrimeProduct {
    int begin, end, left = -1, right = -1;
    mpz_class value = 1;
};

struct IndexPrimes {
    std::vector<int> primes;
    std::vector<PrimeProduct> tree;

    explicit IndexPrimes(int limit) {
        std::vector<bool> prime(limit + 1, true);
        for (int p = 2; p <= limit/p; ++p)
            if (prime[p])
                for (int j = p*p; j <= limit; j += p) prime[j] = false;
        for (int p = 5; p <= limit; ++p)
            if (prime[p]) primes.push_back(p);
        build(0, primes.size());
    }

    int build(int begin, int end) {
        int n = tree.size();
        tree.push_back({begin, end});
        if (end-begin <= 32) {
            for (int j = begin; j < end; ++j) tree[n].value *= primes[j];
        } else {
            int mid = begin+(end-begin)/2;
            int l = build(begin, mid), r = build(mid, end);
            tree[n].left = l;
            tree[n].right = r;
            tree[n].value = tree[l].value * tree[r].value;
        }
        return n;
    }

    void collect(int i, const mpz_class &part, std::vector<int> &hits) const {
        if (part == 1) return;
        const auto &node = tree[i];
        if (node.left < 0) {
            for (int j = node.begin; j < node.end; ++j)
                if (mpz_divisible_ui_p(part.get_mpz_t(), primes[j]))
                    hits.push_back(primes[j]);
            return;
        }
        mpz_class left = gcd(part, tree[node.left].value);
        collect(node.left, left, hits);
        collect(node.right, part/left, hits);
    }
};

bool small_factor(const mpz_class &value, const mpz_class &trial) {
    mpz_class g = gcd(value, trial);
    if (g == 1) return false;
    if (value > 2000 || g != value) return true;
    unsigned x = value.get_ui();
    for (unsigned p = 2; p <= x/p; ++p)
        if (x%p == 0) return true;
    return false;
}

int main(int argc, char **argv) {
    const int limit = argc > 1 ? std::stoi(argv[1]) : 1000000;
    if (limit < 2000 || limit > 100000000) throw std::runtime_error("index bound");
    IndexPrimes index(limit);
    mpz_class trial = 6;
    for (int p : index.primes) {
        if (p >= 2000) break;
        trial *= p;
    }
    int width = 1;
    while (1LL*width*width <= 2LL*limit) ++width;
    std::set<int> found;
    for (int h : {1,2,3,5,7,9,13}) {
        unsigned long d = 1;
        for (int j = 0; j < h; ++j) d *= 3;
        unsigned long m = std::max(5UL,d);
        int bits = 0;
        for (unsigned long k=m; k; k>>=1) ++bits;
        const int maxShift = 1 + width*(1+bits);
        mpz_class scaled = d*4;
        for (int s=3; s<=maxShift; ++s) {
            scaled *= 2;
            mpz_class q = scaled-5, x = scaled/4-1;
            if (small_factor(q,trial) || small_factor(x,trial)) continue;
            mpz_class qminus = q-1;
            std::vector<int> candidates;
            index.collect(0, gcd(qminus,index.tree[0].value), candidates);
            for (int r : candidates) {
                mpz_class z, two=2;
                mpz_powm_ui(z.get_mpz_t(),two.get_mpz_t(),r,q.get_mpz_t());
                if (z != qminus) continue;
                mpz_class xm = x-1;
                mpz_powm(z.get_mpz_t(),two.get_mpz_t(),xm.get_mpz_t(),x.get_mpz_t());
                if (z != 1) continue;
                found.insert(r);
                std::cout << h << ' ' << s << ' ' << r << '\n';
            }
        }
    }
    if (limit == 1000000 && found != std::set<int>{7,47})
        throw std::runtime_error("unexpected million-index candidates");
    std::cout << "Finished through " << limit << std::endl;
}
