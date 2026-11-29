// Generate possible direct children without sieving all integers up to the cutoff.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

using U = std::uint64_t;
using W = __uint128_t;
using Heap = std::priority_queue<U, std::vector<U>, std::greater<U>>;

U modpow(U a, U k, U n) {
    U result=1;
    while (k) {
        if (k&1) result=W(result)*a%n;
        a=W(a)*a%n;
        k>>=1;
    }
    return result;
}

bool prime(U n) {
    // The twelve-base bound exceeds every supported unsigned 64-bit input.
    constexpr U bases[]={2,3,5,7,11,13,17,19,23,29,31,37};
    for (U a : bases) if (n%a==0) return n==a;
    U d=n-1;
    unsigned s=0;
    while (!(d&1)) { ++s; d>>=1; }
    for (U a : bases) {
        U w=modpow(a,d,n);
        if (w==1 || w==n-1) continue;
        bool passed=false;
        for (unsigned j=1;j<s;++j) {
            w=W(w)*w%n;
            if (w==n-1) {passed=true;break;}
        }
        if (!passed) return false;
    }
    return true;
}

struct Closure {
    U bound;
    Heap pending;
    std::vector<U> known;

    mpz_class modulus;
    std::array<mpz_class,512> correction{};
    U subset_checks=0;
    void setup() {
        mpz_ui_pow_ui(modulus.get_mpz_t(),17,512);
        modulus=(modulus+1)/2;
        mpz_class exact=1;
        for (unsigned j=0;j<32;++j) {
            for (unsigned d=1;d<512;d+=32)
                if ((d*modpow(17,j,512))%512==1) correction[d]=exact;
            exact*=17;
        }
    }
    void test_odd_part(U d) {
        if (d%32!=1) return;
        ++subset_checks;
        mpz_class z=2*mpz_class(static_cast<unsigned long>(d))*correction[d%512];
        if (z==0) throw std::logic_error("missing coset");
        mpz_powm_ui(z.get_mpz_t(),z.get_mpz_t(),32,modulus.get_mpz_t());
        z-=1;
        mpz_class g;
        mpz_gcd(g.get_mpz_t(),z.get_mpz_t(),modulus.get_mpz_t());
        if (g!=1) {
            std::cout<<"nontrivial gcd for odd part "<<d<<": "<<g<<std::endl;
            throw std::runtime_error("check the divisor");
        }
    }
    void offer(U d) {
        for (U odd=d; odd<=(bound+1)/2; ) {
            for (U m=2*odd; m<=bound+1; ) {
                U x=m-1;
                if (x>=7 && x%3==1 && x!=7 && x!=13 && x!=31 && prime(x)) pending.push(x);
                if (m>(bound+1)/2) break;
                m*=2;
            }
            if (odd>(bound+1)/34) break;
            odd*=17;
        }
    }
    void subsets(U d, std::size_t start) {
        test_odd_part(d);
        offer(d);
        U maximum=(bound+1)/(2*d);
        for (std::size_t i=start; i<known.size() && known[i]<=maximum; ++i)
            subsets(d*known[i],i+1);
    }
    void generate() {
        setup();
        for (U r : {43,61,67,103}) pending.push(r);
        subsets(1,0);
        while (!pending.empty()) {
            U r=pending.top();pending.pop();
            if (!known.empty() && known.back()==r) continue;
            if (r<=(bound+1)/2) subsets(r,0);
            known.push_back(r);
        }
    }
};

mpz_class product(const std::vector<U>& primes, std::size_t begin, std::size_t end) {
    if (end==begin) return 1;
    if (end-begin==1) return mpz_class(static_cast<unsigned long>(primes[begin]));
    std::size_t middle=begin+(end-begin)/2;
    return product(primes,begin,middle)*product(primes,middle,end);
}

mpz_class trace_power(const mpz_class& m, unsigned u, const mpz_class& n) {
    mpz_class a=2,b=u,c;
    for (std::size_t i=mpz_sizeinbase(m.get_mpz_t(),2);i>0;--i) {
        c=(a*b-u)%n;
        if (mpz_tstbit(m.get_mpz_t(),i-1)) {
            b=(b*b-2)%n;a=c;
        } else {
            a=(a*a-2)%n;b=c;
        }
    }
    return a;
}

int main(int argc, char** argv) {
    const U bound=argc>1 ? std::stoull(argv[1]) : 100000000;
    if (bound<103 || bound>9000000000000000000ULL) return 1;
    Closure pool{bound,Heap{},{}};
    pool.generate();
    std::cout<<"bound "<<bound<<", pool "<<pool.known.size()<<", odd parts checked "<<pool.subset_checks<<std::endl;
    mpz_class power;
    mpz_ui_pow_ui(power.get_mpz_t(),17,512);
    mpz_class n=(power+1)/2;
    for (U q : pool.known) {
        if (q%1024==1 && modpow(17,512,q)==q-1) {
            std::cout<<"factor "<<q<<std::endl;return 2;
        }
    }
    if (argc>2 && std::string(argv[2])=="list") {
        for (U r : pool.known) std::cout<<r<<'\n';
        return 0;
    }
    if (argc>2 && std::string(argv[2])=="pool") return 0;
    mpz_class exponent=2*power*product(pool.known,0,pool.known.size());
    mpz_class disc=21;
    if (mpz_jacobi(disc.get_mpz_t(),n.get_mpz_t())!=-1) return 3;
    mpz_class residue=trace_power(exponent,5,n)-2;
    mpz_class g;
    mpz_gcd(g.get_mpz_t(),residue.get_mpz_t(),n.get_mpz_t());
    std::cout<<"exponent bits "<<mpz_sizeinbase(exponent.get_mpz_t(),2)<<", gcd "<<g<<std::endl;
    return g==1 ? 0 : 2;
}
