// Enumerate possible odd prime divisors p = 2 mod 3 of F_k in a size interval.
// Every multiple discarded by the presieve is composite. Survivors can include
// composite pseudodivisors, which is harmless for an upper cover.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;

bool divides_fermat(U p, unsigned k) {
    // Montgomery residues with R=2^64. All p here are below 2^46.
    U inv = 1;
    for (int i=0; i<6; ++i) inv *= 2-p*inv;
    const U one = (static_cast<Wide>(1)<<64) % p;
    U x = (2*one)%p;
    for (unsigned i=0; i<k; ++i) {
        Wide square = static_cast<Wide>(x)*x;
        U multiple = -static_cast<U>(square)*inv;
        U reduced = (square + static_cast<Wide>(multiple)*p)>>64;
        x = reduced>=p ? reduced-p : reduced;
    }
    return x == p-one;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    U bound = std::stoull(argv[1]);
    unsigned first = std::stoul(argv[2]), last = std::stoul(argv[3]);
    if (bound>(U(1)<<46) || first<2 || first>last || last>46) return 2;
    std::vector<unsigned> primes;
    for (unsigned l=5; l<=257; l+=2) {
        bool prime=l%3!=0;
        for (auto q:primes) if (l%q==0) prime=false;
        if (prime) primes.push_back(l);
    }
    constexpr U chunk=1<<19;
    for (unsigned k=first; k<=last; ++k) {
        const U step=U(1)<<(k+2);
        const U start=1+step*(step%3==1 ? 1 : 2), stride=3*step;
        if (start>=bound) continue;
        U count=(bound-1-start)/stride+1;
        std::vector<U> offsets;
        for (auto l:primes) {
            U j=0;
            while ((start%l+j*(stride%l))%l!=0) ++j;
            offsets.push_back(j);
        }
        for (U base=0; base<count; base+=chunk) {
            U len=std::min(chunk,count-base);
            std::vector<char> prime(len,true);
            for (unsigned i=0; i<primes.size(); ++i) {
                U l=primes[i], j=(offsets[i]+l-base%l)%l;
                for (; j<len; j+=l) if (start+stride*(base+j)!=l) prime[j]=false;
            }
            for (U j=0; j<len; ++j) if (prime[j]) {
                U p=start+stride*(base+j);
                if (divides_fermat(p,k)) std::cout<<k<<" "<<p<<"\n";
            }
        }
        std::cout.flush();
        std::cerr<<"Completed k="<<k<<" over "<<count<<" candidates.\n";
    }
}
