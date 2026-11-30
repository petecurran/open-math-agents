// Independently enumerate possible Fermat divisors p < 2^bits at high indices.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    int bits = std::stoi(argv[1]), first = std::stoi(argv[2]), last = std::stoi(argv[3]);
    if (bits<10 || first<8 || first>last || bits-first>53 || last>90) return 2;
    std::vector<unsigned> primes;
    for (unsigned n=5; n<4000; n+=2) {
        bool prime = n%3!=0;
        for (unsigned p: primes) {
            if (p*p>n) break;
            if (n%p==0) { prime=false; break; }
        }
        if (prime) primes.push_back(n);
    }
    // k>=12 makes the smallest candidate exceed the sieve primes.
    if (first<12) return 2;
    const mpz_class two=2;
    for (int k=last; k>=first; --k) {
        uint64_t maximum = bits>k+2 ? (uint64_t(1)<<(bits-k-2))-1 : 0;
        const uint64_t begin = k%2 ? 2 : 1;
        const uint64_t length = maximum<begin ? 0 : (maximum-begin)/3+1;
        const mpz_class step = mpz_class(1)<<(k+2);
        const mpz_class exponent = mpz_class(1)<<k;
        std::vector<unsigned> offsets;
        for (unsigned p: primes) {
            unsigned shift=mpz_fdiv_ui(step.get_mpz_t(),p);
            unsigned delta=3*shift%p, r=(1+begin*shift)%p, i=0;
            while(r!=0) { r=(r+delta)%p; ++i; }
            offsets.push_back(i);
        }
        unsigned hits=0;
        constexpr uint64_t block=1<<18;
        for(uint64_t start=0; start<length; start+=block) {
            size_t n=std::min(block,length-start);
            std::vector<char> allowed(n,1);
            for(size_t i=0; i<primes.size(); ++i) {
                unsigned p=primes[i];
                for(size_t j=(offsets[i]+p-start%p)%p; j<n; j+=p) allowed[j]=0;
            }
            for(size_t j=0;j<n;++j) if(allowed[j]) {
                mpz_class candidate=step*(begin+3*(start+j))+1, residue;
                mpz_powm(residue.get_mpz_t(),two.get_mpz_t(),exponent.get_mpz_t(),
                         candidate.get_mpz_t());
                if(residue+1==candidate) {
                    std::cout<<k<<" divisor "<<candidate<<std::endl;
                    ++hits;
                }
            }
        }
        std::cout<<k<<" checked "<<length<<" candidates, "<<hits<<" hits"<<std::endl;
    }
}
