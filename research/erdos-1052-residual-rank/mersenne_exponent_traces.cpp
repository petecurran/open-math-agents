// Bound the early missing predecessor of several possible large Mersenne powers.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Wide = __uint128_t;
using Word = std::uint64_t;
struct Table { unsigned p, square, period; std::vector<unsigned> residues; };

unsigned shift_of(Wide x) {
    auto low = static_cast<Word>(x);
    return low ? __builtin_ctzll(low) : 64+__builtin_ctzll(static_cast<Word>(x >> 64));
}

bool fails(unsigned base, unsigned e, Wide power, const std::vector<Table>& tables) {
    unsigned shift = 0;
    Wide offset = 0;
    Word used = 0;
    while (true) {
        offset += Wide(1) << shift;
        auto sum = power + offset;
        if (!sum) return false;
        shift = shift_of(sum);
        Word fresh = 0;
        for (unsigned j=0; j<tables.size(); ++j) {
            const auto& t = tables[j];
            unsigned off = (offset >> 64) ? offset % t.square :
                                           static_cast<Word>(offset) % t.square;
            auto residue = (off + t.residues[e % t.period]) % t.square;
            if (residue % t.p) continue;
            if (t.p == base || residue || fresh || (used & (Word(1)<<j))) return true;
            fresh = Word(1)<<j;
        }
        used |= fresh;
    }
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const unsigned base=std::stoul(argv[1]), limit=std::stoul(argv[2]);
    if ((base != 31 && base != 127 && base != 524287) || limit < 65 || limit > (1u<<30)) return 2;
    // For each e>=65, base^e/2^128 > 2^75 and exceeds all trial primes.
    std::vector<bool> prime(limit+1,true);
    for (unsigned k=2;k<=limit/k;++k) if(prime[k])
        for (unsigned j=k*k;j<=limit;j+=k) prime[j]=false;
    std::vector<Table> tables;
    for (unsigned p=3;p<=127;p+=2) {
        bool good=true;
        for (unsigned j=3;j*j<=p;j+=2) if(p%j==0) good=false;
        if (!good) continue;
        Table t{p,p*p,p*(p-1),{}};
        if(p == base) { t.period=1; t.residues={0}; }
        else {
            unsigned r=1;
            for (unsigned j=0;j<t.period;++j) {t.residues.push_back(r);r=(Word(r)*base)%t.square;}
            if(r!=1) throw std::runtime_error("nonperiodic residues");
        }
        tables.push_back(std::move(t));
    }
    if(tables.size()>64) return 2;
    Wide cur=base;
    unsigned checked=0, remaining=0;
    for(unsigned e=1;e<=limit;e+=2,cur*=Word(base)*base) {
        if(e<65 || !prime[e]) continue;
        ++checked;
        if(!fails(base,e,cur,tables)) {
            std::cout << "survivor " << e << '\n';
            ++remaining;
        }
    }
    std::cout << base << " through " << limit << " primes " << checked
              << " survivors " << remaining << std::endl;
    return remaining ? 1 : 0;
}
