// Independent natural-residue enumeration of the two powers in the word certificate.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

int main() {
    constexpr int modulus=111546435;
    const int primes[]={3,5,7,11,13,17,19,23};
    std::vector<uint64_t> units((modulus+63)/64,~uint64_t{0});
    for (int p: primes)
        for (int i=0;i<modulus;i+=p) units[i/64]&=~(uint64_t{1}<<(i%64));
    units.back()&=(uint64_t{1}<<(modulus%64))-1;
    std::vector<int> prefix(units.size()+1);
    for (size_t i=0;i<units.size();++i)
        prefix[i+1]=prefix[i]+__builtin_popcountll(units[i]);
    const int count=prefix.back();
    if (count!=36495360) throw std::runtime_error("wrong unit count");
    auto rank=[&](int r) {
        const auto lower=(uint64_t{1}<<(r%64))-1;
        return prefix[r/64]+__builtin_popcountll(units[r/64]&lower);
    };
    std::vector<uint32_t> ways(count,1), next(count), witness;
    for (int step=1;step<=96;++step) {
        int index=0;
        for (size_t i=0;i<units.size();++i)
            for (auto bits=units[i];bits;bits&=bits-1) {
                int u=static_cast<int>(64*i)+__builtin_ctzll(bits);
                int v=2*u;
                if (v>=modulus) v-=modulus;
                int z=v-1;
                // v is a unit and is positive. A zero residue can be tested safely.
                uint64_t total=ways[rank(v)];
                if ((units[z/64]>>(z%64))&1) total+=ways[rank(z)];
                if (total>UINT32_MAX) throw std::overflow_error("32-bit path count");
                next[index++]=static_cast<uint32_t>(total);
            }
        if (index!=count) throw std::runtime_error("enumeration incomplete");
        ways.swap(next);
        if (step==84) witness=ways;
    }
    __uint128_t left=1,right=1;
    for (int i=0;i<12;++i) {left*=16;right*=19;}
    for (int i=0;i<count;++i)
        if (!witness[i] || left*ways[i]>right*witness[i])
            throw std::runtime_error("failed state inequality");
    auto max84=*std::max_element(witness.begin(),witness.end());
    auto max96=*std::max_element(ways.begin(),ways.end());
    if (max84!=39239267 || max96!=293767189) throw std::runtime_error("disagreeing maxima");
    std::cout<<count<<" directly indexed units verified; maxima "<<max84<<" and "<<max96<<"\n";
}
