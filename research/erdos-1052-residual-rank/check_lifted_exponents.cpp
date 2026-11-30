// Direct 128-bit predecessor traces for survivors of the mixed-modulus cover.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using U=uint64_t;
using Wide=__uint128_t;
struct PrimeTable {
    unsigned p, square, period;
    std::vector<unsigned short> powers;
};

std::vector<PrimeTable> prime_tables() {
    std::vector<PrimeTable> tables;
    for(unsigned p=5;p<=251;p+=2) {
        bool prime=true;
        for(unsigned i=3;i*i<=p;i+=2)if(p%i==0){prime=false;break;}
        if(!prime)continue;
        PrimeTable row{p,p*p,p*(p-1),{}};
        unsigned v=1;
        for(unsigned i=0;i<row.period;++i) {
            row.powers.push_back(static_cast<unsigned short>(v));
            v=3*v%row.square;
        }
        if(v!=1)throw std::runtime_error("unchecked residue period");
        tables.push_back(std::move(row));
    }
    return tables;
}
unsigned trailing(Wide x) {
    U low=static_cast<U>(x);
    if(low)return __builtin_ctzll(low);
    return 64+__builtin_ctzll(static_cast<U>(x>>64));
}
bool obstruction(U b,const std::vector<PrimeTable>& tables) {
    Wide power=1,base=3;
    for(U e=b;e;e/=2){if(e&1)power*=base;base*=base;}
    Wide offset=0;
    unsigned shift=0;
    while(true) {
        offset+=Wide{1}<<shift;
        Wide value=power+offset;
        if(!value)return false;
        const unsigned next=trailing(value);
        if(next<=shift)throw std::runtime_error("trace lost precision");
        shift=next;
        if(offset%3==0)return true;
        const bool fits=(offset>>64)==0;
        for(const auto &row:tables) {
            unsigned off=fits?static_cast<U>(offset)%row.square:offset%row.square;
            unsigned residue=(row.powers[b%row.period]+off)%row.square;
            if(residue && residue%row.p==0)return true;
        }
    }
}
int main(int argc,char **argv) {
    if(argc!=3)return 2;
    std::ifstream input(argv[1]);
    std::ofstream missed(argv[2]);
    if(!input||!missed)throw std::runtime_error("input or output unavailable");
    auto tables=prime_tables();
    U b, lines=0,checked=0,left=0;
    while(input>>b) {
        ++lines;
        if(b<=1000000)continue;
        ++checked;
        if(!obstruction(b,tables)){++left;missed<<b<<'\n';}
    }
    if(!input.eof())throw std::runtime_error("invalid exponent");
    missed.close();
    if(!missed)throw std::runtime_error("writing survivors failed");
    std::cout<<"input="<<lines<<" checked_above_million="<<checked<<" remaining="<<left<<'\n';
    return left?1:0;
}
