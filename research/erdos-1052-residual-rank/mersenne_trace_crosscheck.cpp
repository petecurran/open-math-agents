// Independent residue-by-residue division along prime-exponent traces.
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using X = __uint128_t;
struct Row {
    unsigned p, mod;
    std::array<unsigned,128> inv{};
    std::vector<unsigned> cycle;
};

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    const unsigned p=std::stoul(argv[1]), limit=std::stoul(argv[2]);
    if ((p!=31 && p!=127 && p!=524287) || limit<65 || limit>(1u<<30)) return 2;
    std::vector<unsigned> small;
    for(unsigned n=2;n<=limit/n;++n) {
        bool prime=true;
        for(unsigned q:small) {
            if(q*q>n) break;
            if(n%q==0){prime=false;break;}
        }
        if(prime) small.push_back(n);
    }
    std::vector<Row> rows;
    for(unsigned q:small) {
        if(q==2) continue;
        if(q>193) break;
        Row r{q,q*q,{},{}};
        r.inv[0]=1;
        for(size_t i=1;i<r.inv.size();++i) {
            const auto v=r.inv[i-1];
            r.inv[i]=(v+(v%2)*r.mod)/2;
        }
        if(q==p) r.cycle.push_back(0);
        else {
            unsigned v=1;
            do {
                r.cycle.push_back(v);
                v=(U(v)*p)%r.mod;
            } while(v!=1);
        }
        rows.push_back(std::move(r));
    }
    std::array<std::array<X,256>,4> bytes{};
    X step=p;
    for(auto& digit:bytes) {
        digit[0]=1;
        for(unsigned j=1;j<256;++j) digit[j]=digit[j-1]*step;
        step=digit.back()*step;
    }
    const auto fails=[&](unsigned e) {
        X low=1;
        unsigned copy=e, bits=128, count=0;
        std::array<unsigned char,128> shifts{};
        for(const auto& digit:bytes){low*=digit[copy&255];copy>>=8;}
        while(++low) {
            U bot=static_cast<U>(low);
            unsigned j=bot ? __builtin_ctzll(bot) : 64+__builtin_ctzll(static_cast<U>(low>>64));
            if(j>=bits) break;
            bits-=j; low>>=j; shifts[count++]=j;
        }
        for(const auto& r:rows) {
            unsigned v=r.cycle[e%r.cycle.size()];
            bool used=(p==r.p);
            for(unsigned i=0;i<count;++i) {
                v=(U(v+1)*r.inv[shifts[i]])%r.mod;
                if(v%r.p==0) {
                    if(used || v!=0) return true;
                    used=true;
                }
            }
        }
        return false;
    };
    unsigned total=0, left=0;
    constexpr unsigned block=1u<<17;
    for(unsigned start=65;start<=limit;start+=block) {
        unsigned end=std::min(limit+1,start+block);
        std::vector<bool> ok(end-start,true);
        for(unsigned q:small) {
            if(q*q>=end) break;
            unsigned first=std::max(q*q,((start+q-1)/q)*q);
            for(unsigned v=first;v<end;v+=q) ok[v-start]=false;
        }
        for(unsigned i=0;i<ok.size();++i) if(ok[i]) {
            ++total;
            if(!fails(start+i)){std::cout<<"survivor "<<start+i<<'\n';++left;}
        }
    }
    std::cout<<p<<" through "<<limit<<" primes "<<total<<" survivors "<<left<<std::endl;
    return left?1:0;
}
