// Independent Fermat cover. Visit each modulus once and test every possible
// order by ordinary remainder arithmetic. The first program visits (k,p) pairs.
#include <cstdint>
#include <iostream>
#include <string>

int main(int argc, char **argv) {
    if (argc!=4) return 2;
    using U=std::uint64_t;
    using W=__uint128_t;
    const U bound=std::stoull(argv[1]);
    const unsigned first=std::stoul(argv[2]), last=std::stoul(argv[3]);
    if (first<2 || last<first || last>46 || bound>(U(1)<<46)) return 2;
    const U unit=U(1)<<(first+2);
    for (U m=1; m*unit+1<bound; ++m) {
        const U p=m*unit+1;
        if (p%3!=2) continue;
        bool small=false;
        for (unsigned l : {5,7,11,13,17,19,23,29,31,37,41,43}) {
            if (p!=l && p%l==0) { small=true; break; }
        }
        if (small) continue;
        const unsigned highest=std::min(last,first+unsigned(__builtin_ctzll(m)));
        U r=2;
        for (unsigned k=1; k<=highest; ++k) {
            r=static_cast<W>(r)*r%p;
            if (r==p-1 && k>=first) std::cout<<k<<" "<<p<<"\n";
            if (r==1 || r==p-1) break;
        }
    }
}
