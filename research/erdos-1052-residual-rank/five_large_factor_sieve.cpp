// Necessary conditions for a prime p above 32768 dividing the other missing
// predecessor in the B=5 branch. Test the exponents 2^j with j>=2.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint64_t;
using I=std::uint32_t;
constexpr int R=10, NF=7;
constexpr std::array<I,NF> full={7,11,13,19,23,31,61};
constexpr std::array<I,12> aux={11,13,19,29,37,53,59,61,67,83,101,107};
constexpr std::array<I,21> trial={7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89};

bool known(I p) { return std::find(full.begin(),full.end(),p)!=full.end(); }
I powmod(I x, I e, I n) {
    U v=1,b=x;
    while (e) { if(e&1) v=v*b%n; b=b*b%n; e>>=1; }
    return v;
}

struct Tables {
    std::array<std::array<std::array<U,61>,NF>,1<<(R-1)> masks{};
    std::array<std::vector<int>,aux.size()> cost;
    std::array<std::vector<std::vector<I>>,trial.size()> squares;
    Tables() {
        for (unsigned t=0;t<aux.size();++t) {
            I l=aux[t]; I ord=1, v=2;
            while(v!=1) {v=2*v%l; ++ord;}
            if(ord!=l-1) throw std::runtime_error("nonprimitive auxiliary prime");
            cost[t].resize(l);
            for (I z=0;z<l;++z)
                cost[t][z]=powmod(z,1U<<std::countr_zero(l-1),l)==1 ? 10000 :
                            int((known(l)?1:2)*(l-1));
        }
        for (unsigned t=0;t<trial.size();++t) {
            I mod=trial[t]*trial[t];
            squares[t].resize(64,std::vector<I>(mod));
            for(I z=0;z<mod;++z) {
                I v=z;
                for(int j=1;j<64;++j) {
                    v=U(v)*v%mod;
                    squares[t][j][z]=v;
                }
            }
        }
        for(I r=1;r<(1U<<R);r+=2) {
            U low=r;
            for(int j=1;j<64;++j) {
                low*=low;
                if(j<2) continue;
                // p=r mod 2^R determines its dyadic power mod 2^(R+j).
                int w=std::min(29,R+j-1);
                U neg= -low;
                for(unsigned t=0;t<NF;++t) {
                    I l=full[t];
                    std::array<bool,61> bad{};
                    for(int i=1;i<=w;++i) if((neg>>i)&1) {
                        U c=neg% (U(1)<<i);
                        bad[(l-c%l)%l]=true;
                    }
                    for(I z=1;z<l;++z) {
                        I v=powmod(z,powmod(2,j,l-1),l);
                        if(!bad[v]) masks[r/2][t][z]|=U(1)<<j;
                    }
                }
            }
        }
    }

    int upper(I p) const {
        int h=std::countr_zero(p-1)+std::countr_zero(p+1);
        int best=10000;
        for(unsigned t=0;t<aux.size();++t) {
            I l=aux[t];
            int steps=cost[t][p%l];
            if(steps>=best+h || steps==10000) continue;
            int j=std::max({1,int(std::countr_zero(l-1)),steps+2-h});
            while(j<16 && (U(1)<<j)*(std::bit_width(p)-1)<=U(30+steps)) ++j;
            best=std::min(best,j);
        }
        return best;
    }

    bool survives(I p,int j,U low) const {
        int floorlog=std::bit_width(p)-1;
        // Every inspected checkpoint exceeds 2^30. In particular all are
        // distinct full powers larger than every trial prime.
        int w=j>=4 ? 58 : std::min(58,(1<<j)*floorlog-31);
        U bits=(-low)&((U(1)<<(w+1))-2);
        for(unsigned t=0;t<trial.size();++t) {
            I l=trial[t], mod=l*l;
            I v;
            if(j<64) v=squares[t][j][p%mod];
            else v=powmod(p%mod,powmod(2,j,l*(l-1)),mod);
            bool previous=false;
            for(U positions=bits;positions;positions&=positions-1) {
                int i=std::countr_zero(positions);
                U c=(-low)&((U(1)<<i)-1);
                if((c+v)%l) continue;
                if(known(l) || previous || (c+v)%mod) return false;
                previous=true;
            }
        }
        return true;
    }
};

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);
    if(lo<32769 || hi>(U(1)<<30) || lo>=hi) return 2;
    lo|=1;
    static Tables tab;
    std::vector<I> primes;
    for(I l=3;U(l)*l<hi;l+=2) {
        bool good=true;
        for(I q:primes) { if(q*q>l) break; if(l%q==0) {good=false;break;} }
        if(good) primes.push_back(l);
    }
    constexpr U block=1<<19;
    U tested=0,open=0,prefix=0;
    for(U first=lo;first<hi;first+=2*block) {
        U n=std::min(block,(hi-first+1)/2);
        std::vector<char> candidates(n,true);
        for(I l:primes) {
            U x=std::max(U(l)*l,((first+l-1)/l)*l);
            if(!(x&1)) x+=l;
            for(;x<first+2*n;x+=2*l) candidates[(x-first)/2]=false;
        }
        for(U i=0;i<n;++i) if(candidates[i]) {
            I p=first+2*i;
            if(!(p&(p+1))) continue; // Mersenne bases treated separately
            ++tested;
            int end=tab.upper(p);
            if(end==10000) { std::cout<<p<<" -1\n";++open;continue; }
            U mask=end>=64 ? ~U(3) : ((U(1)<<end)-1)&~U(3);
            const auto& row=tab.masks[(p% (1<<R))/2];
            for(unsigned t=0;t<NF && mask;++t) mask&=row[t][p%full[t]];
            if(!mask && end<=64) continue;
            U low=p;
            for(int j=1;j<end;++j) {
                low*=low;
                if(j<2 || (j<64 && !(mask&(U(1)<<j)))) continue;
                ++prefix;
                if(tab.survives(p,j,low)) {std::cout<<p<<" "<<j<<"\n";++open;}
            }
        }
        std::cout.flush();
    }
    std::cerr<<"Primes "<<tested<<", after prefix "<<prefix<<", unresolved "<<open<<"\n";
}
