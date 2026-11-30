// Independent full replay for large prime bases. First use the initial
// unbroken halving chain. On surviving exponents, trace odd parts by division
// in the small residue rings. No cumulative-offset word tables are used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U=std::uint64_t;
using I=std::uint32_t;
constexpr int maxJ=256;
constexpr std::array<I,25> mods={11,7,13,19,23,31,61,17,29,37,41,43,47,53,59,
                                 67,71,73,79,83,89,97,101,103,107};
bool fixed(I p) { return p==7||p==11||p==13||p==19||p==23||p==31||p==61; }
struct Rule {
    I l, square;
    std::vector<std::array<U,4>> keep;
    std::vector<bool> tail;
    std::array<I,64> inv{};
    std::vector<std::vector<I>> starts;
    explicit Rule(I prime):l(prime),square(l*l),keep(l),tail(l),starts(32,std::vector<I>(square)) {
        inv[0]=1;
        for(int i=1;i<64;++i) inv[i]=U(inv[i-1])*((square+1)/2)%square;
        for(I r=1;r<square;++r) {
            I v=r;
            for(int j=1;j<32;++j) { v=U(v)*v%square; starts[j][r]=v; }
        }
        for(I r=1;r<l;++r) {
            I v=r;
            for(int j=1;j<maxJ;++j) {
                v=v*v%l;
                if(j<2) continue;
                I x=v;
                int hits=0;
                // For p odd v2(p^(2^j)-1)>=j+2, giving j+1 odd halves.
                for(int i=1;i<=std::min(j+1,2*int(l-1));++i) {
                    x=(x+1)*((l+1)/2)%l;
                    if(x==0 && (++hits==2 || fixed(l))) break;
                }
                if(hits<2 && (!fixed(l)||hits==0)) keep[r][j/64]|=U(1)<<(j%64);
            }
            // Check a whole periodic orbit of repeated squaring modulo l.
            // From index 256 onward the first 2(l-1) halves are all odd.
            v=v*v%l;
            I first=v;
            bool good=true;
            do {
                I x=v; int hits=0;
                for(I i=0;i<2*(l-1);++i) {
                    x=(x+1)*((l+1)/2)%l;
                    if(x==0) ++hits;
                }
                if(hits<2 && (!fixed(l)||!hits)) {good=false;break;}
                v=v*v%l;
            } while(v!=first);
            tail[r]=good;
        }
    }

    bool fails(I p,int j,const std::vector<int>& shifts) const {
        I x=p%square;
        if(j<32) x=starts[j][x];
        else for(int i=0;i<j;++i) x=U(x)*x%square;
        bool used=false;
        for(int shift:shifts) {
            x=U(x+1)*inv[shift]%square;
            if(x%l) continue;
            if(fixed(l)||used||x!=0) return true;
            used=true;
        }
        return false;
    }
};

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);
    if(lo<32769 || hi>(U(1)<<30) || lo>=hi) return 2;
    std::vector<Rule> rules;
    for(I m:mods) rules.emplace_back(m);
    std::vector<bool> composite((hi+1)/2);
    composite[0]=true;
    for(U l=3;l*l<hi;l+=2) if(!composite[l/2])
        for(U v=l*l;v<hi;v+=2*l) composite[v/2]=true;
    U primes=0, surviving=0;
    std::vector<int> shifts;
    for(I p=lo|1;p<hi;p+=2) {
        if(composite[p/2] || (p&(p+1))==0) continue;
        ++primes;
        std::array<U,4> mask={~U(3),~U(0),~U(0),~U(0)};
        bool tail=false;
        for(const auto& rule:rules) {
            I z=p%rule.l;
            for(int b=0;b<4;++b) mask[b]&=rule.keep[z][b];
            tail=tail||rule.tail[z];
            if(tail && !(mask[0]|mask[1]|mask[2]|mask[3])) break;
        }
        if(!tail) {std::cout<<p<<" -1\n";++surviving;}
        U power=p;
        int previous=0;
        for(int b=0;b<4;++b) while(mask[b]) {
            int j=64*b+std::countr_zero(mask[b]);
            mask[b]&=mask[b]-1;
            while(previous<j) { power*=power; ++previous; }
            int width=j>=4?60:std::min(60,(1<<j)*int(std::bit_width(p)-1)-31);
            U x=power&((U(1)<<width)-1);
            shifts.clear();
            while(width>0) {
                ++x;
                int shift=std::countr_zero(x);
                if(shift>=width) break;
                shifts.push_back(shift);
                x>>=shift;
                width-=shift;
            }
            bool obstruction=false;
            for(const auto& rule:rules) if(rule.fails(p,j,shifts)) {obstruction=true;break;}
            if(!obstruction) {std::cout<<p<<" "<<j<<"\n";++surviving;}
        }
    }
    std::cerr<<"Independent primes "<<primes<<", unresolved "<<surviving<<"\n";
}
