// Independent cover: enumerate binary suffixes of -3^B, then invert the
// power of nine by a bytewise 2-adic discrete logarithm at each viable leaf.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Word=uint64_t;
constexpr int cutoff=10;
constexpr int list[]={5,7,11,13,17,31,41,61,73,97};
Word wrapped(Word a,Word n) {
    Word value=1;
    for(;n;n/=2) { if(n%2)value*=a; a*=a; }
    return value;
}
Word inverse(Word odd) {
    Word x=1;
    for(int i=0;i<6;++i)x*=2-odd*x;
    if(x*odd!=1)throw std::runtime_error("bad modular inverse");
    return x;
}
struct Digit {
    int shift,width;
    std::array<int,256> digit{};
    std::array<Word,256> undo{};
};

struct Cover {
    int bits, depth, residue_class=0;
    Word mask,inv_three=inverse(3), seen_leaves=0, retained=0;
    std::vector<Digit> decoder;
    std::array<unsigned,10> residues{};
    std::ofstream out;
    Cover(int n,const char *path):bits(n),depth(n+3),mask((Word{1}<<depth)-1),out(path) {
        if(!out || n<7 || n>59) throw std::runtime_error("invalid range");
        for(int i=0;i<bits;i+=8) {
            Digit table; table.shift=i; table.width=std::min(8,bits-i); table.digit.fill(-1);
            Word step=wrapped(9,Word{1}<<i), forward=1, back=1, reverse=inverse(step);
            unsigned range=1u<<table.width;
            for(unsigned d=0;d<range;++d) {
                unsigned key=((forward-1)>>(3+i))&(range-1);
                if(table.digit[key]!=-1)throw std::runtime_error("nonpermutation");
                table.digit[key]=d;table.undo[d]=back;
                forward*=step;back*=reverse;
            }
            decoder.push_back(table);
        }
    }
    Word exponent(Word c) const {
        Word v=(0-c)*inv_three,k=0;
        for(const Digit& t:decoder) {
            unsigned key=((v-1)>>(t.shift+3))&((1u<<t.width)-1);
            unsigned d=t.digit[key];
            k+=static_cast<Word>(d)<<t.shift;
            v*=t.undo[d];
        }
        if((v&mask)!=1)throw std::runtime_error("invalid recovered exponent");
        return 2*k+1;
    }
    bool event(Word offset,unsigned &used) const {
        if(offset%3==0)return false;
        unsigned fresh=0;
        for(int i=0;i<10;++i) {
            unsigned p=list[i];
            Word sum=offset+residues[i]; // offset < 2^62, residues < p^2
            if(sum%p)continue;
            if(fresh || (used&(1u<<i)))return false;
            if((p==5||p==11) && sum%(p*p)) return false;
            fresh=1u<<i;
        }
        used|=fresh;
        return true;
    }
    void suffixes(int i,Word c,unsigned used) {
        if(i==depth) {
            ++seen_leaves;
            auto b=exponent(c);
            if(b%15==static_cast<unsigned>(residue_class)){out<<b<<'\n';++retained;}
            return;
        }
        suffixes(i+1,c,used);
        if(event(c,used))suffixes(i+1,c+(Word{1}<<i),used);
    }
    void run() {
        // Fixed bits through bit 9 of -3^B and odd periods determine the
        // modular numerator tests even when the upper exponent bits vary.
        constexpr int period=15*(1<<(cutoff-2));
        for(int b=1;b<period;b+=2) {
            if(std::gcd(b,15)!=1)continue;
            residue_class=b%15;
            for(int i=0;i<10;++i) {
                unsigned p=list[i], mod=(p==5||p==11)?p*p:p;
                unsigned power=1;
                for(int e=0;e<period;++e) {
                    if(e==b)residues[i]=power;
                    power=3*power%mod;
                }
                if(power!=1)throw std::runtime_error("bad period");
            }
            Word pattern=(0-wrapped(3,b))% (1u<<cutoff);
            Word c=1;unsigned used=0;bool good=true;
            for(int i=1;i<cutoff;++i)if((pattern>>i)&1) {
                if(!event(c,used)){good=false;break;}
                c+=Word{1}<<i;
            }
            if(good)suffixes(cutoff,c,used);
        }
        out.close();if(!out)throw std::runtime_error("writing candidate file failed");
        std::cout<<"offset cover bits="<<bits<<" admissible_leaves="<<seen_leaves
                 <<" candidate_exponents="<<retained<<'\n';
    }
};
int main(int argc,char**argv) {
    if(argc!=3)return 2;
    int bits=std::stoi(argv[1]); if(bits<7||bits>59)return 2;
    Cover cover(bits,argv[2]);cover.run();
}
