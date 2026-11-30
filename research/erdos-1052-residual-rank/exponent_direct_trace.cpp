// Independent last-stage check: repeatedly divide the actual residues by the
// dyadic part of one plus the current component rather than tracking offsets.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using W=__uint128_t;
using U=uint64_t;
struct Row {
    unsigned p,mod;
    std::array<unsigned,128> div2{};
    std::vector<unsigned> cycle;
};
struct Tracer {
    std::array<std::array<W,256>,8> bytes{};
    std::vector<Row> rows;
    Tracer() {
        W step=3;
        for(auto &table:bytes) {
            table[0]=1;
            for(int j=1;j<256;++j)table[j]=table[j-1]*step;
            step=table[255]*step;
        }
        for(unsigned p=3;p<=193;p+=2) {
            bool isprime=true;
            for(unsigned t=3;t*t<=p;t+=2)if(p%t==0){isprime=false;break;}
            if(!isprime)continue;
            Row row{p,p*p,{},{}};
            if(p!=3) {
                unsigned v=1;
                do {row.cycle.push_back(v);v=3*v%row.mod;} while(v!=1);
            }
            row.div2[0]=1;
            for(unsigned j=1;j<128;++j) {
                unsigned v=row.div2[j-1];
                row.div2[j]=(v+(v%2)*row.mod)/2;
            }
            rows.push_back(std::move(row));
        }
    }
    bool excludes(U b) const {
        if(b<=1000000)throw std::runtime_error("outside large-exponent range");
        W low=1; U n=b;
        for(auto &table:bytes){low*=table[n%256];n/=256;}
        std::array<unsigned,64> states{};
        if(rows.size()>states.size())throw std::runtime_error("residue table too large");
        for(size_t i=0;i<rows.size();++i) {
            const auto& r=rows[i];
            states[i]=r.p==3?0:r.cycle[b%r.cycle.size()];
        }
        unsigned available=128;
        while(available>0) {
            ++low;
            if(!low)return false;
            U lower=static_cast<U>(low);
            unsigned j=lower?__builtin_ctzll(lower):64+__builtin_ctzll(static_cast<U>(low>>64));
            if(!j)throw std::runtime_error("expected even shifted component");
            if(j>=available)return false;
            low>>=j; available-=j;
            for(size_t i=0;i<rows.size();++i) {
                const auto& r=rows[i];
                unsigned v=(static_cast<U>(states[i]+1)*r.div2[j])%r.mod;
                if(v%r.p==0 && (r.p==3||v!=0))return true;
                states[i]=v;
            }
        }
        return false;
    }
};
int main(int argc,char **argv) {
    if(argc!=3)return 2;
    std::ifstream in(argv[1]);std::ofstream missed(argv[2]);
    if(!in||!missed)throw std::runtime_error("cannot open stream");
    Tracer tester;
    U b,total=0,checked=0,left=0;
    while(in>>b) {
        ++total;
        if(b>1000000) {
            ++checked;
            if(!tester.excludes(b)){missed<<b<<'\n';++left;}
        }
    }
    if(!in.eof())throw std::runtime_error("bad input");
    missed.close();if(!missed)throw std::runtime_error("bad output");
    std::cout<<"records="<<total<<" independent_traces="<<checked<<" remaining="<<left<<'\n';
    return left?1:0;
}
