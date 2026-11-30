// An exact positive-vector bound for binary words with prime-power checkpoints.
// The states are the units modulo 3*5*7*11*13*17*19*23 in two CRT coordinates.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

using Weight = std::uint64_t;
struct Edge { int one, zero; };

std::vector<Edge> unit_edges(int modulus) {
    std::vector<int> index(modulus, -1), units;
    for (int i=1; i<modulus; ++i) {
        if (std::gcd(i,modulus)==1) {
            index[i]=static_cast<int>(units.size());
            units.push_back(i);
        }
    }
    std::vector<Edge> edges;
    for (int u: units)
        edges.push_back({index[(2*u)%modulus], index[(2*u-1)%modulus]});
    return edges;
}

int main() {
    const auto big = unit_edges(3*5*7*11*13*17*19);
    const auto small = unit_edges(23);
    const std::size_t stride = small.size(), states = big.size()*stride;
    if (stride!=22 || states!=36495360) throw std::runtime_error("state count");
    std::vector<Weight> weight(states,1), next(states), block_start;
    constexpr int block_length=12;
    __uint128_t lhs=1, rhs=1;
    for (int j=0; j<block_length; ++j) { lhs*=16; rhs*=19; }
    Weight maximum = 1;
    for (int step=1; step<=220; ++step) {
        if (step%block_length==1) block_start=weight;
        const bool check=(step%block_length==0);
        if (maximum > std::numeric_limits<Weight>::max()/2)
            throw std::overflow_error("path count");
        Weight new_maximum=0;
        bool certified=true;
        for (std::size_t i=0; i<big.size(); ++i) {
            const auto &e=big[i];
            const Weight* one=weight.data()+stride*e.one;
            const Weight* zero=e.zero<0 ? nullptr : weight.data()+stride*e.zero;
            for (std::size_t j=0; j<stride; ++j) {
                const auto &f=small[j];
                Weight value=one[f.one];
                if (zero && f.zero>=0) value+=zero[f.zero];
                const std::size_t k=i*stride+j;
                next[k]=value;
                new_maximum=std::max(new_maximum,value);
                if (check && lhs*value > rhs*block_start[k]) certified=false;
            }
        }
        if (check && certified) {
            std::cout<<"verified 16^12*A^12*w <= 19^12*w on "<<states
                     <<" unit states; w=A^"<<step-block_length<<"*1; max(w)="
                     <<*std::max_element(block_start.begin(),block_start.end())
                     <<" max(A^12*w)="<<new_maximum<<'\n';
            return 0;
        }
        if (step%10==0) std::cout<<"checked power "<<step<<" maximum "<<new_maximum<<std::endl;
        weight.swap(next);
        maximum=new_maximum;
    }
    return 1;
}
