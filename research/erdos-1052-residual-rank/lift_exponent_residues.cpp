// Enumerate the odd 3-exponents that survive a finite forced-predecessor test.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

using U=uint64_t;
constexpr int base_bits=7, odd_period=15;
constexpr std::array<int,10> primes={5,7,11,13,17,31,41,61,73,97};
constexpr U modulus=7707382762354275ULL; // 3*25*7*121*13*17*31*41*61*73*97

U power(U a,U n,U m) {
    U r=1;
    while(n) {
        if(n&1) r=static_cast<__uint128_t>(r)*a%m;
        a=static_cast<__uint128_t>(a)*a%m;
        n/=2;
    }
    return r;
}
U wrapped_power(U a,U n) {
    U r=1;
    while(n) {if(n&1)r*=a; a*=a; n/=2;}
    return r;
}
U half(U r) {return (r+(r%2)*modulus)/2;}

struct Search {
    int bits, odd_class=0;
    std::array<U,62> lift{};
    std::ofstream output;
    U visits=0, retained=0;

    Search(int n,const char *path):bits(n),output(path) {
        if(!output || bits<base_bits || bits>59)throw std::runtime_error("invalid search");
        lift[0]=9;
        for(size_t i=1;i<lift.size();++i)lift[i]=lift[i-1]*lift[i-1];
        U product=3;
        for(auto p:primes) {
            U m=(p==5||p==11)?p*p:p;
            product*=m;
            if(power(3,odd_period*(U{1}<<(base_bits+1)),m)!=1)
                throw std::runtime_error("invalid residue period");
        }
        if(product!=modulus)throw std::runtime_error("invalid modulus");
    }
    // Check a full component known to exceed all possible missing values.
    bool checkpoint(U value,unsigned &seen) const {
        if(value%3==0)return false;
        unsigned current=0;
        for(size_t i=0;i<primes.size();++i) {
            const U p=primes[i];
            if(value%p==0) {
                const unsigned bit=1u<<i;
                if(current || (seen&bit) || ((p==5||p==11) && value%(p*p)!=0))return false;
                current=bit;
            }
        }
        seen|=current;
        return true;
    }
    void node(int s,U k,U q,U r,unsigned seen) {
        ++visits;
        if(s==bits) {
            U b=2*k+1;
            if(b%odd_period==static_cast<U>(odd_class)) {
                output<<b<<'\n'; ++retained;
            }
            return;
        }
        // The two lifts of k toggle bit s+3 of 3*9^k-1.
        for(int high=0;high<=1;++high) {
            U k2=k+(static_cast<U>(high)<<s);
            U q2=high?q*lift[s]:q;
            U bit=((q2-1)>>(s+3))&1;
            auto new_seen=seen;
            if(!bit && !checkpoint(r+1,new_seen))continue;
            U diff=(r+modulus-bit)%modulus;
            node(s+1,k2,q2,half(diff),new_seen);
        }
    }
    void run() {
        const int width=1<<(base_bits+1);
        for(int b=1;b<odd_period*width;b+=2) {
            if(std::gcd(b,odd_period)!=1)continue;
            odd_class=b%odd_period;
            U k=((b-1)/2)% (width/2);
            U q=3*wrapped_power(9,k);
            U residue=(power(3,b,modulus)+modulus-3)%modulus;
            U r=half(half(residue)); // floor((3^B-1)/4)
            unsigned seen=0;
            if(!checkpoint(r+1,seen))continue;
            r=half(r); // bit 2 is zero for odd B
            bool valid=true;
            for(int i=0;i<base_bits;++i) {
                U bit=((q-1)>>(3+i))&1;
                if(!bit && !checkpoint(r+1,seen)) {valid=false;break;}
                r=half((r+modulus-bit)%modulus);
            }
            if(valid)node(base_bits,k,q,r,seen);
        }
        output.close();
        if(!output)throw std::runtime_error("failed to write candidates");
        std::cout<<"bits="<<bits<<" upper_exclusive="<<(U{1}<<(bits+1))
                 <<" lifted_nodes="<<visits<<" candidates="<<retained<<'\n';
    }
};

int main(int argc,char**argv) {
    if(argc!=3)return 2;
    Search search(std::stoi(argv[1]),argv[2]);search.run();
}
