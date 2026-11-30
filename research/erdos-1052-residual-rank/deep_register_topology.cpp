// Emit the three-root forest at a specified height, with restricted bases.
#include <gmpxx.h>
#include <iostream>
#include <set>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    if (argc<3) return 2;
    int h=std::stoi(argv[1]);
    mpz_class d(argv[2]);
    if (h<2 || h>1000 || d<5 || mpz_even_p(d.get_mpz_t())) return 2;
    mpz_class limit=mpz_class(1)<<h;
    std::set<mpz_class> banned;
    for(int i=3;i<argc;++i) banned.emplace(argv[i]);
    std::vector<mpz_class> pending{1,3,d};
    while(!pending.empty()) {
        auto x=std::move(pending.back());
        pending.pop_back();
        const bool multiple3=mpz_divisible_ui_p(x.get_mpz_t(),3);
        for(mpz_class q=2*x-1;q<limit;q=2*q+1) {
            auto rem=mpz_fdiv_ui(q.get_mpz_t(),3);
            if(q<=3 || q==d || !rem || (rem==2 && !multiple3)) continue;
            mpz_class p=q;
            if(mpz_perfect_power_p(q.get_mpz_t())) {
                for(int e=mpz_sizeinbase(q.get_mpz_t(),2);e>=2;--e)
                    if(mpz_root(p.get_mpz_t(),q.get_mpz_t(),e)) break;
            }
            if(banned.count(p) || !mpz_probab_prime_p(p.get_mpz_t(),17)) continue;
            std::cout<<q<<' '<<p<<' '<<x<<'\n';
            if(!mpz_divisible_p(d.get_mpz_t(),p.get_mpz_t())) pending.push_back(q);
        }
    }
}
