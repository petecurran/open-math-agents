"""Exact finite outside-prime bounds and checks of the successor-payment argument."""
from bisect import bisect_left
from collections import Counter
from itertools import accumulate
from math import prod

from semismooth_successors import odd_primes, v2


KNOWN = ((1,{3:1}), (2,{3:1,5:1}), (1,{3:2,5:1}),
         (6,{3:1,5:1,7:1,13:1}),
         (18,{3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}))


def finite_bound(a, primes, budgets):
    # Every unknown seed prime is above 2^k, costs k bits, and weighs at
    # most one if a is even and two in all cases.
    cap = 1 if a % 2 == 0 else 2
    known = 0
    spent = 1
    seed_bound = a+1
    j = 0
    for k in range(2, 17):
        while primes[j] <= 1 << k:
            p = primes[j]
            if pow(2,a,p) == p-1:
                known += v2(p+1)
                spent *= p
            j += 1
        # 2^a+1 < 2^(a+1), and spent >= 2^floor(log_2(spent)).
        bits = a - (spent.bit_length()-1)
        seed_bound = min(seed_bound, known + cap*(bits//k))
    need = max(0, a+1-seed_bound)
    if not need:
        return need, 1
    index = bisect_left(budgets,need)
    assert index < len(primes)
    return need,primes[index]


def verify_examples():
    for a, factors in KNOWN:
        seed = (1 << a)+1
        n = (1 << a)*prod(p**e for p,e in factors.items())
        assert seed*prod(p**e+1 for p,e in factors.items()) == 2*n
        for y in (5,13,40,101):
            charged = Counter()
            for p,e in factors.items():
                low = 1 << v2(e)
                assert (p**e+1) % (p**low+1) == 0
                options = [q for q in odd_primes(y) if pow(p,low,q)==q-1]
                if options:
                    charged[min(options)] += 1
            assert all(k <= factors.get(q,0) for q,k in charged.items())
    for t in range(5):
        h = 1 << t
        for q in odd_primes(400):
            roots = sum(pow(r,h,q)==q-1 for r in range(1,q))
            assert roots == (h if q%(2*h)==1 else 0)
    print("Checked successor payments on the five known numbers and root counts through 400.")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Enable assertions.")
    verify_examples()
    primes = odd_primes(10000000)
    budgets = list(accumulate(v2(p+1) for p in primes))
    for a in (100,1000,10000,100000,1000000):
        need, bound = finite_bound(a,primes,budgets)
        print("a",a,"minimum outside weight",need,"largest outside prime at least",bound)
