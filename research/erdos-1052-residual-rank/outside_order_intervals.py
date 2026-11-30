"""Independent census using exact abundancy intervals and prime-power choices."""
import argparse
from math import gcd, prod

from outside_order_census import can_supply_binary, factor, prime_count_bound, seed_factors_at, v2


def check_exponent(a, pool):
    seed = (1 << a) + 1
    if not can_supply_binary(a,pool):
        return [], 0
    sf = seed_factors_at(a)
    allowed = sorted(set(sf) | pool)
    if sum(v2(p+1) for p in allowed) < a+1:
        return [], 0
    # Each row keeps the first power still available for this prime.
    initial = [(p, p**max(1, sf.count(p)), p in sf) for p in allowed]
    answers = []
    stack = [(1 << (a+1), seed, 1, a+1, initial)]
    nodes = 0
    while stack:
        top, bottom, odd, debit, rows = stack.pop()
        nodes += 1
        if top == bottom:
            if debit == 0 and not any(required for _, _, required in rows):
                answers.append((1 << a)*odd)
            continue
        if top < bottom or not rows or debit <= 0:
            continue
        if sum(v2(p+1) for p, _, _ in rows) < debit or sum(z for _, _, z in rows) > debit:
            continue
        limit = (top-1)//(top-bottom)
        candidates = []
        unexplained = bottom
        for p,x,required in rows:
            # The reduced denominator must divide the remaining odd part.
            # Its p-part is a lower bound on the component at p.
            compulsory = 1
            while unexplained % p == 0:
                unexplained //= p
                compulsory *= p
            required = required or compulsory > 1
            x = max(x, compulsory)
            while x < limit:
                x *= p
            candidates.append((p,x,required))
        if unexplained != 1:
            continue
        # Componentwise maxima at the current lower exponents.
        if prod(x+1 for _,x,_ in candidates)*bottom < top*prod(x for _,x,_ in candidates):
            continue
        i = min(range(len(candidates)), key=lambda j:candidates[j][1])
        p,x,required = candidates[i]
        deferred = candidates.copy()
        deferred[i] = (p,p*x,required)
        stack.append((top,bottom,odd,debit,deferred))
        # Take this power exactly. The other branch covers every larger power
        # and omission of this prime.
        r,s = top*x,bottom*(x+1)
        g = gcd(r,s)
        stack.append((r//g,s//g,odd*x,debit-v2(x+1),candidates[:i]+candidates[i+1:]))
    return sorted(answers), nodes


def independent(X):
    pool = {p for d in range(1,X+1) for p in factor((1 << d)-1)}
    D = sum(v2(p+1) for p in pool)
    # With the splitting threshold 16, every large prime costs at least
    # four bits and at most sixteen distinct primes lie below the threshold.
    cap = 2*D + 63
    result = []
    nodes = 0
    for a in range(1,cap+1):
        if a+1 > D+2*prime_count_bound(a):
            continue
        found,count = check_exponent(a,pool)
        result.extend(found)
        nodes += count
    assert len(result) == len(set(result))
    return X,nodes,sorted(result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", type=int, nargs="+")
    for x in parser.parse_args().cutoffs:
        print(independent(x),flush=True)
