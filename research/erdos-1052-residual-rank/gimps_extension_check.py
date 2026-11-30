"""Check the large lower exponents using the verified GIMPS table of 30 November 2026."""

from math import isqrt

from odd_multiple_leaves import cannot_extend


# The first 51 Mersenne prime exponents, verified complete in this range.
# https://www.mersenne.org/primes/ and https://www.mersenne.org/report_milestones/
EXPONENTS = (
    2,3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217,
    4253,4423,9689,9941,11213,19937,21701,23209,44497,86243,110503,
    132049,216091,756839,859433,1257787,1398269,2976221,3021377,
    6972593,13466917,20996011,24036583,25964951,30402457,32582657,
    37156667,42643801,43112609,57885161,74207281,77232917,82589933,
)
VERIFIED_BELOW = 84000000


def first_broken_link(a, primes):
    for j in range(1,31):
        for q in primes:
            if (1+pow(2,j+1,q)*(pow(2,a,q)-1)) % q == 0:
                return j,q
    raise ValueError(f"No certificate at exponent {a}")


def run():
    if not __debug__:
        raise ValueError("Enable assertions.")
    assert len(EXPONENTS) == 51 and tuple(sorted(set(EXPONENTS))) == EXPONENTS
    assert [a for a in range(2,3001) if not cannot_extend(a)] == [2,4]
    primes = [p for p in range(3,10000,2) if all(p%d for d in range(2,isqrt(p)+1))]
    rows = []
    for index,t in enumerate(EXPONENTS):
        a = t-1
        if a <= 3000:
            continue
        j,q = first_broken_link(a,primes)
        next_possible = EXPONENTS[index+1] if index+1 < len(EXPONENTS) else VERIFIED_BELOW
        assert next_possible >= a+j+4 and a >= j+2 and q.bit_length() < a
        rows.append((a,j,q))
    assert len(rows) == 34
    print("Large candidates and witnesses (lower exponent, broken link, divisor)")
    print(rows)
    print("Largest link needed:",max(j for a,j,q in rows))
    print("Lower exponents below",VERIFIED_BELOW,"surviving the forest test:",[2,4])


if __name__ == "__main__":
    run()
