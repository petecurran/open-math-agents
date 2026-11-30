"""Enumerate a necessary largest-prime condition at two missing powers of 3."""
from argparse import ArgumentParser
from math import isqrt

from nine_seed_sieve import least_factors
from ternary_supplier_checks import factor


def shift_limit(rmax, d):
    # (i+1)(j+1) > 2*rmax gives two congruent powers in the rectangle.
    bits = max(5, d).bit_length()
    j = max(1, isqrt(2*rmax//bits))
    i = 2*rmax//(j+1)
    assert (i+1)*(j+1) > 2*rmax
    return i + j*bits + 1


def shifts(d, stop, primes):
    keep = bytearray([1])*(stop+1)
    for p in primes:
        if d%p == 0:
            continue
        pos = 3
        residue = (8*d) % p
        first = residue
        bad = []
        while True:
            if residue == 5%p or residue == 4%p:
                bad.append(pos)
            residue = 2*residue%p
            pos += 1
            if residue == first:
                break
        order = pos-3
        for e in bad:
            # At these shifts both candidates exceed every sieving prime.
            while e < 14:
                e += order
            if e <= stop:
                keep[e:stop+1:order] = bytes((stop-e)//order+1)
    return [s for s in range(3, stop+1) if keep[s]]


def prime_indices(q, bound, spf):
    # All r <= bound with 2^r = -1 mod q, found by r = bj+i.
    width = isqrt(bound)+1
    table = {}
    value = q-1
    for i in range(width):
        table.setdefault(value, []).append(i)
        value = (value + (q if value%2 else 0))//2
    out = set()
    giant = 1
    for j in range(bound//width+1):
        for i in table.get(giant, ()):
            r = j*width+i
            if 3 < r <= bound and spf[r] == r:
                assert pow(2, r, q) == q-1
                out.add(r)
        giant = (giant << width) % q
    return out


def run(bound):
    assert bound >= 100
    spf = least_factors(max(2000, bound))
    primes = [p for p in range(3, 2000, 2) if spf[p] == p]
    result = {}
    for h in (1, 2, 3, 5, 7, 9, 13):
        d = 3**h
        hits = []
        stop = shift_limit(bound, d)
        selected = shifts(d, stop, primes)
        for s in selected:
            q = (d << s) - 5
            x = (q+1)//4
            if any((n != p and n % p == 0) for n in (q, x) for p in primes):
                continue
            indices = prime_indices(q, bound, spf)
            # Fermat's test discards only proven composites.
            if indices and pow(2, x-1, x) == 1:
                hits.extend((r, s) for r in indices)
        print('h', h, 'shift bound', stop, 'after residue sieve', len(selected),
              'prime-index candidates', sorted(hits), flush=True)
        result[h] = set(r for r, s in hits)
    return result


def small_crosscheck():
    spf = least_factors(2000)
    for q in range(7, 800, 2):
        assert prime_indices(q, 400, spf) == {
            r for r in range(4, 401) if spf[r] == r and pow(2, r, q) == q-1}
    primes = [p for p in range(3, 2000, 2) if spf[p] == p]
    for h in (1, 2, 3, 5, 7, 9, 13):
        d = 3**h
        selected = set(shifts(d, 260, primes))
        for s in range(3, 261):
            q = (d << s)-5
            x = (q+1)//4
            if s not in selected:
                assert any(n != p and n%p == 0 for n in (q,x) for p in primes)
    print('Cross-checked bounded orders and every discarded shift through 260.', flush=True)


def close_small_smooth_case(result):
    assert result == {1: {7}, 2: {47}, 3: set(), 5: set(), 7: set(), 9: set(), 13: set()}
    # The previously verified class-2 theorem permits only 5 to the first power.
    assert 47 % 3 == 2
    assert factor(2**27+1) == {3: 4, 19: 1, 87211: 1}
    assert (87211+1)//4 == 21803 and factor(21803) == {21803: 1}
    assert (21803+1)//4 == 5451 and factor(5451) == {3: 1, 23: 1, 79: 1}
    p = 4363953127297
    assert factor(2**49+1) == {3: 1, 43: 1, p: 1}
    assert factor((p+1)//2) == {19: 2, 73: 1, 829: 1, 99877: 1}
    assert 3**2 * 5 * 7 == 315 < 3*10**32
    print('Closed all exponents supported on primes through one million.', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int, nargs='?', default=1000000)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    small_crosscheck()
    result = run(args.bound)
    print('Largest-prime candidates across all six missing sets:',
          sorted({3,5}.union(*result.values())), flush=True)
    if args.bound == 1000000:
        close_small_smooth_case(result)
