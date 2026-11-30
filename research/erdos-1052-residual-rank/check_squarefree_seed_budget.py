"""Check the cyclotomic parity count and the two valuation allocations separately."""
from collections import Counter
from functools import cache
from math import prod

from check_odd_seed_layers import order
from ternary_supplier_checks import factor, val


@cache
def factors(n):
    return factor(n) if n > 1 else {}


def divisors(n):
    values = [1]
    for p, e in factors(n).items():
        values = [d*p**i for d in values for i in range(e+1)]
    return sorted(values)


def cyclotomic_count():
    cyclo = {}
    checked = 0
    for a in range(1, 3004, 2):
        ds = divisors(a)
        seed = 2**a + 1
        cyclo[a], rem = divmod(seed, prod(cyclo[d] for d in ds[:-1]))
        assert not rem and cyclo[a] > 1
        squarefree = [d for d in ds if all(e == 1 for e in factors(d).values())]
        assert len(squarefree) == 2**len(factors(a))
        assert all(cyclo[d] % 8 == 3 for d in squarefree)
        assert all(cyclo[d] % 8 == 1 for d in set(ds)-set(squarefree))
        extra = set()
        for r, h in factors(a).items():
            if r % 8 != 3 or seed % r:
                continue
            m = order(r)//2
            for j in range(1, h+1):
                d = m*r**j
                assert d in ds and val(cyclo[d], r) == 1
                if d not in squarefree:
                    assert d not in extra and (cyclo[d]//r) % 8 == 3
                    extra.add(d)
        if a <= 125:
            fs = factors(seed)
            assert all(q % 8 in (1, 3) for q in fs)
            assert sum(e for q, e in fs.items() if q % 8 == 3) >= len(squarefree)+2*len(extra)
            checked += 1
    print('Verified 1502 cyclotomic decompositions and', checked, 'fully factored seeds.')


def allocations():
    count = 0
    for a in range(1, 22, 2):
        seed = factors(2**a + 1)
        for k in range(7):
            components = {q: e + k%3 for q, e in seed.items()}
            for i, q in enumerate((5, 7, 11, 17, 19, 23, 41, 43, 67)):
                components.setdefault(q, (i+k)%5 + 1)
            balance = Counter(seed)
            for q, e in components.items():
                x = q**e + 1
                balance.update(factors(x >> val(x, 2)))
            layer_count = sum(e for q, e in seed.items() if q % 8 == 3)
            direct = sum(e for q, e in seed.items() if q % 24 == 11)
            shifted = sum(1 for q in seed if q % 24 == 19 and components[q] % 2)
            pairs19 = sum(e//2 for q, e in components.items() if q % 24 == 19)
            assert layer_count <= seed[3] + direct + shifted + 2*pairs19
            assert direct + shifted <= sum(e for q, e in balance.items() if q % 3 == 2)
            odd_class2 = sum(1 for q, e in components.items() if q % 3 == 2 and e % 2)
            assert seed[3] + odd_class2 <= balance[3]
            count += 1
    print('Checked both independent valuation allocations on', count, 'component lists.')


def known_solutions():
    for n in (6, 60, 90, 87360, 146361946186458562560000):
        fs = factors(n)
        assert prod(p**e+1 for p,e in fs.items()) == 2*n
        a = fs[2]
        if a % 2:
            eligible = [e for p,e in fs.items() if p != 2 and
                        (p == 3 or p % 3 == 2 or p % 24 == 19)]
            assert 2**len(factors(a)) <= 2*sum(e//2 for e in eligible) + fs[3]%2
    print('Verified the unrounded inequality on the odd-exponent known examples.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    cyclotomic_count()
    allocations()
    known_solutions()
