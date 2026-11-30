"""Exhaust the CRT alternatives forced by a long initial run of single shifts."""
from math import isqrt


LIMIT = 2**71
LENGTH = 178


def primitive_primes():
    rows = {}
    for ell in range(3, LENGTH+2, 2):
        if any(ell%d == 0 for d in range(2, isqrt(ell)+1)):
            continue
        if len({pow(2, i, ell) for i in range(ell-1)}) != ell-1:
            continue
        dyadic = (ell-1) & (1-ell)
        if dyadic <= 4:
            rows[ell] = {r for r in range(ell) if pow(r, dyadic, ell) == 1}
    return rows


def survivors(rows, exception):
    # Begin with the odd sublattice. Before the combined modulus reaches
    # LIMIT, lift all least nonnegative representatives. Later rows only filter.
    modulus = 2
    values = [1]
    for ell in sorted(rows, key=lambda q: (len(rows[q]), -q)):
        if ell == exception:
            continue
        if modulus >= LIMIT:
            values = [v for v in values if v % ell in rows[ell]]
            continue
        inverse = pow(modulus, -1, ell)
        lifted = []
        for v in values:
            for r in rows[ell]:
                new = v + ((r-v)*inverse % ell)*modulus
                if new < LIMIT:
                    lifted.append(new)
        values = lifted
        modulus *= ell
    assert modulus >= LIMIT
    return sorted(values)


def replay():
    rows = primitive_primes()
    choices = [0, *(q for q in rows if 2*(q-1) > LENGTH)]
    for exc in choices:
        assert survivors(rows, exc) == [1], exc
    assert 3**(2**10) > 2**(2*LENGTH+3)
    print('At length', LENGTH, len(rows), 'auxiliary primes and', len(choices),
          'exception choices leave no odd base from 3 through 2^71-1.')
    # Directly test the general shift inequalities on exact small powers.
    count = 0
    for e in range(2, 8):
        for u in range(2, 90):
            x = u**e
            for h in range(e, x.bit_length()+1, e):
                scale = 1 << h
                y = (x+scale-1)//scale
                if y <= 1:
                    continue
                v = next((v for v in range(2,u) if v**e == y), None)
                if v is not None and x%scale:
                    assert v**(e-1) < 1 << (h//e) and u >= y
                    count += 1
    assert count > 0
    print('Checked', count, 'strict ceiling shifts between powers of the same degree.')


if __name__ == '__main__':
    assert __debug__
    replay()
