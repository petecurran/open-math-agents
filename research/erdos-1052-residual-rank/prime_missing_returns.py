"""Trace all prime self-returns below the uniform 75-bit missing-value bound."""
from missing_three_graph import possible_prime, root_floor
from missing_factor_paths import predecessor, relaxed_base


def candidates(exponent, bits):
    if exponent == 2:
        for shift in range(2, bits+1):
            yield (1 << shift)-1, shift
        return
    degree = exponent-1
    for shift in range(1, degree*bits+1):
        power = 1 << shift
        p = root_floor(power, degree)
        if p < 5 or p >= 1 << bits or p % 2 == 0:
            continue
        if (p-1)*power < p**exponent < p*power:
            yield p, shift


def returns(exponent, bits):
    for p, shift in candidates(exponent, bits):
        if p == 3 or not possible_prime(p):
            continue
        path = [p**exponent]
        seen = {p, 3}
        while True:
            x = predecessor(path[0])
            if x == p:
                yield p, exponent, shift, tuple(path)
                break
            if x < p or any(x % l == 0 for l in seen):
                break
            base = relaxed_base(x)
            if not base:
                break
            seen.add(base)
            path.insert(0, x)


if __name__ == '__main__':
    for exponent in (2, 4, 8, 16, 32, 64):
        values = list(returns(exponent, 75))
        expected = {2: [(7, 2, 3, (13, 25, 49))],
                    4: [(5, 4, 7, (79, 157, 313, 625))]}.get(exponent, [])
        assert values == expected
        print(exponent, values, flush=True)
