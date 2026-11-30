"""Check the shifted order obstruction at every eligible base up to a cutoff."""

from argparse import ArgumentParser
from outside_order_census import factor, prime, v2


THREE_WITNESSES = {
    1: 5, 2: 41, 3: 17, 4: 21523361, 5: 926510094425921,
    6: 1716841910146256242328924544641, 7: 257, 8: 12289,
    9: 134382593, 10: 59393, 11: 790529,
}


def witnesses(base, valuation):
    cofactor = (base ** (2 ** valuation) + 1) // 2
    primes = sorted(set(factor(cofactor)))
    assert all((q - 1) % (2 ** (valuation + 1)) == 0 for q in primes)
    # The order divides q-1. Its 2-part is at most two exactly when
    # raising 2 to twice the odd part of q-1 gives one.
    return [q for q in primes if pow(2, 2 * ((q - 1) >> v2(q - 1)), q) != 1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=63)
    args = parser.parse_args()
    checks = 0
    for base in range(1, args.max_base + 1, 2):
        if base % 8 in (3, 5):
            for valuation in range(1, 5):
                found = witnesses(base, valuation)
                assert found, (base, valuation)
                if base == 3:
                    print(base, valuation, found, flush=True)
                checks += 1
    print(f"Verified {checks} base and valuation pairs through base {args.max_base}.")
    assert sorted(THREE_WITNESSES) == list(range(1, 12))
    for valuation, q in THREE_WITNESSES.items():
        assert prime(q)
        assert pow(3, 2 ** valuation, q) == q - 1
        assert pow(2, 2 * ((q - 1) >> v2(q - 1)), q) != 1
    print("Verified prime witnesses at base 3 for every valuation from 1 through 11.")
