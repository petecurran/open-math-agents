"""Reconstruct the complete downward tree at each simple root under a fixed core."""
from math import prod
from nine_seed_sieve import least_factors
from ternary_supplier_checks import factor


def catalogue(limit, core, spf):
    core_factors = set(factor(core)) if core > 1 else set()
    trees = {}
    free = set()
    for p in range(3, limit+1, 2):
        if spf[p] != p or p in core_factors:
            continue
        rest = p+1
        shift = (rest & -rest).bit_length()-1
        rest >>= shift
        spend = 1
        children = []
        while rest > 1:
            q = spf[rest]
            rest //= q
            if q in core_factors:
                spend *= q
            elif q not in trees or rest % q == 0:
                break
            else:
                children.append(q)
        else:
            labels = {p}
            total = spend
            for q in children:
                old, part = trees[q]
                if not labels.isdisjoint(old):
                    break
                labels.update(old)
                total *= part
            else:
                if core % total:
                    continue
                assert (1 << shift)*spend*prod(children) == p+1
                # Independent global valuation and product calculation on this tree.
                increments = prod(q+1 for q in labels)
                odd = increments >> ((increments & -increments).bit_length()-1)
                assert odd*p == total*prod(labels)
                trees[p] = (labels,total)
                if total == 1 and 3 not in labels:
                    free.add(p)
    return trees, free


def run():
    limit = 1000000
    spf = least_factors(limit+1)
    for c in (1,9,625,2187,177147,264627):
        trees, free = catalogue(limit,c,spf)
        print('core', c, 'admissible simple roots through', limit, len(trees),
              'spending no core and avoiding 3', len(free), flush=True)
        for n in (6,60,90,87360,146361946186458562560000):
            fs = factor(n)
            if prod(p**e for p,e in fs.items() if p != 2 and e >= 2) != c:
                continue
            simple = {p for p,e in fs.items() if p != 2 and e == 1}
            generated = {q for p in simple for q in simple if (p+1)%q == 0}
            roots = simple-generated
            assert all(r <= limit for r in roots)
            assert set().union(*(trees[r][0] for r in roots)) == simple
            assert sum(len(trees[r][0]) for r in roots) == len(simple)
            assert c % prod(trees[r][1] for r in roots) == 0
    assert 19**4 < 2*16**4
    print('Reconstructed the actual simple forests in all five known examples.', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    run()
