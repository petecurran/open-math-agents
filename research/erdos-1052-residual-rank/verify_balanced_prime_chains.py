"""Check the uniform prime-chain bound for balanced choices of 128 and 2048."""
from math import isqrt, prod

PRIMES = (7, 11, 13, 17, 19, 23, 29, 31, 37, 61, 127)
JUMPS = (7, 11)


def balanced(word):
    prefix = [0]
    for bit in word:
        prefix.append(prefix[-1] + bit)
    for width in range(1, len(word)):
        counts = [b-a for a, b in zip(prefix, prefix[width:])]
        if max(counts)-min(counts)>1:
            return False
    return True


def admissible_starts(word, primes):
    """The j-th forbidden starting residue is the partial sum of 2^(-H_i)."""
    result = []
    for p in primes:
        step = [pow(2, -h, p) for h in JUMPS]
        forbidden = {0}
        scale, offset = 1, 0
        for bit in word:
            scale = scale * step[bit] % p
            offset = (offset + scale) % p
            forbidden.add(offset)
        result.append(set(range(p))-forbidden)
    return result


def check_balanced():
    layer = [()]
    counts = []
    while layer:
        counts.append(len(layer))
        longest = layer
        layer = []
        for word in longest:
            for h in (0, 1):
                candidate = word+(h,)
                if balanced(candidate) and all(admissible_starts(candidate, PRIMES)):
                    layer.append(candidate)
    assert len(longest)==2 and all(len(w)==133 for w in longest)
    assert sum(counts)==3684
    pmax=max(PRIMES)
    small=[x for x in range(2,pmax+1) if all(x % d for d in range(2,isqrt(x)+1))]
    for tail in longest:
        allowed=admissible_starts(tail,PRIMES)
        assert all(allowed)
        # CRT gives a residue that survives all 133 edges.
        modulus=prod(PRIMES)
        start=sum(min(rs)*(modulus//p)*pow(modulus//p,-1,p)
                  for p,rs in zip(PRIMES,allowed))%modulus
        x=start
        for h in tail:
            assert all(x%p for p in PRIMES)
            x=((1<<JUMPS[h])*x-1)%modulus
        assert all(x%p for p in PRIMES)
        # The second term always exceeds 127, so the only additional
        # possibility for a 134-edge prime chain starts with a small prime.
        for h in (0,1):
            if balanced((h,)+tail):
                for q in small:
                    x=(1<<JUMPS[h])*q-1
                    assert any(x%p not in rs for p,rs in zip(PRIMES,allowed))
    print('Balanced unit paths:', sum(counts), 'admissible words including the empty word.')
    print('Maximum length 133. Two modular words attain it. Small prime starts checked.')


def substitution_factors(rules, pairs, length):
    """Every length-k factor fits in the images of two consecutive letters."""
    blocks=[(0,),(1,)]
    while min(map(len,blocks))<length:
        blocks=[sum((blocks[i] for i in rule),()) for rule in rules]
    factors=set()
    for a,b in pairs:
        joined=blocks[a]+blocks[b]
        factors.update(joined[i:i+length] for i in range(len(joined)-length+1))
    return factors


def check_substitutions():
    for name,rules,pairs,expected in (
        ('Fibonacci', ((0,1),(0,)), ((0,0),(0,1),(1,0)),11),
        ('Thue–Morse', ((0,1),(1,0)), ((0,0),(0,1),(1,0),(1,1)),24),
    ):
        # Begin with the single first letter and close the internal and
        # boundary bigrams under substitution until no new pair is produced.
        actual=set(zip(rules[0],rules[0][1:]))
        while True:
            extended=actual | {(rules[a][-1],rules[b][0]) for a,b in actual}
            extended.update(pair for rule in rules for pair in zip(rule,rule[1:]))
            if actual==extended:
                break
            actual=extended
        assert actual==set(pairs)
        for length in range(1,expected+1):
            factors=substitution_factors(rules,pairs,length)
            if not any(admissible_starts(w,(7,))[0] for w in factors):
                assert length==expected
                print(name,'first universally blocked length modulo 7:', length)
                break
        else:
            raise AssertionError(f'No obstruction at the expected length for {name}')


if __name__=='__main__':
    check_balanced()
    check_substitutions()
