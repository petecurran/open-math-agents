"""Independent integer-product check of the base-three classification."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import gcd, isqrt, prod

Q = Fraction
tower_primes = (3,7,19,73,163,487,1459,2593)
free_head = tower_primes[2:]

def weight(z):
    return Q(z+1,z)

def ratio(a):
    return Q(2**(a+1),2**a+1)

@cache
def admissible(p):
    value = 4 % p
    power = 1
    while value != 1 and power < p:
        value = value**3 % p
        power *= 3
    return value == 1

@cache
def prime_power(n):
    if n <= 1:
        return None
    divisor = next((d for d in range(2,isqrt(n)+1) if not n%d),n)
    exponent = 0
    while n%divisor == 0:
        n //= divisor
        exponent += 1
    return (divisor,exponent) if n==1 else None

def independent_tail():
    wheel = prod(tower_primes)
    total = Q(0)
    for j in range(1,13):
        m = 2*3**j
        for n in range(m+1,m*8192,m):
            if gcd(n,wheel) != 1:
                continue
            z = pow(2,m//3,n)
            if not (z*z+z+1)%n:
                total += Q(1,n)
        total += Q(1,8192*(13+m.bit_length()-1))
    bits=(2*3**13).bit_length()-1
    total+= Q(2*(bits+2),2**bits)
    assert total < Q(1,3500)

@cache
def stripped_shift(v):
    # Remove exactly the 2-part and all odd tower prime divisors of one shift.
    value=v+1
    result=1
    d=2
    while d*d<=value:
        while value%d==0:
            value//=d
            if d!=2 and not admissible(d):
                result*=d
        d+=1
    if value>2 and not admissible(value):
        result*=value
    return result

def states(p):
    z=p
    result=[]
    while z<=20_000:
        result.append((p,z,weight(z),weight(z)));z*=p
    result.append((p,0,Q(1),weight(z)))
    return result

def main():
    independent_tail()
    options=[]
    for x in range(8,220):
        power=prime_power(x)
        if power:
            p,e=power
            if p>7 and not admissible(p) and (p%3!=2 or e%2==0):
                options.append((x,p))
    scanned=0
    for row in product(*(states(p) for p in free_head)):
        heads=[(p,z) for p,z,_,_ in row if z]
        for x,p in options:
            scanned+=1
            known=[(3,3),(5,5),(7,7),(p,x),*heads]
            lo=prod(weight(z) for _,z in known)
            hi=lo*prod(h for _,z,_,h in row if not z)*Q(3500,3499)
            if lo>=2 or hi*weight(x)<ratio(12):
                continue
            incoming=prod(z+1 for _,z in known)
            if any(incoming%(base*z)==0 for base,z in known):
                continue
            external=prod(stripped_shift(z) for _,z in known)
            residue=external//gcd(external,5*x)
            if residue>1 and not prime_power(residue):
                continue
            assert hi*(1+Q(5*x,2**40+1)) < ratio(40)
            for a in range(12,40,2):
                seed=2**a+1
                if any(incoming*seed%(base*z)==0 for base,z in known):
                    continue
                if incoming%(2**(a+1))==0:
                    continue
                # Every prime of this seed is outside the tower. The controls
                # above enforce the capacities of every exact retained component.
                total=external*seed
                residual=total//gcd(total,5*x)
                if hi*weight(max(x,residual))<ratio(a):
                    continue
                pp=prime_power(residual)
                assert residual>1
                if not pp or pp[0] in (5,p):
                    continue
                q,h=pp
                while q**h<x or (q%3==2 and h%2):
                    h+=1
                assert lo>ratio(a) or hi*weight(q**h)<ratio(a), (a,x,residual)
    print(f"Independent product/divisibility verifier passed all {scanned} configurations.")

if __name__=='__main__':
    main()
