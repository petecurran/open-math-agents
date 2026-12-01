"""Audit the sharp minimum contribution of nonseed primes after the first four examples."""
from outside_seed_census import weight
from fixed_binary_ordered import full_factors

def run():
    low = {}
    for a in range(16,31):
        seed = full_factors((1<<a)+1)
        low[a] = a+1-sum(weight(p) for p,e in seed)
    assert [a for a in low if low[a]<15]==[17]
    assert [a for a in low if low[a]==15]==[18]
    n=146361946186458562560000
    fs=dict(full_factors(n))
    a=fs.pop(2); seed=(1<<a)+1
    h=sum(weight(p**e) for p,e in fs.items() if seed % p)
    assert a==18 and h==15
    print("All exponents 16 through 30:",low,"sharp witness",n,h)

if __name__=='__main__':
    if not __debug__:
        raise ValueError("Enable assertions.")
    run()
