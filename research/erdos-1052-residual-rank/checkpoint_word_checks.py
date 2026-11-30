"""Small direct checks of the predecessor encoding and low-block exponent bijection."""
from math import gcd


def oddpart(x):
    return x//(x & -x)


def checkpoints(q):
    return [u+1 for idx in range((q-1).bit_length()+1)
            if not (u := (q-1)>>idx)%2]


def verify():
    for q in range(3, 40001, 2):
        chain=[q]
        while chain[-1]!=1:
            chain.append(oddpart(chain[-1]+1))
        assert checkpoints(q)==chain
        value=1
        backwards=[]
        for bit in bin(q-1)[2:]:
            value=2*value-(bit=='0')
            if bit=='0':
                backwards.append(value)
        assert list(reversed(backwards))==chain[:-1]
    for p in (3,5,7,17,97,127,257):
        h=((p*p-1)&-(p*p-1)).bit_length()-1
        for s in range(1,11):
            modulus=1<<(s+h)
            for e in (0,1):
                words={((pow(p,2*k+e,modulus)-1)%modulus)>>h for k in range(1<<s)}
                assert len(words)==1<<s
    for n in (6,60,90,87360,146361946186458562560000):
        odd=oddpart(n); component=set()
        p=3
        while p*p<=odd:
            power=1
            while odd%p==0:
                power*=p
                odd//=p
            if power>1:
                component.add(power)
            p+=2
        if odd>1:
            component.add(odd)
        missing={oddpart(q+1) for q in component}-component-{1}
        k=max(missing|{1})
        for q in component:
            trace=[c for c in checkpoints(q) if c>k]
            assert set(trace)<=component
            assert all(sum(c%prime==0 for c in trace)<=1 for prime in (3,5,7,11,13,17,19,23))
    assert 19**4 < 2*16**4
    print('19999 direct predecessor traces, 140 complete residue permutations, and five examples verified.')


if __name__=='__main__':
    assert __debug__
    verify()
