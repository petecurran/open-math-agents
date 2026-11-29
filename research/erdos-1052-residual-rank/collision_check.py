"""Exact arithmetic for the single-supplier and small-collision-sum arguments."""
from collections import Counter
from fractions import Fraction as F
from math import prod
from quant_replay import fac


def prime_power_base(x):
    ff=fac(x)
    return ff[0] if ff and ff[0]==ff[-1] else None


def forced(a):
    queue=[2**a]
    seen=set()
    nodes=[]
    while queue:
        x=queue.pop()
        for p,e in Counter(fac(x+1)).items():
            if p==2:
                continue
            if p in seen:
                return None
            seen.add(p)
            nodes.append(p**e)
            queue.append(p**e)
    n=2**a*prod(nodes)
    return n if (2**a+1)*prod(x+1 for x in nodes)==2*n else None


def proof_checks():
    assert fac(2047)==(23,89)
    assert [prime_power_base(127*2**i-1) for i in range(1,8)]==[None]*7
    assert [prime_power_base(7*2**i-1) for i in range(1,5)]==[13,3,None,None]
    assert [prime_power_base(13*2**i-1) for i in range(1,7)]==[5,None,103,None,None,None]
    assert [prime_power_base(103*2**i-1) for i in (1,2)]==[None,None]
    assert [x for x in range(3,49,2) if x%3==2 and prime_power_base(x)]==[5,11,17,23,29,41,47]
    tail=F(3072,3071)
    tail127=F(128,127)*F(32512,32510)*tail
    tail31=F(16,15)*tail127
    tail7=F(4,3)*tail31
    binary=F(1025,1024)
    # Extra leaves have d>1 smooth on the collision primes, H<=1/1000.
    extra=F(999,997)
    base=binary*extra*F(4,3)*tail7
    assert base*F(50,48)<2
    for x in (41,47):
        assert base*F(x+1,x)*F(4*x,4*x-2)<2
    assert [prime_power_base(23*m-1) for m in (2,4)]==[None,None]
    assert prime_power_base(2*25-1)==7
    g7=max(F(8,7)*F(224,222),F(8,7)*F(14,13)*F(52,50),
           F(8,7)*F(14,13)*F(26,25)*F(100,98))
    assert binary*extra*F(4,3)*F(24,23)*F(184,182)*g7*tail31<2
    small=F(8,5)*F(8,7)*F(14,13)
    assert small*F(32,31)>2 and small*F(104,103)*F(128,127)>2
    cases={
        'no terminal 3':tail7,
        'odd binary exponent':F(4,3)*tail7,
        'large root supplying 3':F(4,3)*F(42,41)*tail7,
        'no terminal 7':F(8,5)*tail31,
        'no component 13':F(8,5)*F(8,7)*F(224,222)*tail31,
        'no component 103':small*F(1664,1662)*tail127,
        'component 103':small*F(104,103)*F(824,822)*tail,
    }
    for label,v in cases.items():
        bound=v*binary*extra
        assert bound<2
        print(label,bound)
    assert [forced(a) for a in range(1,10)]==[6,60,None,None,None,87360,None,None,None]


if __name__=='__main__':
    proof_checks()
