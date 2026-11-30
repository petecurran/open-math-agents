"""Higher-precision abundance intervals for the remaining fixed missing roots."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import subprocess

from small_two_registers import excludes, twos


@cache
def weight(q, bits):
    term = F(1 << bits, q)
    value = term
    i = 1
    while True:
        term /= q
        lo = value-term/(i+1)
        if term < 1:
            return lo.numerator//lo.denominator, -(-value.numerator//value.denominator)
        i += 2
        term /= q
        value = lo+term/i


@cache
def ln_two(bits):
    m = bits//3+3
    lo = sum(F(2 << bits,(2*i+1)*3**(2*i+1)) for i in range(m))
    hi = lo+F((2 << bits)*9,8*(2*m+1)*3**(2*m+1))
    return lo,hi


def check(topology, search, d, h, fixed=(), absent=()):
    # Frozen components in this entry point are simple primes on singleton paths.
    assert all((q+1)>>twos(q+1) in (1,3,d) for q in fixed)
    bits=h+32
    if callable(topology):
        data = sorted(topology(h, d, (*fixed, *absent)))
    else:
        out=subprocess.check_output([topology,str(h),str(d),*map(str,(*fixed,*absent))],text=True)
        data=sorted(tuple(map(int,line.split())) for line in out.splitlines())
    ids={q:i for i,(q,p,x) in enumerate(data)}
    assert len(ids)==len(data)
    groups={p:i for i,p in enumerate(sorted({p for q,p,x in data}))}
    rows=[(ids.get(x,-1),groups[p],*weight(q,bits),twos(q+1),int(x==3)+2*int(x==d))
          for q,p,x in data]
    assert all(x in ids or x in (1,3,d) for q,p,x in data)
    lo,hi=ln_two(bits)
    for q in fixed:
        lower,upper=weight(q,bits)
        lo-=upper
        hi-=lower
    births=sum(x in (1,3,d) for q,p,x in data)
    lo-=(1 << bits)*(F(2*births+12,(1 << h)-1)+F(1,1 << 1024))
    # This covers the optional signed 512-bit backend, including intermediate
    # sums in the recursive feasibility tests.
    assert 2*sum(row[3] for row in rows)+2*max(0,hi) < 1 << 510
    if len(rows)>15000:
        raise ValueError(('forest too large for this checker',len(rows)))
    return excludes(search,rows,lo,hi,sum(r[4] for r in rows),len(rows),len(rows)),len(rows)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('topology',type=Path)
    p.add_argument('search',type=Path)
    p.add_argument('d',type=int)
    p.add_argument('heights',nargs='+',type=int)
    p.add_argument('--fixed',nargs='*',type=int,default=[])
    p.add_argument('--absent',nargs='*',type=int,default=[])
    args=p.parse_args()
    for h in args.heights:
        result,n=check(args.topology.resolve(),args.search.resolve(),args.d,h,
                       args.fixed,args.absent)
        print(args.d,h,n,result,flush=True)
        if result:break
