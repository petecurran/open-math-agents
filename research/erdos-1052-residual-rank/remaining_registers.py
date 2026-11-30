"""Recheck difficult missing registers using only feasible birth shifts in the small-a budget."""
from argparse import ArgumentParser
from pathlib import Path

from missing_birth_scan import PROFILES
from small_child_reduction import classify, relaxed_base


def attainable_birth_count(d, prefix, paid, k):
    multiple = 4 if prefix[1] == 5 else 2
    a = ((k-1)//multiple)*multiple
    available = a+1-paid
    count = 0
    for j in range(1, available+1):
        if j>available:
            break
        q=2**j*d-1
        if q%3!=1 or q in prefix or not relaxed_base(q):
            continue
        # Taking the cheapest eligible shifts maximizes the possible count.
        count+=1
        available-=j
    return a,count


def resolve(binary,d,prefix,paid):
    opts=dict(second=prefix[2],after_second=prefix[3] if len(prefix)>3 else None)
    for height,k in ((65,50),(79,62),(96,77),(108,90),(118,100),(128,108)):
        a,m=attainable_birth_count(d,prefix,paid,k)
        if 2*((2**a+1)*d**m+1)<2**207 and classify(binary,d,prefix[1],height,k,**opts):
            return height,k,a,m
    return None


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    parser.add_argument('endpoint',type=int,choices=(43,157))
    parser.add_argument('register',type=int)
    args=parser.parse_args()
    assert __debug__
    profile,paid,_=next(row for row in PROFILES if row[0][-1]==args.endpoint)
    proof=resolve(args.binary.resolve(),args.register,profile,paid)
    print(args.endpoint,args.register,proof,flush=True)
    assert proof
