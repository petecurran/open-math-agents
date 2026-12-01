"""Exhaust the ordered unitary-perfect search at binary exponent 23 in stages."""

from array import array
from collections import Counter
from functools import lru_cache
from math import isqrt, prod

from fixed_binary_ordered import PrimePowers, full_factors, search


class PackedPowers:
    def __init__(self, limit):
        self.limit = limit
        self.divisor = array("I",[0])*(limit+2)
        for p in range(2,isqrt(limit+1)+1):
            if not self.divisor[p]:
                n = (limit+1-p*p)//p+1
                self.divisor[p*p::p] = array("I",[p])*n
        self.higher = {}
        for p in range(3,isqrt(limit)+1,2):
            if self.divisor[p]:
                continue
            q,e = p*p,2
            while q <= limit:
                self.higher[q] = (p,e)
                q,e = q*p,e+1
        self.values = array("I",(q for q in range(3,limit+1,2)
                                if not self.divisor[q] or q in self.higher))
        self.rows = self

    def __getitem__(self,index):
        q = int(self.values[index])
        p,e = self.higher.get(q,(q,1))
        return q,p,e

    @lru_cache(maxsize=150000)
    def factors(self,value):
        value = int(value)
        if value >= len(self.divisor):
            return full_factors(value)
        parts = []
        while value > 1:
            p = int(self.divisor[value]) or value
            e = 0
            while value % p == 0:
                value //= p
                e += 1
            parts.append((p,e))
        return tuple(sorted(parts))



def check_tables():
    dense, packed = PrimePowers(100000), PackedPowers(100000)
    assert list(packed.values) == dense.values
    assert all(packed[i] == row for i,row in enumerate(dense.rows))
    assert all(packed.factors(n) == dense.factors(n) for n in range(1,100002))
    for a in (1,2,6):
        _, hits, _ = search(a,packed,{},1)
        actual = sorted(2**a*prod(p**e for p,e in fs) for _,fs in hits)
        expected = {1:[6,90],2:[60],6:[87360]}
        assert actual == expected[a]


def run():
    check_tables()
    seed_prime = 2796203
    assert 2**23+1 == 3*seed_prime
    assert full_factors(seed_prime) == ((seed_prime,1),)
    # Removing a simple seed_prime would give a solution at binary exponent 21.
    older, old_hits, _ = search(21,PrimePowers(350000),{},1)
    assert older["open"] == 0 and not old_hits
    pending = {((),3)}
    for limit in (9000,3000000,35000000,90000000):
        if not pending:
            break
        table = PackedPowers(limit)
        next_stage = set()
        counts = Counter()
        def save(fixed,slots,least,top):
            assert slots > 0 and least <= top
            next_stage.add((tuple(sorted(fixed.items())),least))
        for fs,least in sorted(pending):
            cc,hits,_ = search(23,table,dict(fs),1,exponent_floors={seed_prime:2},
                               initial_least=least,report_open=save)
            assert not hits, hits
            counts.update(cc)
        print("Table",limit,"input states",len(pending),"visited",counts["visited"],
              "reported",counts["open"],"distinct pending",len(next_stage),flush=True)
        pending = next_stage
        table.factors.cache_clear()
        del table
    assert not pending, sorted(pending)[:2]
    print("All factorizations at binary exponent 23 excluded.")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Run with assertions enabled.")
    run()
