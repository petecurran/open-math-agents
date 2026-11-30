"""Rebuild and compare the high-index Fermat covers, then check each known seed."""
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from high_fermat_cover import possible
from middle_fermat_probes import SEEDS, unresolved
from seed_lift_checks import P14, P22


def replay():
    with TemporaryDirectory() as td:
        base = Path(__file__).resolve().parent
        scan,forest = Path(td)/'scan',Path(td)/'forest'
        run(['g++','-O3','-std=c++17',base/'wide_fermat_scan.cpp','-lgmpxx','-lgmp','-o',scan],check=True)
        run(['g++','-O3','-std=c++17',base/'missing_three_graph.cpp','-o',forest],check=True)
        # A direct small-domain comparison also tests the C++ candidate counts.
        for line in check_output([scan,'26','12','17'],text=True).splitlines():
            k,tag,*rest=line.split()
            k=int(k)
            if tag=='divisor':
                assert int(rest[0]) in possible(k,26)
            else:
                assert tag=='checked' and int(rest[2])==len(possible(k,26))
        for k in sorted(SEEDS):
            _,left=unresolved(k,forest)
            assert not left,(k,left)
        print('Replayed 23 terminal seed primes.',flush=True)
        hits,finished={},set()
        for line in check_output([scan,'72','40','69'],text=True).splitlines():
            k,tag,*rest=line.split()
            k=int(k)
            if tag=='divisor':
                hits.setdefault(k,[]).append(int(rest[0]))
                continue
            assert tag=='checked' and k not in finished and int(rest[2])==len(hits.get(k,[]))
            finished.add(k)
        assert finished==set(range(40,70)) and hits=={55:[SEEDS[55]],58:[SEEDS[58]]}
        for k in range(44,70):
            assert possible(k,72)==hits.get(k,[]),k
        assert P14>128*(1<<71) and P22>2*(1<<71)
        covered=set(range(3,14))|{14,22}|set(SEEDS)|set(range(40,70))
        assert set(range(3,70))-covered=={20,24,33,34,35}
        print('Two high-index covers agree. Five higher valuations remain.',flush=True)


if __name__=='__main__':
    assert __debug__
    replay()
