"""Replay the independent residue covers and traces for the two-register exponent range."""
from argparse import ArgumentParser
from math import gcd, prod
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


PRIMES = (5,7,11,13,17,31,41,61,73,97)


def brute(bits):
    depth=bits+3
    modulus=2**depth*3*prod(p*p if p in (5,11) else p for p in PRIMES)
    accepted=[]
    for b in range(1,2**(bits+1),2):
        if gcd(b,15)>1:
            continue
        value=pow(3,b,modulus)-1
        seen=set()
        for i in range(2,depth):
            q=1+(value>>i)
            if q%2==0:
                continue
            divisors={p for p in PRIMES if q%p==0}
            if (q%3==0 or len(divisors)>1 or divisors & seen
                    or any(q%(p*p) for p in divisors & {5,11})):
                break
            seen.update(divisors)
        else:
            accepted.append(b)
    return accepted


def stream_pair(work, generator, tracer, bits, expected):
    pipe=work/'candidates'
    missed=work/'missed.txt'
    os.mkfifo(pipe)
    try:
        with subprocess.Popen([work/tracer,pipe,missed],stdout=subprocess.PIPE,text=True) as checker:
            try:
                result=subprocess.run([work/generator,str(bits),pipe],capture_output=True,text=True)
                result.check_returncode()
                output=checker.communicate()[0]
                assert checker.returncode==0, (checker.returncode,missed.read_text()[:300])
            finally:
                if checker.poll() is None:
                    checker.terminate()
        print(result.stdout.strip(),flush=True)
        print(output.strip(),flush=True)
        assert f'={expected}\n' in result.stdout
        assert f'={expected} ' in output and f'={expected-1} ' in output and 'remaining=0' in output
        assert not missed.read_text()
    finally:
        pipe.unlink()


def verify(bits):
    source=Path(__file__).resolve().parent
    with TemporaryDirectory() as tmp:
        work=Path(tmp)
        for name in ('lift_exponent_residues','exponent_offset_cover','check_lifted_exponents',
                     'exponent_direct_trace'):
            subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra',source/(name+'.cpp'),
                            '-o',work/name],check=True)
        for s in (7,10,14):
            truth=brute(s)
            for name in ('lift_exponent_residues','exponent_offset_cover'):
                path=work/'test.txt'
                subprocess.run([work/name,str(s),path],capture_output=True,check=True)
                assert sorted(map(int,path.read_text().split()))==truth
            print('Direct exhaustive test:',s,'exponent bits,',len(truth),'survivors.',flush=True)
        count={39:122561,49:1491306,59:16514326}[bits]
        stream_pair(work,'lift_exponent_residues','check_lifted_exponents',bits,count)
        stream_pair(work,'exponent_offset_cover','exponent_direct_trace',bits,count)
    assert 3**48>2**75 and 3**200>2**(128+76)
    assert (2**60-72)**2 > 2*(1+47**2)*(3*10**32+1)
    assert 3**71>3*10**32 and 2**10>10**3


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,choices=(39,49,59),default=59)
    assert __debug__
    verify(parser.parse_args().bits)
