"""Check the required integer intervals against FermatSearch's completed TF ranges."""
from argparse import ArgumentParser
from html import unescape
from pathlib import Path
import re


INDICES = (20, 24, 33, 34, 35)
LIMIT = 3 * 2**70
EXTENDED = dict(zip(INDICES, (LIMIT, 2**77, 2**94, 2**95, 2**95)))


def html_rows(file):
    for row in re.findall(r'<tr\b[^>]*>(.*?)</tr>', file.read_text(encoding='latin1'),
                          re.IGNORECASE | re.DOTALL):
        yield [unescape(re.sub('<[^>]+>', '', cell)).strip() for cell in
               re.findall(r'<td\b[^>]*>(.*?)</td>', row, re.IGNORECASE | re.DOTALL)]


def check_sources(rows, completed, factors):
    reported = {tuple(int(v.replace(',', '')) for v in r[1:5])
                for r in html_rows(completed) if len(r) == 8 and r[6] == 'factoring'}
    assert rows <= reported
    indices = [int(r[0]) for r in html_rows(factors) if r and r[0].isdigit()]
    assert len(indices) >= 374 and {19, 21, 23, 25, 32, 36} <= set(indices)
    assert not set(INDICES).intersection(indices)
    print('Matched all 30 interval records and inspected', len(indices), 'catalogued factors.')
    return reported


def replay(rows, limits):
    assert LIMIT == 2 * (3 * 2**69)
    total_direct = 0
    for k in INDICES:
        limit = limits[k]
        covered = direct = 0
        for n in range(k+2, limit.bit_length()):
            upper = (limit-2) >> n
            # Only odd coefficients have this exact valuation of q-1.
            spans = sorted((lo, hi) for first, last, lo, hi in rows if first <= n <= last)
            next_odd = 1
            for lo, hi in spans:
                if next_odd > upper:
                    break
                if hi <= next_odd:
                    continue
                # Even if the report endpoint were exclusive, the locally
                # tested complement covers it.
                end_gap = min(upper, lo)
                for m in range(next_odd, end_gap+1, 2):
                    assert m in (1, 3), (k, n, m)
                    q = (m << n)+1
                    assert pow(2, 1 << k, q) != q-1
                    direct += 1
                next_odd = max(next_odd, (end_gap+1) | 1)
                last_odd = min(upper, hi-1)
                if next_odd <= last_odd:
                    count = (last_odd-next_odd)//2+1
                    covered += count
                    next_odd += 2*count
            for m in range(next_odd, upper+1, 2):
                assert m in (1, 3), (k, n, m)
                q = (m << n)+1
                assert pow(2, 1 << k, q) != q-1
                direct += 1
        # Independent count using the unique representation q=1+2^(k+2)*z.
        assert direct + covered == (limit-2) >> (k+2)
        total_direct += direct
        print('Fermat index', k, 'upper limit', limit, 'reported candidates', covered,
              'checked locally', direct)
    print('Verified five complete interval covers with', total_direct, 'direct modular tests.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--sources', nargs=2, type=Path, metavar=('COMPLETED_HTML','FACTOR_HTML'))
    args = parser.parse_args()
    assert __debug__
    rows = {tuple(map(int, r.split())) for r in
            Path(__file__).with_name('fermat-trial-intervals.txt').read_text().splitlines()}
    assert len(rows) == 30
    replay(rows, dict.fromkeys(INDICES, LIMIT))
    if args.sources:
        replay(check_sources(rows, *args.sources), EXTENDED)
