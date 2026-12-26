"""Certify the continued-fraction criterion on all survey bases using integer bounds.
Default mode is offline. Optionally compare a local copy of the author's JSON data.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import DictWriter
from functools import lru_cache
import json
from pathlib import Path

S = 1 << 160
TERMS = 48


def check(ok):
    if not ok:
        raise ArithmeticError("inconclusive interval or unexpected result")


def log_ratio(a, b):
    """Enclose S*log(a/b) by the atanh series on 1 <= a/b <= 2."""
    check(b <= a <= 2*b)
    if a == b:
        return 0, 0
    p, q = a-b, a+b
    r, s = p, q
    lo = 0
    for i in range(TERMS):
        lo += (2*S*r)//((2*i+1)*s)
        r, s = r*p*p, s*q*q
    tail = (2*S*r*q*q)//((2*TERMS+1)*s*(q*q-p*p)) + 1
    return lo, lo + TERMS + tail


@lru_cache(None)
def log_nat(b):
    k = b.bit_length()-1
    a, c = log_ratio(2, 1)
    x, y = log_ratio(b, 1 << k)
    return k*a+x, k*c+y


def product(b, n):
    """Certify all digits needed for Q* by simultaneous Euclidean divisions."""
    x, y = log_nat(b)
    u, v = log_nat(10)
    # Consecutive complete quotients lie between x/v and y/u.
    prev, den, qstar, k = 1, 0, 0, 0
    while den <= n:
        digit = x//v
        check(digit == y//u and x > digit*v)
        if den:
            if digit*den > qstar:
                qstar, idx, q, part = digit*den, k-1, den, digit
        prev, den = den, digit*den + prev
        x, v, y, u = u, y-digit*u, v, x-digit*v
        k += 1
    check(2*qstar > n)
    return qstar, idx, q, part


def rows(n):
    a, b = log_nat(n)
    cut = n*a//S
    check(cut == n*b//S)
    for base in range(2, 1001):
        if base in (10, 100, 1000):
            continue
        z, k, q, part = product(base, n)
        yield dict(N=n, base=base, Qstar=z, k=k, q_k=q, digit=part,
                   status='PERS' if z > cut else 'TRANS')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--compare', type=Path, help='local survey_calibrated.json')
    parser.add_argument('--csv', type=Path, help='write the certified digits and classes')
    args = parser.parse_args()
    records = []
    for n, expected in [(10000, 126), (200000, 109)]:
        sample = list(rows(n))
        counts = Counter(x['status'] for x in sample)
        check(len(sample) == 996 and counts['PERS'] == expected)
        print(n, dict(counts))
        records.extend(sample)
    by_b = {r['base']: r for r in records if r['N'] == 10000}
    again = sum(r['status'] == by_b[r['base']]['status'] == 'PERS'
                for r in records if r['N'] == 200000)
    check(again == 19)
    print('Persistent at both depths:', again)
    if args.compare:
        data = json.loads(args.compare.read_text(encoding='utf-8'))
        check(len(data) == 996 and {x['b'] for x in data} == set(by_b))
        table = Counter((x['cls_final'], by_b[x['b']]['status']) for x in data)
        print('Archived class vs. literal criterion:', sorted(table.items()))
        differences = sum(x['Qstar'] != by_b[x['b']]['Qstar'] for x in data)
        check(differences == 0)
        print('Differences in Qstar:', differences)
        print('Differences in PERS by archived Qstar vs. exact Qstar:',
              sum((x['Qstar'] > 92103) != (by_b[x['b']]['Qstar'] > 92103) for x in data))
        check(table == {('CONV','TRANS'):753, ('CONV','PERS'):21,
                        ('TRANS','TRANS'):117, ('TRANS','PERS'):21, ('PERS','PERS'):84})
    if args.csv:
        with args.csv.open('w', encoding='utf-8', newline='') as stream:
            writer = DictWriter(stream, fieldnames=records[0])
            writer.writeheader()
            writer.writerows(records)


if __name__ == '__main__':
    main()
