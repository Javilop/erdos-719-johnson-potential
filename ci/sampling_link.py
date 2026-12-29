"""Check which published W2 tables are used by the 25 block calculations.

sampling-reference.txt is profiles.out at Javilop/erdos-719 commit
09c5e020355ae96ce2e2e1024729d00ee96a95b1, supplements/residual-sampling/checks.
This is a check of applicability and data identity, not a new proof of sampling.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check
import residual


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def published():
    source = (HERE / 'residual.py').read_bytes()
    require(sha256(source).hexdigest() ==
            '9fdd14a8a6eb5e7336d007b7c925d72fcdb4e107303d74d83e2da7d44885c6a9',
            'changed recurrence')
    ref = (HERE.parent / 'sampling-reference.txt').read_bytes()
    require(sha256(ref).hexdigest() ==
            '59e3f7482158826ded88abbdc938473f252f6d45b67e75cdbc64d9d92f5a1ab2',
            'changed reference')
    results = {}
    for line in ref.decode('ascii').splitlines()[1:-1]:
        N,q,k,low,total,digest = line.split()
        results[int(N),int(q)] = (int(k),int(low),int(total),digest)
    require(len(results) == 9 and sum(r[0] for r in results.values()) == 74326,
            'reference coverage')
    return results


def validate(N,q,table,ref):
    require(set(table) == set(combinations_with_replacement(range(N-3),4)),
            'profile set')
    values = [table[t] for t in sorted(table)]
    require(all(type(v) is int and v >= 0 for v in values), 'weights')
    encoded = ''.join(str(v) + chr(10) for v in values).encode('ascii')
    actual = (len(values), min(values), sum(values), sha256(encoded).hexdigest())
    require(actual == ref[N,q], 'table mismatch')


def main():
    ref = published()
    require(residual.K == 10**14, 'scale')
    cases = Counter()
    used = Counter()
    profiles = 0
    zeros = []
    for n in (25,26):
        for a in range(14,n+1):
            q = 16 if a <= 17 else 20 if a <= 20 else 22 if a <= 22 else 26
            N = max(a,q)
            require(check.design(n,a) == (N,q) and (N,q) in ref, 'design')
            cases[N,q] += 1
            doc = check.load(n,a)
            require((doc['order'],doc['active']) == (n,a), 'index')
            r = doc['weights'].get(f'hybrid:{q}',0)
            require(type(r) is int and 0 <= r <= 10**9, 'mixing coefficient')
            if r:
                used[N,q] += 1
            else:
                zeros.append((n,a))
            # The block generator visits c in [2,a-3]^4, sorted, then uses c-1.
            profiles += comb(a-1,4)
    require(sum(cases.values()) == 25 and zeros == [(26,23),(26,24)], 'case split')
    require(set(used) == set(cases) and profiles == 116336, 'coverage')
    for N,q in sorted(used):
        table = residual.weights(N,q)
        require(table == residual.weights(N,q,6,19,20), 'default parameters')
        validate(N,q,table,ref)
        for a in range(14,27):
            if check.design(26,a) != (N,q):
                continue
            for profile in combinations_with_replacement(range(2,a-2),4):
                require(tuple(c-1 for c in profile) in table,'uncovered key')
        print('N,q', N,q, 'cases', cases[N,q], 'positive coefficient', used[N,q],
              'weights', len(table), flush=True)
        if N == 16:
            bad = table.copy()
            i,j = min(bad), max(bad)
            bad[i],bad[j] = bad[j],bad[i]
            try:
                validate(N,q,bad,ref)
            except ValueError as exc:
                if str(exc) != 'table mismatch':
                    raise
            else:
                raise ValueError('missed transposition')
    require(sum(ref[p][0] for p in used) == 31310, 'weight count')
    print('25 cases, 23 positive coefficients, 31,310 weights. Transposition rejected.')


if __name__ == '__main__':
    main()
