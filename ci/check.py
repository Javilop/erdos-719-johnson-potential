"""Integer checker for the rank-three, finite-order certificates.

The proof is in paper.pdf. This file constructs the local score tables
directly from the incidence identities. No LP software or LP output
other than the listed integer multipliers is used.
"""
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement as multi, permutations
from math import comb, prod
from pathlib import Path
import json

import clone
import potential
import squares
import residual

DELTA = {25:153,26:166}
CASES = [(n, a) for n in DELTA for a in range(14, n+1)]
ROOT = Path(__file__).resolve().parents[1]
FIVE = tuple(range(5))
TRIPLES = tuple(map(frozenset, choose(FIVE, 3)))
PAIRS = tuple(map(frozenset, choose(FIVE, 2)))


def need(test, message):
    if not test:
        raise ValueError(message)


def scale(n):
    return comb(n-3, 2) * 10**15


def cyclic(n):
    a, b, c = [(n+2-i)//3 for i in range(3)]
    return a*b*c + comb(a,2)*b + comb(b,2)*c + comb(c,2)*a


@lru_cache(None)
def increment(n):
    need(n in DELTA, 'unsupported order')
    return clone.verify(get(f'increment-{n}'),n,DELTA[n]-1,140 if n==25 else 153,cyclic(n))


def active_cap(n):
    return comb(n-1,2) - DELTA[n] - 23


def masks(n, a, j, w):
    """G_j. Exhaust labelled five-sets. One bits denote holes."""
    marked = set(range(j))
    for mask in range(1 << 10):
        holes = {t for i, t in enumerate(TRIPLES) if mask >> i & 1}
        counts = [sum(x not in t for t in holes) for x in FIVE]
        if any(not counts[x] and marked - {x} for x in FIVE):
            continue
        score = len(holes) * (scale(n) // comb(n-3, 2))
        score += counts.count(0) * w('F') - (n-5) * w('f5', five_class()[mask])
        for x in FIVE:
            c = int(x in marked)
            r = j - c
            score += w('cons', r, counts[x]) * (-(a-4+r) if c else n-a-r)
            link = [t - {x} for t in holes if x in t]
            for t in link:
                score += w('degree', c, len(t & marked))
            for t, u in choose(link, 2):
                i, l = sorted((len(t & marked), len(u & marked)))
                score += (1 if t & u else n-4) * w('stars', c, i, l)
        for outside in FIVE:
            b = frozenset(FIVE)-{outside}
            for x in b:
                jx = int(b-{x} in holes)
                score -= (n-5)*(active_cap(n)+22*(x in marked))*w('rootcap',counts[outside]-jx,jx)
        for p in PAIRS:
            bad = [next(iter(t - p)) for t in holes if p <= t]
            y = len(marked.intersection(bad))
            r = len(p & marked)
            score += w('pair', r, j-r, len(bad)-y, y)
        for t in TRIPLES:
            # At x outside t, only the three triples using x and a pair of t.
            i, l = sorted(sum((t - {v}) | {x} in holes for v in t)
                          for x in set(FIVE) - t)
            score += w('extend', int(t in holes), i, l)
        yield score


def vertices(n, a, c, w):
    """V_c. The three types of incident hole."""
    u,v = a-1+c,n-a-c
    b = active_cap(n)
    high = b+22
    cap = b+22*c
    dmin,dmax = limits(n,a)
    ex = w('extra',extra(n,a))
    st = w('sts',dmin)
    iden = w('interval',dmin,dmax)
    basic = []
    for d in range(cap+1):
        z = d*(w('ub',dmax)-w('lb',dmin)+2*a*ex)
        z += d*(3*d-2-dmin-dmax)*iden
        if not c:
            z -= 23*(n-5)*(high-d)*(b-d)*st
        basic.append(z)
    beta = [-comb(n-3,2)*w('degree',c,l) for l in range(3)]
    def gamma(i,j):
        return -(n-4)*w('stars',c,i,j)
    p,q,r = [gamma(i,i) for i in range(3)]
    s,t,z = gamma(0,1),gamma(0,2),gamma(1,2)
    for i in range(min(comb(u,2),cap)+1):
        first = i*beta[0]+comb(i,2)*p
        for j in range(min(u*v,cap-i)+1):
            second = first+j*(beta[1]+s*i)+comb(j,2)*q
            for k in range(min(comb(v,2),cap-i-j)+1):
                yield second+k*(beta[2]+t*i+z*j)+comb(k,2)*r+basic[i+j+k]


def pairs(n, a, r, w):
    """P_r. There are u unmarked and v marked outside points."""
    u, v = a-2+r, n-a-r
    choices = [(l, i, j) for l in range(4) for i in range(4-l)
               for j in range(l+1)]
    for x in range(u+1):
        for y in range(v+1):
            t = x+y
            score = -(4*active_cap(n) + 44*r + (n-4)*t) * w('bound', r, t)
            score -= 6*comb(t,2)*w('interval',*limits(n,a))
            if not r:
                score -= (a-2-x)*sum(w('served',t,d)
                    for d in range(2,min(a-3-x,n-3-t)+1))
            for c, miss, total in ((0, x, u), (1, y, v)):
                score -= (total-miss) * w('pairG', r, t, c)
                score -= miss * w('pairX', r, t, c)
            for i in range(5):
                score -= comb(t, i) * comb(n-2-t, 4-i) * w('n4', i)
            for l, i, j in choices:
                count = (comb(x, i) * comb(u-x, 3-l-i) *
                     comb(y, j) * comb(v-y, l-j))
                score -= w('pair', r, l, i, j) * count
            yield score


def triples(n, a, w):
    """T. Colour of vertex i determines the pair opposite it."""
    gap = extra(n,a)
    ex = gap * w('extra',gap)
    for j in range(min(3, n-a)+1):
        colours = [1]*j + [0]*(3-j)
        for hole in (0, 1):
            values = range(hole, n-2+hole)
            for left in multi(values, j):
                for right in multi(values, 3-j):
                    t = left + right
                    s = sum(t)
                    code = 'pairX' if hole else 'pairG'
                    score = sum(w(code, j-u, x, u) + s*w('bound', j-u, x)
                                for x, u in zip(t, colours))
                    if hole:
                        yield score + w('star3', 1, -1, s-3)
                        continue
                    top = min(n-3-max(t), a-3) if j == 0 else 0
                    for c in range(max(0, n-3-s), top+1):
                        if c == 1:
                            continue
                        loss = 0
                        if c:
                            loss += 3*(w('shadow',0)+ex)
                            loss += c*sum(w('side',c,x)+comb(x,2)*w('cross',0) for x in t)
                            loss -= sum(w('served',x,d) for x in t for d in range(2,c+1))
                        yield score + w('star3', 0, c, s) - c*w('C', c) - loss


def profiles(n, a, w):
    """Y. Each of the n-3 outside points blocks 0, 1, 2 or 3 pairs."""
    for j in (0, 1):
        for x in range(n-2):
            if not j and (x == 1 or x > a-3):
                continue
            for y in range(n-2-x):
                for z in range(n-2-x-y):
                    counts = (x, y, z, n-3-x-y-z)
                    total = sum(i*v for i, v in enumerate(counts))
                    score = -w('star3', j, -1 if j else x, total)
                    for length, rule in [(2, 'extend'), (3, 'n3')]:
                        for seq in multi(range(4), length):
                            ways = prod(comb(m, seq.count(i)) for i, m in enumerate(counts))
                            score -= ways * w(rule, j, *seq)
                    yield score


def extra(n,a):
    """Right endpoint beyond the threshold that forces m<=34."""
    return max(0, limits(n,a)[1] - (comb(n,3)-cyclic(n)-106))


def limits(n,a):
    """Closed interval containing the integer number of holes."""
    high = active_cap(n)+22
    maximum = comb(n,3)-cyclic(n)-1
    return {25:454,26:535}[n],min(maximum-3*30,(n*high-22*a)//3,
                   max(maximum-3*35,(n*high-24*a)//3))


def design(n,a):
    """Order of the Steiner system, N is the number of available locations."""
    q = 26 if a>=23 else 22 if a>=21 else 20 if a>=18 else 16
    return max(a,q),q


def blocks(n, a, w):
    """B. Charge each pair of faces by its shared pair."""
    N,q = design(n,a)
    raw = w('hybrid',q)
    need(0<=raw<=10**9,'mixing weight')
    variant = '-26' if n==26 and 18 <= a <= 25 else ''
    table1 = potential.weights(max(a,min(q,22))-4,variant) if raw<10**9 else {}
    table2 = residual.weights(N,q) if raw else {}
    K = potential.K
    need(K==residual.K,'incompatible scales')
    st = w('sts',limits(n,a)[0])
    fixed = -(n-4)*w('F')+8*active_cap(n)*(n-5)*st
    for profile in multi(range(2,a-2),4):
        p = tuple(i-1 for i in profile)
        mixed = (10**9-raw)*table1.get(p,0)+raw*table2.get(p,0)
        score = 3*scale(n)*mixed//(K*10**9)+fixed
        score += sum(w('C',x) for x in profile)
        score += sum(w('meet',x,y) for x,y in choose(profile,2))
        d = sum(p)
        score += w('rank',d)
        score -= sum(w('mint',d,t) for t in range(1,min(profile)))
        score += sum(w('maxt',d,t) for t in range(1,max(profile)))
        yield score


def volumes(n, a, w):
    """Z. Partition the n-4 outside points by the number of faces extended."""
    for k in range(a-3):
        for j in range(a-3-k):
            for i in range(a-3-k-j):
                amounts = {0: n-4-i-j-k, 1: i, 2: j, 4: k}
                d = i + 2*j + 4*k
                if not 4 <= d <= 4*(a-4):
                    continue
                score = -w('rank', d)
                for t in range(1, k+1):
                    score += w('mint', d, t)
                for t in range(1, i+j+k+1):
                    score -= w('maxt', d, t)
                for x, y in multi(amounts, 2):
                    ways = comb(amounts[x], 2) if x == y else amounts[x] * amounts[y]
                    score -= w('sig', x, y) * ways
                yield score


@lru_cache(None)
def five_class():
    """Cover all five-point restrictions by explicit relabellings."""
    seen, reps = {}, []
    for mask in range(1 << 10):
        if mask in seen:
            continue
        reps.append(mask)
        holes = [t for i, t in enumerate(TRIPLES) if mask >> i & 1]
        for perm in permutations(FIVE):
            image = [frozenset(perm[v] for v in t) for t in holes]
            seen[sum(1 << TRIPLES.index(t) for t in image)] = mask
    need(set(seen) == set(range(1 << 10)), 'five-point orbit coverage')
    need(len(reps) == 34, 'five-point orbits')
    return seen


@lru_cache(None)
def patterns(n):
    """U. Exhaust all six-point orbits by explicit relabellings."""
    points = set(range(6))
    triples = TRIPLES + tuple(p | {5} for p in PAIRS)
    indices = {t: 1 << i for i, t in enumerate(triples)}
    tests = []
    for t in triples:
        probes = [sum(indices[(t - {v}) | {x}] for v in t) for x in points-t]
        tests.append((indices[t], *probes))
    lookup = {(b, x, y, z): ('n3', b, *sorted((x, y, z)))
              for b in (0, 1) for x in range(4) for y in range(4) for z in range(4)}
    omissions = [(i, j, sum(indices[t] for t in triples if i not in t and j not in t))
                 for i, j in choose(range(6), 2)]
    pair_tests = [sum(indices[t] for t in triples if set(p) <= t)
                  for p in choose(range(6), 2)]
    drops = [[indices[frozenset(t)] for t in choose(sorted(points-{x}), 3)]
             for x in range(6)]
    rep = five_class()
    all_patterns = []
    tests_for_products = squares.products(triples)
    for mask in squares.orbits(triples):
        keys = [lookup[int(bool(t & mask)), (x & mask).bit_count(),
                         (y & mask).bit_count(), (z & mask).bit_count()]
                    for t, x, y, z in tests]
        keys += [('n4', (mask & q).bit_count()) for q in pair_tests]
        for row in drops:
            sub = sum(1 << i for i, b in enumerate(row) if b & mask)
            keys.append(('f5', rep[sub]))
        degrees = [0]*6
        edges = [(i, j) for i, j, f in omissions if not (mask & f)]
        for i, j in edges:
            degrees[i] += 1
            degrees[j] += 1
        for i, j in edges:
            x, y = sorted((degrees[i]-1, degrees[j]-1))
            need(x != 3 and y != 3, 'impossible outside signature')
            keys.append(('sig', x, y))
        holes = {t for t in triples if mask & indices[t]}
        all_patterns.append((tuple(keys), squares.local(mask, tests_for_products), incidence(holes,n)))
    return all_patterns


def incidence(holes, n):
    """Terms of U for the squared-hole count and four-point tests."""
    points = set(range(6))
    disjoint = sum(not bool(f & g) for f in holes for g in holes)
    sts = cross = 0
    roots = [[0,0] for i in range(4)]
    for b0 in choose(range(6),4):
        b = frozenset(b0)
        singles = {x for x in b if b-{x} in holes}
        for f in holes:
            r = len(b&f)
            if r:
                multiplicity = ((n-4)*(n-5),n-4,2)[r-1]
                for x in b&f:
                    j = int(x in singles)
                    roots[len(singles)-j][j] += multiplicity
        if not singles:
            for f in holes:
                sts -= 2*(0,n-5,2)[len(b&f)]
            u,v = points-b
            cross += 2*sum(frozenset((i,j,u)) in holes and frozenset((i,j,v)) in holes
                           for i,j in choose(b,2))
    return disjoint,sts,cross,[(i,j,v) for i,x in enumerate(roots)
                               for j,v in enumerate(x) if v]


def sixes(n, a, w, forms):
    penalty = squares.evaluator(n, forms)
    dmin,dmax = limits(n,a)
    for keys, parts, extras in patterns(n):
        d,st,cr,roots = extras
        score = 3*d*w('interval',dmin,dmax)+st*w('sts',dmin)+cr*w('cross',0)
        score += sum(v*w('rootcap',i,j) for i,j,v in roots)
        yield score + sum(w(*key) for key in keys) - penalty(*parts)


def minima(n, a, values, forms):
    need(type(a) is int and 14 <= a <= n, 'active count')
    need(type(values) is dict and all(type(v) is int for v in values.values()),
         'expected integer coefficients')
    used = set()

    @lru_cache(None)
    def w(name, *args):
        key = ':'.join(map(str, (name,) + args))
        if key in values:
            used.add(key)
            return values[key]
        return 0

    for t in range(n-1):
        for r in range(3):
            need(w('bound', r, t) >= 0, 'negative cap multiplier')
    for name in ('mint', 'maxt'):
        for d in range(4, 4*(a-4)+1):
            for t in range(1, n-3):
                need(w(name, d, t) >= 0, 'negative outside multiplier')
    for i in range(4):
        for j in range(2):
            need(w('rootcap',i,j)>=0,'negative four-point multiplier')
    for t in range(n-1):
        for d in range(2,a-2):
            need(w('served',t,d)>=0,'negative pair-service multiplier')
    for c,d in multi(range(2,a-2),2):
        for t in range(n-2-d):
            need(w('meet',c,d)<=w('side',c,t)+w('side',d,t),'inconsistent pair charges')
    l,u = limits(n,a)
    shadow = w('shadow',0)
    gap = extra(n,a)
    ex = w('extra',gap)
    need(ex>=0 and (ex==0 or gap>0),'conditional shadow')
    iv,lo,hi = w('interval',l,u),w('lb',l),w('ub',u)
    need(min(shadow,w('sts',l),iv,lo,hi)>=0,'negative global multiplier')
    result = {}
    bound = 52*a*shadow + 3*l*u*iv + 3*l*lo - 3*u*hi
    bound += ex*a*(52*gap-6*(comb(n,3)-cyclic(n)-106))
    for name, size, function in [('G', 5, masks), ('V', 1, vertices), ('P', 2, pairs)]:
        for j in range(min(size, n-a)+1):
            m = min(function(n, a, j, w))
            result[name+str(j)] = m
            bound += comb(a, size-j) * comb(n-a, j) * m
    result['T'] = min(triples(n, a, w))
    result['Y'] = min(profiles(n, a, w))
    result['B'] = min(blocks(n, a, w))
    bound += comb(n,3) * (result['T'] + result['Y'])
    result['U'] = min(sixes(n, a, w, forms))
    result['Z'] = min(volumes(n, a, w))
    bound += comb(n,6) * result['U']
    bound += comb(n,4) * min(0, result['B'] + result['Z'])
    need(used == set(values), 'unexpected keys: ' + str(set(values)-used))
    return result, bound


def target(n):
    return (comb(n,3)-cyclic(n)-1)*scale(n)


def verify(n, a, record):
    need(type(n) is int and n in DELTA, 'order')
    increment(n)
    need(type(record) is dict and set(record) == {'forms', 'order', 'active', 'minima', 'weights', 'lower'},
         'certificate fields')
    need(type(record['order']) is int and record['order'] == n, 'order parameter mismatch')
    need(type(record['active']) is type(a) and record['active'] == a, 'active parameter mismatch')
    need(type(record['lower']) is int and type(record['minima']) is dict and
         all(type(x) is int for x in record['minima'].values()), 'non-integer report')
    m, b = minima(n, a, record['weights'], record['forms'])
    need(b > target(n), 'insufficient bound')
    need(m == record['minima'] and b == record['lower'], 'incorrect reported data')
    return b


def load(n,a):
    return get(f'n{n}-a{a}')


def get(name):
    def unique(items):
        need(len(dict(items)) == len(items), 'duplicate key in input')
        return dict(items)
    return json.loads((ROOT / 'data' / f'{name}.json').read_text(encoding='utf-8'),
                      object_pairs_hook=unique)


if __name__ == '__main__':
    for n, a in CASES:
        b = verify(n, a, load(n, a))
        print(f'n={n} a={a}: {b} > {target(n)}, surplus = {b-target(n)}')
