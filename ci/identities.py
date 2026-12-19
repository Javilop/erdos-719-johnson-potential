"""Independent double counts on examples, and tests of the sampling argument."""
from collections import Counter
from itertools import combinations as choose, combinations_with_replacement as multi
from math import comb, prod
from random import Random

from check import incidence, cyclic as lower_bound, need
from itertools import permutations
import squares


def subs(s, k):
    return [frozenset(t) for t in choose(sorted(s), k)]


def setup(n):
    global N, V, P, T, B, U, PAIRS, FACES
    N = n
    V = frozenset(range(N))
    P, T, B, U = [subs(V, k) for k in range(2, 6)]
    pairs, triples = {p: p for p in P}, {t: t for t in T}
    PAIRS = {t: [pairs[q] for q in subs(t, 2)] for t in T + U}
    FACES = {b: frozenset(triples[t] for t in subs(b, 3)) for b in B + U}


def six_sets():
    # Visit six-sets as needed instead of storing millions of triples.
    return (frozenset(s) for s in choose(range(N), 6))


def cyclic():
    def ok(t):
        sizes = Counter(x % 3 for x in t)
        return len(sizes) == 3 or any(sizes[i] == 2 and sizes[(i+1) % 3] == 1 for i in range(3))
    h = set(filter(ok, T))
    need(len(h) == lower_bound(N) and not any(FACES[b] <= h for b in B), 'cyclic lower bound')
    return h


def twenty_six():
    starts = [[0,1,2,21],[0,1,5,23],[0,2,4,11],[0,4,8,18],[0,2,6,17],
              [0,2,10,19],[0,1,3,17],[0,1,8,19],[0,1,6,18],[0,1,11,14],
              [0,1,4,12],[0,5,10,18],[0,1,9,25],[0,1,10,15],[0,5,11,25],
              [0,2,14,20],[0,2,13,18],[0,2,15,25],[0,2,8,12],[0,2,5,22],
              [0,1,7,22],[0,1,13,16],[0,3,6,19],[0,3,9,18],[0,3,21,25],
              [0,4,9,13]]
    blocks = {frozenset(25 if x == 25 else (x+k) % 25 for x in b)
              for b in starts for k in range(25)}
    need(len(blocks) == 650, 'twenty-six-point blocks')
    need(Counter(t for b in blocks for t in subs(b,3)) == Counter(subs(range(26),3)),
         'twenty-six-point Steiner system')
    triples = [b-{25} for b in blocks if 25 in b]
    need(Counter(p for t in triples for p in subs(t,2)) == Counter(subs(range(25),2)),
         'twenty-five-point Steiner triple system')


def twenty():
    # A different construction suffices to check existence, but use the one in the paper.
    vertices = [(x, y) for x in range(3) for y in range(3)]
    def translate(points, p):
        return frozenset(((x+p[0]) % 3, (y+p[1]) % 3) for x, y in points)
    base = set()
    for p in vertices:
        for x, y in ((1, 0), (0, 1), (1, 1), (1, 2)):
            line = translate([(0, 0), (x, y), (-x, -y)], p)
            base.add(line | {(3, 3)})
        for r in (1, 2):
            circle = [(x, y) for x, y in vertices if (x*x+y*y) % 3 == r]
            base.add(translate(circle, p))
    need(len(base) == 30, 'ten-point blocks')
    pts = vertices + [(3, 3)]
    need(Counter(t for b in base for t in subs(b, 3)) == Counter(subs(pts, 3)),
         'ten-point Steiner system')
    blocks = {frozenset((x, i) for x in pair for i in (0, 1)) for pair in choose(pts, 2)}
    for b in base:
        for j in range(16):
            if j.bit_count() % 2 == 0:
                blocks.add(frozenset((x, j >> i & 1) for i, x in enumerate(sorted(b))))
    pairs = [(x, i) for x in pts for i in (0, 1)]
    need(len(blocks) == 285, 'twenty-point blocks')
    need(Counter(t for b in blocks for t in subs(b, 3)) == Counter(subs(pairs, 3)),
         'twenty-point Steiner system')


def twenty_two():
    starts = [[0,7,14,21],[0,1,3,21],[0,4,12,21],[0,5,11,21],[0,1,4,10],[0,1,15,18],[0,2,8,14],[0,2,6,10],[0,1,7,12],[0,1,2,17],[0,1,5,8],[0,1,6,14],[0,1,13,19],[0,1,9,11],[0,3,8,12],[0,3,10,13],[0,2,5,7],[0,2,4,11],[0,4,9,14]]
    blocks = {frozenset(21 if x == 21 else (x+k) % 21 for x in b)
              for b in starts for k in range(21)}
    need(len(blocks) == 385, 'twenty-two-point blocks')
    need(Counter(t for b in blocks for t in subs(b,3)) == Counter(subs(range(22),3)),
         'twenty-two-point Steiner system')


def sampling():
    twenty_two()
    twenty_six()
    twenty()
    labels = list(range(16))
    affine = [b for b in subs(labels, 4) if xor4(*b) == 0]
    need(Counter(t for b in affine for t in subs(b, 3)) == Counter(subs(labels, 3)),
         'sixteen-point Steiner system')


def xor4(x, y, z, t):
    return x ^ y ^ z ^ t


def random_example(a, seed):
    rng = Random(seed)
    h = {t for t in T if rng.randrange(100) < 70}
    marked = set(range(a, N))
    for b in B:
        if b & marked and FACES[b] <= h:
            h.remove(next(t for t in subs(b, 3) if t & marked))
    return h


def identities(h, a):
    """The examples need not be counterexamples. Use actual degrees in the cap identity."""
    marked = set(range(a, N))
    blocks = [b for b in B if FACES[b] <= h]
    need(all(b.isdisjoint(marked) for b in blocks), 'marked vertex')
    c = Counter(t for b in blocks for t in FACES[b])
    holes = set(T) - h
    av = Counter(p for t in holes for p in PAIRS[t])
    dv = Counter(x for t in holes for x in t)
    need(sum(c.values()) == 4*len(blocks), 'incidence')
    for p in P:
        x, y = p
        total = sum(av[q] for t in T if p <= t for q in PAIRS[t])
        need(total == (N-4)*av[p] + 2*(dv[x]+dv[y]), 'pair neighbourhood')
    for p in P:
        x = sum(p | {z} in holes for z in V-p-marked)
        for t in h:
            if p <= t and c[t]:
                need(not (p & marked) and c[t] <= a-3-x,'active completion bound')
    all_sides = Counter()
    for b in blocks:
        for t,u in choose(FACES[b],2):
            z = av[t&u]
            need(z <= N-3-max(c[t],c[u]), 'meeting bound')
            all_sides[c[t],z] += 1
            all_sides[c[u],z] += 1
    sides = Counter()
    for t in h:
        for p in PAIRS[t]:
            sides[c[t],av[p]] += c[t]
    need(sides==all_sides,'meeting multiplicities')

    inc = Counter()
    sts = cross = disjoint = 0
    for s in six_sets():
        local = {t for t in subs(s,3) if t in holes}
        idx = {x:i for i,x in enumerate(sorted(s))}
        local = {frozenset(idx[x] for x in t) for t in local}
        d,x,y,r = incidence(local,N)
        disjoint += d
        sts += x
        cross += y
        for i,j,z in r:
            inc[i,j] += z
    need(sum(y*y for y in dv.values())-2*len(holes)-2*sum(comb(t,2) for t in av.values())
         + disjoint == len(holes)**2,'square of total holes')
    need(sts == -2*(N-5)*sum(dv[x] for b in blocks for x in b),'link count')
    need(cross == sum(comb(z,2)*y for (_,z),y in sides.items()),'cross identity')
    check_inc = Counter()
    for b in B:
        for x in b:
            j = int(b-{x} in holes)
            i = len(FACES[b] & holes)-j
            check_inc[i,j] += (N-4)*(N-5)*dv[x]
    need(inc==check_inc,'rooted degree identity')

    stored = set(blocks)
    by_block, by_six = Counter(), Counter()
    for b in blocks:
        counts = {x: sum((f | {x}) in stored for f in FACES[b]) for x in V-b}
        need(all(counts[x] == 0 for x in marked), 'marked completions')
        need(set(counts.values()) <= {0, 1, 2, 4}, 'outside values')
        incident = [c[f]-1 for f in FACES[b]]
        u = Counter(counts.values())
        need(sum(incident) == sum(counts.values()), 'total extensions')
        need(u[4] <= min(incident) <= max(incident) <= N-4-u[0], 'extension limits')
        for i, j in multi((0, 1, 2, 4), 2):
            by_block[i, j] += comb(u[i], 2) if i == j else u[i]*u[j]
    extensions = Counter()
    marks = Counter()
    for s in six_sets():
        for x in s:
            extensions[s-{x}] += 1
        for pair in subs(s, 2):
            count = sum(pair | {x} in holes for x in s-pair)
            marks[pair, count] += 1
        l = [b for b in subs(s, 4) if b in stored]
        for b in l:
            i, j = sorted(sum(x not in t for t in l)-1 for x in s-b)
            by_six[i, j] += 1
    need(extensions == Counter({u: N-5 for u in U}), 'five-set multiplicities')
    for pair in P:
        for i in range(5):
            need(marks[pair, i] == comb(av[pair], i) * comb(N-2-av[pair], 4-i),
                 'six-set pair frequencies')
    need(sum(sum(b <= u for b in subs(u, 4) if b in stored) for u in U)
         == (N-4)*len(blocks), 'block count on five-sets')
    need(by_block == by_six, 'signature incidence')

    balance, pairs, degrees, stars = (Counter() for _ in range(4))
    for u in U:
        m = FACES[u] & holes
        for x in u:
            r = len((u-{x}) & marked)
            count = sum(x not in t for t in m)
            balance[r, count] += N-a-r if x not in marked else -(a-4+r)
            link = [t for t in m if x in t]
            for t in link:
                degrees[x, len((t-{x}) & marked)] += 1
            for t, t1 in choose(link, 2):
                k, l = sorted(len((v-{x}) & marked) for v in (t,t1))
                stars[x, k, l] += N-4 if len(t & t1) == 1 else 1
        for p in PAIRS[u]:
            v = u-p
            miss = {x for x in v if p | {x} in holes}
            pairs[p, len(v & marked), len(miss-marked), len(miss & marked)] += 1
    need(not any(balance.values()), 'extension balance')

    for p in P:
        x = sum(1 for v in V-p-marked if p | {v} in holes)
        y = av[p]-x
        r = len(p & marked)
        for marked_third, population, omitted in ((0, a-2+r, x), (1, N-a-r, y)):
            tot = sum(p <= t and bool((t-p) & marked) == marked_third for t in h)
            need(tot == population-omitted, 'coloured pair counts')
        for l in range(4):
            for i in range(4-l):
                for j in range(l+1):
                    n = comb(x,i)*comb(a-2+r-x,3-l-i)*comb(y,j)*comb(N-a-r-y,l-j)
                    need(pairs[p,l,i,j] == n, 'pair extension')
    for x in V:
        d = Counter(len((t-{x}) & marked) for t in holes if x in t)
        for i in range(3):
            need(degrees[x,i] == comb(N-3,2)*d[i], 'degree')
            for j in range(i,3):
                n = comb(d[i],2) if i == j else d[i]*d[j]
                need(stars[x,i,j] == (N-4)*n, 'pairs at a vertex')
    extensions = {t: {x: sum(p | {x} in holes for p in PAIRS[t]) for x in V-t} for t in T}
    for t in T:
        s = sum(av[p] for p in PAIRS[t])
        d = Counter(extensions[t].values())
        need(sum(i*k for i, k in d.items()) == s - 3*(t in holes), 'profile sum')
        if t in h:
            need(d[0] == c[t] and max(av[p] for p in PAIRS[t]) <= N-3-c[t] <= s,
                 'profile degree bounds')
    for length, outer in [(2,U), (3,six_sets())]:
        direct, by_profile = Counter(), Counter()
        for u in outer:
            for t in (FACES[u] if length == 2 else subs(u,3)):
                seq = tuple(sorted(extensions[t][x] for x in u-t))
                direct[t in holes, seq] += 1
        for t in T:
            d = Counter(extensions[t].values())
            for seq in multi(range(4), length):
                by_profile[t in holes, seq] += prod(comb(d[i], seq.count(i)) for i in range(4))
        need(direct == by_profile, 'multiple outside points')


def squares_check(n, seed):
    """Expand actual sums of squares and compare with six-set scores."""
    rng = Random(seed)
    v = set(range(n))
    holes = {t for t in subs(v,3) if rng.random() < 0.41}
    even = [rng.randrange(-9,10) for _ in range(9)]
    odd = [rng.randrange(-9,10) for _ in range(3)]
    four = [[rng.randrange(-9,10) for _ in range(64)] for _ in range(5)]
    forms = [[3]+even, [5]+odd] + [[2*j+1,j]+r for j,r in enumerate(four)]
    total = 0
    for p in subs(v,2):
        u,w = sorted(p)
        e = o = 0
        for q in subs(v-p,2):
            i = sum((p | {x}) in holes for x in q)
            a,b = int((q | {u}) in holes), int((q | {w}) in holes)
            e += even[3*i+a+b]
            o += (a-b)*odd[i]
        total += (n-4)*(n-5)*(3*e**2+5*o**2)
    for order in permutations(v,4):
        b = frozenset(order)
        labels = [int(b-{x} in holes) for x in order]
        j = sum(labels)
        if labels != [1]*j+[0]*(4-j):
            continue
        x = 0
        for u in v-b:
            bits = [int(frozenset((a,c,u)) in holes) for a,c in choose(order,2)]
            x += four[j][int(''.join(map(str,reversed(bits))),2)]
        total += (n-5)*(2*j+1)*x**2
    triples = subs(range(6),3)
    tests = squares.products(triples)
    score = squares.evaluator(n,forms)
    local_sum = 0
    for subset in choose(sorted(v),6):
        def mask(points):
            return sum(1 << i for i,t in enumerate(triples)
                       if frozenset(points[j] for j in t) in holes)
        value = score(*squares.local(mask(subset),tests))
        local_sum += value
        relabel = list(subset)
        rng.shuffle(relabel)
        need(score(*squares.local(mask(relabel),tests)) == value, 'invariance')
    need(total == local_sum and total >= 0, 'square identity')


def graph_test(n,seed):
    """Expand each link-graph covariance term and each degree frequency."""
    rng = Random(seed)
    P = set(range(n))
    all_pairs = subs(P,2)
    E = {p for p in all_pairs if rng.random() < 0.6}
    D = Counter(x for p in E for x in p)
    by_degrees = Counter()
    for x in P:
        for i in range(5):
            by_degrees[i] += comb(D[x],i)*comb(n-1-D[x],4-i)
    by_sets = Counter()
    cov = Counter()
    cliques = Counter()
    for g in subs(P,5):
        e = {p for p in subs(g,2) if p in E}
        by_sets.update(sum(x in p for p in e) for x in g)
        for u in subs(g,3):
            i = sum(p<=u for p in e)
            z = int(g-u in e)
            t = len(e)-i-z
            cov[i] += 2*i+(n-3)*t+2*comb(n-3,2)*z-2*len(E)
        for j in (2,3,4):
            cliques[j] += (j+1)*sum(all(p in e for p in subs(a,2)) for a in subs(g,j+1))
    need(by_degrees==by_sets and not any(cov.values()), 'complement-link data')
    for j in (2,3,4):
        total = 0
        for x in P:
            neighbors = {y for y in P-{x} if frozenset((x,y)) in E}
            total += sum(all(p in E for p in subs(a,2)) for a in subs(neighbors,j))
        need(cliques[j]==total*comb(n-1-j,4-j),'clique neighborhoods')


def examples(n):
    setup(n)
    identities(cyclic(), n)
    identities(random_example(n-1,n*103), n-1)
    identities(random_example(n-3,n*107), n-3)
    print(f'Order {n} passed the incidence checks.')


if __name__ == '__main__':
    sampling()
    print('All four Steiner quadruple systems passed.')
    for n in (6,7,8,9):
        squares_check(n,1229*n)
        graph_test(n+3,1225*n)
    print('Four square expansions and four complement-link tests passed.')
    for n in (7,9,11,12):
        examples(n)
