"""Integer proof of the increment bound on a tetrahedron-free triple system.

See the paper for the three score tables U, J and P. The JSON keys are h, g, t. This module has no
dependence on the LP generator. It uses only Python's standard library.
"""
from functools import lru_cache
from itertools import combinations as choose, permutations
from math import comb, prod
import squares

def need(ok, what):
    if not ok:
        raise ValueError(what)

P = tuple(range(5))
S = tuple(range(6))
PAIRS = tuple(map(frozenset, choose(P,2)))
TRIPLES = tuple(map(frozenset, choose(S,3)))

@lru_cache(None)
def graphs():
    """Give each graph the least binary code among all its labellings."""
    label = {}
    for mask in range(1024):
        if mask in label:
            continue
        selected = [p for i,p in enumerate(PAIRS) if (mask>>i)&1]
        for perm in permutations(P):
            x = sum(1 << PAIRS.index(frozenset(perm[j] for j in p))
                    for p in selected)
            label[x] = mask
    need(len(label)==1024 and len(set(label.values()))==34,'graphs')
    return label


@lru_cache(None)
def six():
    """Incidences of the six complement links and data for the square tests."""
    data = squares.products(TRIPLES)
    rows = []
    for mask in squares.orbits(TRIPLES):
        bad = {t for j,t in enumerate(TRIPLES) if mask>>j&1}
        if any(not any(t.issubset(x) for t in bad) for x in choose(S,4)):
            continue
        links = []
        for v in S:
            others = [x for x in S if x != v]
            pairs = {frozenset(others.index(i) for i in t if i!=v)
                     for t in bad if v in t}
            z = sum(1<<j for j,p in enumerate(PAIRS) if p in pairs)
            links.append(graphs()[z])
        rows.append((len(bad),links,squares.local(mask,data)))
    need(len(rows)==964,'six-point types')
    return rows

def u_scores(v, w, forms):
    cols = []
    for row in forms:
        need(type(row) is list and len(row)==4, 'square row')
        t, kind, i, a = row
        need(type(i) is int and type(a) is list,'square fields')
        if kind == 'pair':
            need(i in (9,3) and i == len(a), 'pair dimension')
            cols.append([t]+a)
        else:
            need(kind == 'quad' and len(a) == 64, 'quad dimension')
            cols.append([t,i]+a)
    square = squares.evaluator(v,cols)
    for d,links,s in six():
        yield d*10**17 - sum(w('link',g) for g in links) - square(*s)

def g_scores(delta, prev, N, w):
    for d in range(prev, delta-1):
        m = comb(N,2)-d
        for g in set(graphs().values()):
            edges = {p for j,p in enumerate(PAIRS) if g>>j&1}
            complete = [
                sum(all(frozenset(e) in edges for e in choose(t,2))
                    for t in choose(P,r)) for r in range(6)
            ]
            if any(complete[delta-d+1:]):
                continue
            score = w('link',g)
            for x in P:
                score += w('deg',d,sum(x in p for p in edges))
            for j in (2,3,4):
                score += (j+1)*complete[j+1]*w('Z',d,j)
            for u in choose(P,3):
                inside = sum(p.issubset(u) for p in edges)
                outside = int(frozenset(P)-set(u) in edges)
                crossing = len(edges)-outside-inside
                x = 2*inside+(N-3)*crossing+2*comb(N-3,2)*outside
                score += (x-2*m)*w('cov',d,inside)
            yield score

def t_scores(delta, prev, N, w):
    for d in range(prev,delta-1):
        l = delta-d-1
        for t in range(N):
            score = -sum(comb(t,i)*comb(N-1-t,4-i)*w('deg',d,i)
                         for i in range(5))
            q,r = divmod(t,l)
            groups = (q+1,)*r + (q,)*(l-r)
            for j in (2,3,4):
                max_cliques = sum(prod(c) for c in choose(groups,j))
                score -= comb(N-1-j,4-j)*max_cliques*w('Z',d,j)
            yield score

def verify(data, n, delta, prev, cyc):
    need(type(data) is dict and set(data)==
         {'n','delta','previous','minima','forms','prices','lower'},
         'increment fields')
    for k,target in [('n',n),('delta',delta),('previous',prev)]:
        need(type(data[k]) is int and data[k]==target,'increment parameter')
    need(type(data['forms']) is list and type(data['prices']) is dict,
         'increment shapes')
    need(all(type(v) is int for v in data['prices'].values()),
         'increment prices')
    v,N = n-1,n-2
    used = set()
    @lru_cache(None)
    def w(*args):
        key = ':'.join(map(str,args))
        price = data['prices'].get(key,0)
        if key in data['prices']:
            used.add(key)
        if args[0]=='Z':
            need(price>=0,'negative clique multiplier')
        return price
    m = {'h':min(u_scores(v,w,data['forms'])),
         'g':min(g_scores(delta,prev,N,w)),
         't':min(t_scores(delta,prev,N,w))}
    need(used==set(data['prices']), 'unused prices')
    b = (m['h']+6*m['g'])*comb(v,6)+m['t']*v*N
    need(type(data['minima']) is dict and all(type(v) is int for v in data['minima'].values()) and
         m==data['minima'],'incorrect increment minima: '+str(m))
    need(type(data['lower']) is int and data['lower']==b,
         'incorrect increment report')
    need(b>(comb(v,3)-cyc+delta)*comb(v-3,3)*10**17, 'insufficient increment')
    return b
