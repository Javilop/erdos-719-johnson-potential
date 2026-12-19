"""Exact local checks for a Johnson-neighbourhood packing potential.

Each file gives W in lexicographic order of its sorted four-tuples.
The candidate prices may be selected in any way. The last two tests of
the loop verify both potential inequalities with integer arithmetic.
"""
from functools import lru_cache
from itertools import combinations as choose, combinations_with_replacement as multi, product
from pathlib import Path
from fractions import Fraction
import json

K = 10**14
DATA = Path(__file__).resolve().parents[1] / 'data'


def need(test, message):
    if not test:
        raise ValueError(message)


def curves(cap):
    """Integer nodes F_x(j) from the recurrence in the article."""
    y = [Fraction(1)]
    for i in range(1, 4*cap+1):
        m = 3*i*max(i-4,0)
        y.append((4+m*y[-1])/(4*(i+1)+m))
    curves = {}
    for x in range(1,cap+1):
        vals = [0]
        for j in range(1,3*cap+1):
            t = x+j
            step = int(K*Fraction(3*t+4*x,4*t)*(y[t-1]-y[t]))
            if len(vals)>1:
                step = min(step,vals[-1]-vals[-2])
            vals.append(vals[-1]+step)
        curves[x] = vals
    return curves


def drop(d,*items):
    q = list(d)
    for i,t in items:
        q[i] -= t
    return tuple(sorted(q))


def losses(d):
    """All allowed losses of total size at least two."""
    for i,x in enumerate(d):
        if x>=2:
            yield ((i,2),)
    for i,j in choose(range(4),2):
        for a,b in product(range(1,min(2,d[i])+1),range(1,min(2,d[j])+1)):
            yield ((i,a),(j,b))


def candidate(d,W,F):
    """Recover prices from the table, clipping them to meet the loss caps."""
    h = {}
    for i,x in enumerate(d):
        if not x:
            continue
        cross = sum(min(y,x) for y in d)-x
        j = max(1,(cross+x-1)//x)
        h[x] = min(W[drop(d,(i,1))]-W[d], F[x][j]-F[x][j-1])
    for eps in losses(d):
        room = W[drop(d,*eps)]-W[d]
        need(room>=0,'nonmonotone weight')
        cost = sum(a*h[d[i]] for i,a in eps)
        if cost>room:
            for x in {d[i] for i,a in eps}:
                h[x] = h[x]*room//cost
    return tuple(h.get(x,0) for x in d)


def new_curves(cap, rows, crossing):
    """Integer increments indexed first by the distinguished degree."""
    need(type(rows) is list and len(rows)==cap,'curve rows')
    F = {}
    for x,row in enumerate(rows,1):
        need(type(row) is list and len(row)==3*cap,'curve entries')
        ys = [0]
        for j in row:
            need(type(j) is int and j>=0,'curve step')
            ys.append(ys[-1]+j)
        F[x] = ys
    y = [Fraction(1)]
    for j in range(1,4*cap+1):
        c = 3*j*max(0,j-4)
        y.append((4+c*y[-1])/(4*(j+1)+c))
    A = [0]
    for j in range(4,4*cap+1,4):
        z = int(K*Fraction(2*(j+1),33)*(y[j-2]-2*y[j-1]+y[j]))
        need(z>=0,'crossing rate')
        A.append(z if crossing else 0)
    return F,A


def bridge(x,y,room,A):
    """Optimal split of the room between the two directed bridge prices."""
    hi = min(A[y], room)
    lo = min(A[x], room-hi)
    need(0<=hi and 0<=lo and hi+lo<=room,'bridge room')
    return (lo+hi)*(x-1)-(A[y]-hi)*(y-x)


def check(cap,values,rows=None,crossing=False):
    tuples = list(multi(range(cap+1),4))
    need(type(values) is list and len(values)==len(tuples) and
         all(type(x) is int and 0<=x<=K for x in values), 'weight table')
    W = dict(zip(tuples,values))
    if rows is None:
        F,A = curves(cap), [0]*(cap+1)
    else:
        F,A = new_curves(cap,rows,crossing)
    for d,w in W.items():
        h = candidate(d,W,F)
        need(min(h)>=0,'negative slope')
        total = K
        for i,j in choose(range(4),2):
            x,y = d[i],d[j]
            room = 2*K
            for a in range(min(2,d[i])+1):
                for b in range(min(2,d[j])+1):
                    predecessor = drop(d,(i,a),(j,b))
                    slack = W[predecessor]-w-a*h[i]-b*h[j]
                    need(slack>=0,'loss condition')
                    if a and b:
                        room = min(room,slack//min(a,b))
            if x:
                total -= x*max(0,h[i]+h[j]-bridge(x,y,room,A))
        for i,x in enumerate(d):
            if not x:
                continue
            star = max(y-j*h[i] for j,y in enumerate(F[x]))
            total += x*(F[x][sum(d)-x]-star)
        need(total>=(1+sum(d))*w,'transfer inequality')
    return W


@lru_cache(maxsize=3)
def weights(cap,variant=''):
    rec = json.loads((DATA / f'potential{variant}-{cap}.json').read_text())
    if not variant:
        return check(cap,rec)
    need(type(rec) is dict and set(rec)=={'crossing','slopes','values'},'potential fields')
    need(type(rec['crossing']) is bool,'bridge parameter')
    return check(cap,rec['values'],rec['slopes'],rec['crossing'])
