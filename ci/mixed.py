"""Second arithmetic check of the Johnson potential and its use in B.

Reuses the original curve and slope candidates and the residual table.
Recomputes the transfer inequalities and mixed minima at orders 25 and 26.
Use ordinary Python without -O.
"""
from functools import lru_cache
from itertools import combinations as sets, combinations_with_replacement as multis
from math import comb as C
from pathlib import Path
import json
import hashlib

if not __debug__:
    raise SystemExit('enable assertions')
ROOT=Path(__file__).resolve().parents[1]
for name,digest in [
        ('potential','9949e60438ea065e02fd2f1b45a39893f7d1b9da6fb35e75018d3c57445831ee'),
        ('residual','9fdd14a8a6eb5e7336d007b7c925d72fcdb4e107303d74d83e2da7d44885c6a9')]:
    assert hashlib.sha256((ROOT/'ci'/(name+'.py')).read_bytes()).hexdigest()==digest
import potential, residual

K=10**14
S=10**9
assert potential.K==residual.K==K
counts={}
@lru_cache(None)
def verify_W1(folder,s,variant):
    name=f'potential{variant}-{s}.json'
    raw=json.loads((folder/name).read_text())
    if variant:
        F,A=potential.new_curves(s,raw['slopes'],raw['crossing'])
        raw=raw['values']
    else:
        F,A=potential.curves(s), [0]*(s+1)
    assert len(raw)==C(s+4,4) and all(0<=v<=K and type(v)==int for v in raw)
    assert min(A)>=0 and all(len(F[d])==3*s+1 for d in range(1,s+1))
    W=dict(zip(multis(range(s+1),4),raw))
    for p,w in W.items():
        h=potential.candidate(p,W,F)
        assert len(h)==4 and min(h)>=0
        D=sum(p)
        rhs=K
        for d,r in zip(p,h):
            if d:
                star=max(value-r*j for j,value in enumerate(F[d]))
                rhs+=d*(F[d][D-d]-star)
        for i,j in sets(range(4),2):
            x,y=p[i],p[j]
            gap=[]
            for u in range(min(2,x)+1):
                for v in range(min(2,y)+1):
                    q=list(p)
                    q[i]-=u
                    q[j]-=v
                    gap.append((W[tuple(sorted(q))]-w-h[i]*u-h[j]*v,min(u,v)))
            if x:
                room=min(g//r for g,r in gap if r)
                high=min(room,A[y])
                low=min(room-high,A[x])
                assert 0<=high<=A[y] and 0<=low<=A[x]
                zij=A[x]*(x-1)-(A[x]-low)*(x-1)
                zji=A[y]*(x-1)-(A[y]-high)*(y-1)
                rhs-=x*max(0,h[i]+h[j]-zij-zji)
            else:
                low=high=0
            assert all(g>=(high+low)*r for g,r in gap)
        assert rhs>=(1+D)*w
    counts[name]=len(W)
    return W


def run(n,a):
    assert n in (25,26) and 14<=a<=n
    folder=ROOT/'data'
    rec=json.loads((folder/f'n{n}-a{a}.json').read_text())
    assert (n,a)==(rec['order'],rec['active'])
    q=16 if a<=17 else 20 if a<=20 else 22 if a<=22 else 26
    N=max(a,q)
    s=max(a,min(q,22))-4
    price={}
    for key,value in rec['weights'].items():
        name,*idx=key.split(':')
        price[name,*map(int,idx)]=value
    def w(*args):return price.get(args,0)
    theta=w('hybrid',q)
    assert 0<=theta<=S
    variant=''
    if n==26 and 18<=a<=25:variant='-26'
    W=verify_W1(folder,s,variant)
    R=residual.weights(N,q)
    assert len(R)==C(N,4) and min(R.values())>=0
    A={25:100,26:111}[n]
    ell={25:454,26:535}[n]
    L=C(n-3,2)*10**15
    win={}
    reds=[(k,w(*k)) for k in price if k[0] in ('densepoint','book')]
    for prof in multis(range(2,a-2),4):
        p=tuple(c-1 for c in prof)
        d=sum(p)
        fixes=[-(n-4)*w('F'),8*(n-5)*A*w('sts',ell),36*(n-5)*A*w('mc',ell)]
        fixes.extend([sum(w('C',x) for x in prof),sum(w('meet',x,y) for x,y in sets(prof,2)),w('rank',d),
                      -sum(w('mint',d,i) for i in range(1,min(prof))),
                       sum(w('maxt',d,i) for i in range(1,max(prof)))])
        red=0
        for (r,k,b),u in reds:
            # At one vertex of the tetrahedron all but its opposite face occur.
            j=sum(x>=k for x in prof)
            t=2 if r=='densepoint' else 3
            red+=u*(10 if t==2 else 3)*sum(j-(x>=k)>=t for x in prof)
        fixes.append(red)
        for l,name in ((theta,'mixed'),(S,'R'),(0,'W')):
            q0,r0=divmod(3*L*((S-l)*W[p]+l*R[p]),S*K)
            point=(sum(fixes)+q0,prof,q0,W[p],R[p],fixes,r0)
            if name not in win or point<win[name]:win[name]=point
    assert win['mixed'][0]==rec['minima']['B'],(n,a,win,rec['minima'])
    computed=rec['lower']
    m=rec['minima']
    z=m['Z']
    u,v,j = ((n+2-i)//3 for i in range(3))
    cyclic = u*v*j + C(u,2)*v + C(v,2)*j + C(j,2)*u
    target = C(n,3)-cyclic-1
    assert target == {25:959,26:1087}[n]
    def excess(name):
        return (computed-target*L+
          C(n,4)*(min(0,win[name][0]+z)-min(0,m['B']+z)))
    assert excess('mixed')>0
    print(n,a,'theta',theta,'B',m['B'],'mixed',excess('mixed'),'W1 only',excess('W'),'W2 only',excess('R'),flush=True)
    return dict(n=n,a=a,N=N,q=q,s=s,raw=theta,winners=win,Z=z,
                slacks={k:excess(k) for k in win},profiles=C(a-1,4))


if __name__=='__main__':
    data=[run(n,a) for n in (25,26) for a in range(14,n+1)]
    assert len(data)==25
    print('PASS',len(data),'B minima.',sum(r['profiles'] for r in data),
          'B profiles and',sum(counts.values()),'potential profiles (including repeated files)')
    print('W1 alone sufficient with original other coefficients',[(r['n'],r['a']) for r in data if r['slacks']['W']>0])
    print('W2 alone sufficient with original other coefficients',[(r['n'],r['a']) for r in data if r['slacks']['R']>0])
