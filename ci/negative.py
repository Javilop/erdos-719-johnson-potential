"""Each failure must come from the integer checker, not an external process."""
from copy import deepcopy
from check import CASES, target, load, verify, need, get, DELTA, cyclic, extra
import clone
import potential


def rejects(n, a, base, modify, reason):
    trial = deepcopy(base)
    modify(trial)
    try:
        verify(n, a, trial)
    except ValueError as exc:
        need(str(exc).startswith(reason), f'unexpected failure for {a}: {exc}')
        return
    raise RuntimeError(f'corrupt certificate accepted for {a}')


def check(n, a):
    base = load(n, a)
    need(verify(n, a, base) > target(n), 'positive control')
    rejects(n, a, base, lambda t: t.update(active=0), 'active parameter mismatch')
    rejects(n, a, base, lambda t: t.update(lower=t['lower']+1), 'incorrect reported data')
    rejects(n, a, base, lambda t: t['minima'].update(T=t['minima']['T']+1), 'incorrect reported data')
    rejects(n, a, base, lambda t: t['weights'].update({'served:0:2': -1}), 'negative pair-service')
    rejects(n, a, base, lambda t: t['weights'].update({'bound:0:3': -1}), 'negative cap')
    rejects(n, a, base, lambda t: t['weights'].clear(), 'insufficient bound')
    rejects(n, a, base, lambda t: t['weights'].update({'C:2': 10**33}), 'insufficient bound')
    rejects(n, a, base, lambda t: t['weights'].update({'meet:2:44': 1}), 'unexpected keys')
    for name in ('mint', 'maxt'):
        key = f'{name}:4:1'
        rejects(n, a, base, lambda t: t['weights'].update({key: -1}), 'negative outside')
    rejects(n, a, base, lambda t: t['weights'].update({'sig:0:1': 10**33}), 'insufficient bound')
    rejects(n, a, base, lambda t: t['weights'].update({'rank:4': 10**33}), 'insufficient bound')
    rejects(n, a, base, lambda t: t['weights'].update({'n3:1:0:0:0': 10**33}), 'insufficient bound')


    rejects(n, a, base, lambda t: t.update(order=n+1), 'order parameter mismatch')
    rejects(n, a, base, lambda t: t.update(forms=[[-1,0,1,2]]), 'invalid square')
    rejects(n, a, base, lambda t: t.update(forms=[[1,5]+[0]*64]), 'invalid root')
    rejects(n, a, base, lambda t: t.update(forms=[[10**35]+[1]*9]), 'insufficient bound')
    rejects(n, a, base, lambda t: t.update(forms=[[10**35,0]+[1]*64]), 'insufficient bound')

    rejects(n,a,base,lambda t: t['weights'].update({f'extra:{extra(n,a)}':-1}),'conditional shadow')
    rejects(n,a,base,lambda t: t['weights'].update({'shadow:0':-1}),'negative global')
    rejects(n,a,base,lambda t: t['weights'].update({'rootcap:1:0':-1}),'negative four-point')
    rejects(n,a,base,lambda t: t['weights'].update({'meet:2:2':10**35}),'inconsistent pair')
    rejects(n,a,base,lambda t: t['weights'].update({'meet:2:2':0.5}),'expected integer')


def test_malformed(fn, expected):
    try:
        fn()
    except ValueError as exc:
        need(str(exc).startswith(expected), f'wrong validation error: {exc}')
        return
    raise RuntimeError(f'malformed certificate passed: {expected}')


def other_controls():
    cap = 12
    W = list(potential.weights(cap).values())
    invalid = W.copy()
    invalid[1] = invalid[0]
    test_malformed(lambda: potential.check(cap,invalid),'transfer inequality')
    test_malformed(lambda: potential.check(cap,W[:-1]),'weight table')
    invalid[0] = -1
    test_malformed(lambda: potential.check(cap,invalid),'weight table')
    wild = get('potential-26-16')
    def extended():
        potential.check(16,wild['values'],wild['slopes'],wild['crossing'])
    extended()
    wild['slopes'][0][0] = -1
    test_malformed(extended,'curve step')
    wild['slopes'][0].pop()
    test_malformed(extended,'curve entries')
    wild['slopes'].pop()
    test_malformed(extended,'curve rows')
    print('Six corrupted potential tables rejected.')
    for n in DELTA:
        z = get(f'increment-{n}')
        def validate():
            clone.verify(z,n,DELTA[n]-1,DELTA.get(n-1,140),cyclic(n))
        validate()
        z['lower'] += 1
        test_malformed(validate,'incorrect increment report')
        z['lower'] -= 1
        z['minima']['h'] += 1
        test_malformed(validate,'incorrect increment minima')
        z['minima']['h'] -= 1
        z['prices'][next(k for k in z['prices'] if k.startswith('Z:'))] = -1
        test_malformed(validate,'negative clique')
        print(f'n={n}: three corrupted increment certificates rejected.')


if __name__ == '__main__':
    other_controls()
    for n, a in CASES:
        if a not in (14,n):
            continue
        check(n, a)
        print(f'n={n} a={a} passed and 23 corrupt certificates were rejected.')
