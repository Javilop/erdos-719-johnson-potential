"""Check the finite hypotheses of Johnson.johnson using integer arithmetic.

Consumes the W tables and untrusted text files of candidate h and gamma.
No imports from the proposer, original arithmetic checker or Lean implementation.
"""
from fractions import Fraction
from hashlib import sha256
from itertools import accumulate, combinations_with_replacement
from math import comb
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
K = 10**14
SLOTS = range(4)
ARCS = [(i, j) for i in SLOTS for j in SLOTS if j != i]


def insist(ok, where):
    if not ok:
        raise ValueError(where)


def unique(pairs):
    out = dict(pairs)
    insist(len(out) == len(pairs), "duplicate input key")
    return out


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def constants(table, s):
    # The recurrence defines auxiliary prices. The verification below also
    # works for any common curves and caps of the indicated shapes.
    b = [Fraction(1)]
    for j in range(1, 4*s+1):
        m = 3*j*max(0, j-4)
        b.append((4+m*b[-1])/(4*j+4+m))
    P = [[0]*(3*s+1)]
    A = [0]
    simple = type(table) is list
    if not simple:
        insist(set(table) == {"values", "crossing", "slopes"} and
               type(table["crossing"]) is bool and len(table["slopes"]) == s,
               "curve inputs")
    for x in range(1, s+1):
        if simple:
            increments = list(accumulate(
                (int(K*(Fraction(3, 4)+Fraction(x, t))*(b[t-1]-b[t]))
                 for t in range(x+1, x+3*s+1)), min))
        else:
            increments = table["slopes"][x-1]
        insist(len(increments) == 3*s and
               all(type(z) is int and z >= 0 for z in increments), "curve shape")
        P.append(list(accumulate(increments, initial=0)))
        t = 4*x
        z = K * Fraction(2*(t+1), 33) * (b[t]-2*b[t-1]+b[t-2])
        A.append(0 if simple or not table["crossing"] else z.numerator//z.denominator)
        insist(A[-1] >= 0, "negative cap")
    return P, A


def test(d, prices, W, P, A):
    # Four h entries, followed by the twelve ordered gamma entries in ARCS.
    if len(prices) != 16:
        raise ValueError("witness shape")
    h = prices[:4]
    g = dict(zip(ARCS, prices[4:], strict=True))
    D = sum(d)
    w = W[d]
    rhs = 2*K
    nloss = ndual = 0
    for i, x in enumerate(d):
        insist(h[i] >= 0, "negative slope")
        if x:
            star = max(v-h[i]*y for y, v in enumerate(P[x]))
            ndual += len(P[x])
            rhs += 2*x*(P[x][D-x]-star)
    for i, j in ARCS:
        x, y = d[i], d[j]
        if x and y:
            insist(0 <= g[i,j] <= A[x], "gamma cap")
        else:
            insist(g[i,j] == 0, "zero entry")
        for a in range(min(2, x)+1):
            for b in range(min(2, y)+1):
                prev = list(d)
                prev[i] -= a
                prev[j] -= b
                lhs = a*h[i] + b*h[j] + min(a,b)*(g[i,j]+g[j,i])
                if lhs > W[tuple(sorted(prev))] - w:
                    raise ValueError("drop")
                nloss += 1
        m = min(x,y)
        net_ij = A[x]*(m-1) - (A[x]-g[i,j])*(x-1) - h[i]
        net_ji = A[y]*(m-1) - (A[y]-g[j,i])*(y-1) - h[j]
        rhs -= m*max(0, -net_ij-net_ji)
    gap = rhs - 2*(1+D)*w
    insist(gap >= 0, "transfer")
    return nloss, ndual, gap


def reject(reason, *args):
    try:
        test(*args)
    except ValueError as exc:
        if str(exc) == reason:
            return
        raise
    raise ValueError("accepted corruption at " + reason)


def verify(file, witness):
    s = int(file.stem.split("-")[-1])
    table = read(file)
    vals = table if type(table) is list else table["values"]
    insist(len(vals) == comb(s+4, 4) and all(type(w) is int and 0 <= w <= K for w in vals),
           "W bounds")
    P, A = constants(table, s)
    W = dict(zip(combinations_with_replacement(range(s+1), 4), vals, strict=True))
    loss = dual = controls = 0
    minimum = None
    with witness.open("r", encoding="ascii") as f:
        for d, line in zip(W, f, strict=True):
            row = list(map(int, line.split()))
            try:
                l, u, gap = test(d, row, W, P, A)
            except ValueError as exc:
                raise ValueError((file.name, d, str(exc))) from exc
            loss += l
            dual += u
            minimum = gap if minimum is None else min(minimum, gap)
            if d == (0, 0, 0, 0):
                reject("transfer", d, row, {d: K+1}, P, A)
                controls += 1
            if d == (1, 1, 1, 1):
                wrong = row.copy()
                wrong[0] = 2*K
                reject("drop", d, wrong, W, P, A)
                wrong = row.copy()
                wrong[4] = A[1]+1
                reject("gamma cap", d, wrong, W, P, A)
                controls += 2
    insist(controls == 3, "missing controls")
    print(file.stem, len(W), loss, dual, minimum, sha256(witness.read_bytes()).hexdigest(),
          flush=True)
    return len(W), loss, dual, controls


def audit(data, names, proof):
    # Check every active count. A case at the endpoint of the mixture may
    # have a zero coefficient for W1, in which case that table is unnecessary.
    required = set()
    for n in names:
        for a in range(14, n+1):
            obj = read(data / f"n{n}-a{a}.json")
            insist((obj["order"], obj["active"]) == (n, a), "case identity")
            q = next(q for q in (16,20,22,26,28)
                     if a <= q + (q == 16))
            mix = obj["weights"].get(f"hybrid:{q}", 0)
            insist(type(mix) is int and 0 <= mix <= 10**9, "coefficient")
            if mix == 10**9:
                continue
            s = max(a, min(q,22))-4
            insist(s >= a-4, "degree cap")
            suffix = ""
            if n == 26 and 18 <= a <= 25:
                suffix = "-26"
            if n == 27 and a >= 18:
                suffix = "-27-21" if a == 21 else "-27"
            required.add(f"potential{suffix}-{s}.json")
    files = sorted(data.glob("potential*.json"))
    insist(required == {f.name for f in files}, "table selection")
    totals = [0]*4
    for file in files:
        r = verify(file, proof/(file.stem+".txt"))
        totals = [x+y for x, y in zip(totals, r)]
    print("PASS", names, "tables", len(files), "profiles, drops, dual nodes, controls", *totals)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("proof", type=Path)
    parser.add_argument("--order27", type=Path)
    args = parser.parse_args()
    audit(HERE.parent/"data", (25, 26), args.proof/"base")
    if args.order27:
        for line in (HERE/"order27.sha256").read_text().splitlines():
            digest, name = line.split()
            insist(sha256((args.order27/name).read_bytes()).hexdigest() == digest, name)
        audit(args.order27/"data", (27,), args.proof/"extra")


if __name__ == "__main__":
    main()
