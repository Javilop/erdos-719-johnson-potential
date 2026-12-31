"""Produce candidate slopes and directed prices. Verification is separate."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "ci"))
import potential as old


def proposals(path):
    raw = json.loads(path.read_bytes())
    s = int(path.stem.split("-")[-1])
    if isinstance(raw, list):
        W = raw
        F, A = old.curves(s), [0]*(s+1)
    else:
        W = raw["values"]
        F, A = old.new_curves(s, raw["slopes"], raw["crossing"])
    weights = dict(zip(combinations_with_replacement(range(s+1), 4), W, strict=True))
    for d, w in weights.items():
        h = old.candidate(d, weights, F)
        g = [[0]*4 for _ in range(4)]
        for i, j in combinations(range(4), 2):
            x, y = d[i], d[j]
            if x == 0:
                continue
            room = 2*old.K
            for u in range(1, min(2, x)+1):
                for v in range(1, min(2, y)+1):
                    alt = weights[old.drop(d, (i, u), (j, v))]
                    room = min(room, (alt - w - u*h[i] - v*h[j]) // min(u, v))
            g[j][i] = min(room, A[y])
            g[i][j] = min(room-g[j][i], A[x])
        yield (*h, *(g[i][j] for i in range(4) for j in range(4) if j != i))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--order27", type=Path)
    args = parser.parse_args()
    roots = [("base", ROOT/"data")]
    if args.order27:
        roots.append(("extra", args.order27/"data"))
    for scope, data in roots:
        dest = args.out / scope
        dest.mkdir(parents=True, exist_ok=True)
        for file in sorted(data.glob("potential*.json")):
            with (dest/(file.stem+".txt")).open("w", encoding="ascii", newline="\n") as out:
                for row in proposals(file):
                    out.write(" ".join(map(str, row))+"\n")
            print("Generated", scope, file.stem, flush=True)


if __name__ == "__main__":
    main()
