# A neighbourhood potential for tetrahedron packings

Javi Lopez · 19 December 2026

[Article](paper.pdf) · [Source](paper.tex) · [Exact counts](counts.txt) · [Certificates](data/) · [Verification workflow](.github/workflows/verify.yml)

**30 December 2026.** [Appendix A](paper.pdf#page=19) supplies a direct proof of the initial increment $T_{24}-T_{23}\ge 140$ used in Section 4. Run `python3 -IB ci/start24.py` to reproduce the six lower bounds with exact fractions. The subsequent increments and certificates are unchanged.

Every family of $h$ triples on $25\le n\le 26$ points satisfies

$$h-3m\le T_n,$$

where $m$ is the maximum size of a packing of tetrahedra with no triple repeated, and $T_n$ is the largest size of a tetrahedron-free family. Using the unused triples as individual parts gives a partition into at most $T_n$ complete three-graphs. Together with [the preceding theorem](https://github.com/Javilop/erdos-719-rotational-design/blob/55c47fb2daec7b7f2e7dce58b46f50e9426c5649/paper.pdf) this proves the rank-three case of [Erdős Problem 719](https://www.erdosproblems.com/719) through order 26.

The packing lemma in Sections 2–3 applies to arbitrary families of uniform sets. In the Johnson graph, two nonadjacent rows can have up to four common neighbours. Selecting one row can therefore leave another row with several fewer neighbours. The proof transfers part of the resulting gain between rows that share a face. This gives a bound in terms of just the face degrees of each row.

The finite application uses a second packing estimate based on Steiner systems, a link argument and exact counts on up to six points. Section 4 proves the two increment bounds $T_{25}-T_{24}\ge153$ and $T_{26}-T_{25}\ge166$ by cloning one point and counting cliques in its complementary link. Sections 5–8 combine these estimates in 25 incidence certificates.

## Checking the packing lemma

[Lean proof of the first packing bound](JOHNSON.md) and a separate exact check of the integer price witnesses for all tables at orders 25 to 27. The Lean proof constructs a packing from the local test inequalities.

The [new guide](REVIEW-pxgyad.md) proves the Johnson-neighbourhood comparison and separates the transfer from the later residual estimate. A [second calculation](ci/mixed.py) checks the first potential and its combination with the residual bound on each of the 25 rows at orders 25 and 26. The [endpoint comparisons](mixed.txt) keep all other prices fixed. The previous order and covering inputs are unchanged.

## Reproduce the arithmetic

Use Python 3.11 or later with only its standard library. The checker uses integers and exact fractions. It requires neither an optimizer nor a computer algebra package.

```sh
python3 -B -O ci/check.py > reproduced.txt
diff -u counts.txt reproduced.txt
python3 -B -O ci/transfers.py
python3 -B -O ci/identities.py
python3 -B -O ci/negative.py
```

- [check.py](ci/check.py) runs [clone.py](ci/clone.py) to verify the two increments and checks all 25 incidence certificates. It checks signs and the allowed indices, recomputes all local minima and compares the integer totals with the published ones.
- [potential.py](ci/potential.py) derives the prices and verifies the packing lemma inequalities directly for all four-tuples in every potential table used by the certificates.
- [residual.py](ci/residual.py) constructs packing weights using integer arithmetic. [transfers.py](ci/transfers.py) checks the last inequalities with all eight combinations of possible degree drops and direct maximization over all nodes of every transfer function.
- [squares.py](ci/squares.py) enumerates 2,136 six-point classes, covers all $2^{20}$ labelled masks and evaluates the square contributions. Equation signs, overlap factors and conventions are given in [Section 5 of the previous article](https://github.com/Javilop/erdos-719-local-squares/blob/ae903cc0c1006bc786fc98ef393266d6b2e6dfc5/paper.pdf).
- [identities.py](ci/identities.py) checks the four designs, tests the counting identities on sample triple systems, expands the squares on examples and tests the complement-link counts.
- [negative.py](ci/negative.py) corrupts the increment certificates, packing tables and selected incidence certificates. Each case must fail at the expected check.

The [Actions workflow](.github/workflows/verify.yml) runs these checks and records the commit, the file digests and the numerical output. The proof combines the written arguments in the paper with exact finite computation. The examples and rejection tests are additional controls.

## Earlier results

- [The twenty-four-point theorem](https://github.com/Javilop/erdos-719-rotational-design/blob/55c47fb2daec7b7f2e7dce58b46f50e9426c5649/paper.pdf) supplies the starting order, the increment at 24 points, and the residual sampling estimate.
- [The twenty-one-point theorem](https://github.com/Javilop/erdos-719-local-squares/blob/ae903cc0c1006bc786fc98ef393266d6b2e6dfc5/paper.pdf) gives the general score identities.
- [Packing nine triples](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf) and [deleting ten triples](https://github.com/Javilop/erdos-719-twenty-one/blob/dcefb839b33b163effcc9dcff3b4b9c95b03f050/paper.pdf) supply the covering estimates in the link argument.
- [Tight families of four-sets](https://github.com/Javilop/erdos-719-tight-families/blob/08dab950350e33a88115d428701059229bbee3c3/paper.pdf) supplies a covering estimate for packing number through 29, its equality statement through 23 and the point-link lemma.
- [The shadow theorem](https://github.com/Javilop/erdos-719-shadow-defects/blob/71f0b0d7997cb7d095626c3cf09d9dec83f31395/paper.pdf) excludes families with at most thirteen active points.

The cited papers have their own computational dependencies. The link argument builds on work by [C. Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md).

## Attribution and licensing

Javi Lopez used OpenAI Codex extensively in the research, proof development, coding, testing and writing. The paper, original exposition and data are [CC BY 4.0](LICENSE-DATA). The original verification code is [MIT](LICENSE). See the [source notes](THIRD-PARTY-NOTICES.md).
