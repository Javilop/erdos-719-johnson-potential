# The first packing bound, from local inequalities to an actual packing

The supplement concerns $W_1$ in [Sections 2, 3 and 6](paper.tex#L81-L248). It separates a universal mathematical proof from the finite data check. The article, the integer weights and the second packing bound $W_2$ are unchanged.

## The theorem proved in Lean

[Johnson.johnson](johnson/JPacking.lean#L64-L90) starts with any family $\mathcal F$ of $k$-subsets of a finite set $V$ of natural numbers. Give each $B$ its actual profile $d_i$ counting neighbours obtained by replacing $i$. Given a cap $s\ge |V|-k$ and the [local inequalities](johnson/JProfiles.lean#L46-L61) in the box $0\le d_i\le s$, it produces $\mathcal P\subseteq\mathcal F$ with

* no two distinct members having a common $(k-1)$-subset, and
* $\sum_{B\in\mathcal F} W(B,d(B)) \le K |\mathcal P|$.

We use integer weights in units of $1/K$, where $K=10^{14}$. This is the scaled version needed for all the tables. The degree function is defined on natural numbers with value zero off $B$. The functions $W,h,\gamma$ and the upper bound on the dual can depend on the row. The curves $F_x$ (called $P$ in the code) and the caps $A_x$ are common to all rows in a given table.

The conclusion includes the face-disjoint family. No graph transfer, averaging inequality, deletion choice or packing bound is an input.

| Question | Lean proof |
|---|---|
| Which faces change after deleting a closed neighbourhood? | [JRows](johnson/JRows.lean) and [JStars](johnson/JStars.lean#L47) prove the triangle criterion and the two-step description. |
| Why can the two simultaneous losses be charged together? | [JOverlap](johnson/JOverlap.lean) counts common outside labels, [JLoss](johnson/JLoss.lean) bounds the losses in each of two directions by two, and [JGain](johnson/JGain.lean) derives the lower bound on the surviving row's gain. |
| Where does the term $d_j(U)-1$ come from? | [twin_turns](johnson/JCounts.lean#L71) identifies the set of allowable deletions with a branch minus one explicitly specified member. [JTravel](johnson/JTravel.lean) sums their rewards. |
| Why do the directed transfers cancel? | [JTransfer](johnson/JTransfer.lean) proves the edge comparison, [JBudget](johnson/JBudget.lean) accounts for both orientations of a shared label and [JAverage](johnson/JAverage.lean) reverses the directed sum. |
| How does the average yield a packing? | [Table.pack](johnson/JPacking.lean#L12) chooses a deletion costing at most $K$ and uses induction on strict subfamilies. The degree cap and face interpretation are proved in the same file. |

## Matching a sorted table to the hypotheses

For $k=4$ take $V$ to be the active points, and take as rows all four-sets giving tetrahedra. A neighbour through face $B-i$ is any other tetrahedron containing it, so $d_i=c_{B-i}-1$. The numerical cap satisfies $s\ge a-4$ for each applicable case.

Order a row's coordinates by increasing degree, breaking ties by the label of the point. Pull the four slopes and twelve directed prices back using this same order. Equal degree entries may receive different directed prices. All ordered pairs of positions are tested. After a loss, sort the **new** profile to read its weight. The drop inequality only consults the old profile's prices. No agreement between tie orders at different profiles is needed.

[propose.py](johnson/propose.py) creates candidate text files using the original slope routine. Each line contains four slopes followed by twelve directed prices, with $(i,j)$ in lexicographic order and $i\ne j$. Profiles themselves are in lexicographic order over sorted quadruples including zeros.

[judge.py](johnson/judge.py) reads those lines as untrusted integers. It uses only Python's standard library. In particular it imports neither the proposer nor the original checker. For each profile it constructs the dual maximum by scanning every node, checks the directed price intervals and every ordered drop including zero losses, then evaluates the doubled transfer inequality as written in Lean. Each unordered correction occurs twice. At a zero degree the correction vanishes and prices on either direction of the pair are set to zero. The test also checks the table selection for every active count. A case using only $W_2$ needs no $W_1$ table.

| Input | Tables | Profiles | Ordered drop checks | Dual nodes | Rejected corruptions |
|---|---:|---:|---:|---:|---:|
| 25 and 26 | 13 | 107,732 | 10,523,130 | 24,295,604 | 39 |
| [27](https://github.com/Javilop/erdos-719-active-points/tree/edafca9160d1273f0e56ad946e26888124161b4a/data) | 10 | 88,306 | 8,648,510 | 20,598,972 | 30 |

Counts are per table, including the two small tables common to both repositories. [The transcript](johnson/expected.txt) records each table name, profile count, ordered drop count, dual node count, minimum doubled slack and SHA-256 of the corresponding text witness. [The additional input digests](johnson/order27.sha256) fix the data read from the order-27 repository.

## Reproduction

From the repository root with Python 3.11+ and the [pinned Lean release](johnson/lean-toolchain), the local checks for orders 25 and 26 are

~~~sh
python3 -IBS johnson/propose.py witness
python3 -IBS johnson/judge.py witness
python3 -uIBS johnson/replay.py
~~~

For the combined check, append the option shown below to each of the two Python price commands. The [public workflow](.github/workflows/johnson.yml) also uploads the resulting text files as the **johnson-prices** artifact. To skip the proposal step, unpack that artifact into the witness directory with its base and extra subdirectories intact.

~~~sh
git clone https://github.com/Javilop/erdos-719-active-points.git inputs27
git -C inputs27 checkout --detach edafca9160d1273f0e56ad946e26888124161b4a
python3 -IBS johnson/propose.py witness --order27 inputs27
python3 -IBS johnson/judge.py witness --order27 inputs27 > result.txt
diff -u johnson/expected.txt result.txt
~~~

The Lean replay builds 13 source modules sequentially, checks 30 axiom reports, runs the fresh kernel checker and requires 11 separate changes to fail. The price test is exact Python arithmetic, outside Lean. The local certificate predicates and their connection to the text files are the interface to inspect. The full order-25 to order-27 conclusions also use earlier-order, covering, sampling, increment and incidence inputs.

Javi Lopez directed this work. OpenAI Codex developed the proofs, price checks and note. The dependency fetcher adapts the author's [replay script for the six-point square identities](https://github.com/Javilop/erdos-719-local-squares/blob/2320ba5c2283579c31135278690e4627c7bf06b1/squares/replay.py).
