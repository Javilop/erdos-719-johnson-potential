# From the two-neighbour loss to the mixed packing bound

The [packing lemma](paper.tex#L81-L121) applies to any family of distinct $k$-sets, $k\ge2$. The first two parts below prove it from the two finite tests in the article. The last part explains exactly where the separate residual sampling estimate enters [the order-25 and order-26 application](paper.tex#L513-L568) and [the extension at 27](https://github.com/Javilop/erdos-719-active-points/blob/85f60db9339614b4ae4e3e0ee00d597688df08da/paper.tex#L682-L716). The increment, link and incidence estimates are separate inputs to those applications.

## 1. Count the gain at a surviving row

Two rows are neighbours if they share a face of size $k-1$. At $B$ let $d_i$ count neighbours $B-i+x$ and $D=\sum_i d_i$. For a symmetric weight $W$, put $\Phi=\sum_B W(\mathbf d(B))$. Choose a row $X$ and remove its closed neighbourhood. Our aim is to find $X$ for which $\Phi$ drops by at most one. Sum the drops over all choices of $X$. Row $B$ is removed $1+D$ times, contributing $(1+D)W(\mathbf d)$ before gains on surviving rows.

If $B$ survives and loses a neighbour, it is at distance exactly two from $X$. Write $X=B-i-j+x+y$. Each lost neighbour replaces $i$ or $j$ by $x$ or $y$, so the losses $u,v$ in those two entries are at most two each. By the first finite test, the gain in $W$ is at least

$$
u h_i+v h_j+\min(u,v)(\gamma_{ij}+\gamma_{ji}).
$$

For each outside point allowing both substitutions, assign $\gamma_{ij}$ to the loss at $i$ and $\gamma_{ji}$ to the loss at $j$, on top of the $h$ terms. The number of shared points is at most $\min(u,v)$. Nonnegativity of the prices makes this assignment safe even if only one of $x,y$ is shared.

Now fix a directed edge $B\to U=B-i+x$. Both endpoints have the same entry $d=d_i(B)=d_x(U)$ because the common face is in $d+1$ rows. For $j\in B\cap U$, put $e_j=1$ if $B-j+x=U-j+i$ is present and zero otherwise.

* The $d_j(U)$ replacements of $j$ at $U$ include exactly $e_j$ choices removing $B$, namely replacement by $i$ when available. Every other replacement gives an $X$ deleting $U$ while leaving $B$ alive.
* Every such choice when $e_j=1$ also deletes $B-j+x$, so the directed loss gets the extra $\gamma_{ij}$. Conversely any charged loss of $U$ arises this way for exactly one $j$.

The total gain assigned at $B$ to this edge is therefore at least

$$
h_i(D(U)-d)-\sum_{j:e_j=1}h_i+
\sum_{j:e_j=1}\gamma_{ij}(d_j(U)-1).
$$

## 2. Reverse only the transferable terms

Use $F_d^\star(h)=\max_j(F_d(j)-hj)$ with $0\le j\le(k-1)s$ and all entries bounded by $s$. Replace the first term by its lower bound $F_d(D(U)-d)-F_d^\star(h_i)$. Sum over directed edges and reindex the first summand by reversal. At $B$ this gives $d_i$ copies of $F_{d_i}(D-d_i)-F_{d_i}^\star(h_i)$ for each $d_i>0$.

For $e_j=1$ let $t=d_j(U)\ge1$, $A=A_d$ and $\gamma=\gamma_{ij}$, where $0\le\gamma\le A$. Then

$$
\gamma(t-1)\ge A(\min(d,t)-1)-(A-\gamma)(d-1).
$$

The slack is $(A-\gamma)(d-t)$ for $t\le d$ and $\gamma(t-d)$ for $t\ge d$. The flag $e_j$ survives reversal because its two defining rows are the same set. Reverse the term with coefficient $A$ only. Together with the term retained at $B$, the gain per flagged direction becomes

$$
Z_{ij}=A_{d_i}(\min(d_i,d_j)-1)-(A_{d_i}-\gamma_{ij})(d_i-1).
$$

This reindexing does not assume that the slopes, or prices at tied entries, agree at the two ends of an edge. At $B$ each common outside point for $i,j$ now costs $h_i+h_j-Z_{ij}-Z_{ji}$ in the **drop**. There are at most $\min(d_i,d_j)$ such points. Replace the cost by its positive part and multiply by that upper bound. The resulting total drop is bounded by the sum over $B$ of

$$
(1+D)W(\mathbf d)
-\sum_{i:d_i>0}d_i\big(F_{d_i}(D-d_i)-F_{d_i}^\star(h_i)\big)
+\sum_{i<j:\ d_id_j>0}\min(d_i,d_j)(h_i+h_j-Z_{ij}-Z_{ji})_+.
$$

The second finite test bounds each expression by one. For a nonempty family the mean drop is at most one. Pack the surviving family inductively and add the chosen $X$. The empty family starts the induction. This proves that the packing number is at least $\Phi$.

**Check against the integer implementation.** [The loop](ci/potential.py#L100-L139) uses $K=10^{14}$ units. For $0<x=d_i\le y=d_j$, after paying both slopes, take the minimum remaining budget divided by $\min(u,v)$ and floored over positive $u,v$. The implementation can cap that budget at $2K$, which only restricts its choice of prices. It assigns $H=K\gamma_{ji}$ first, then $L'=K\gamma_{ij}$, each within its cap. Substitution gives

$$
K(Z_{ij}+Z_{ji})=(L'+H)(x-1)-(KA_y-H)(y-x),
$$

exactly the value returned by **bridge**. Losses with a zero component impose the slope test only. Pairs with $x=0$ cost nothing in the transfer. Enumerating sorted profiles suffices, as a choice of witnesses can be transported by a permutation and reselected for every row. The displayed inequalities are checked after choosing the prices, so the proof needs no optimality claim about the choices.

## 3. Where the residual estimate enters

For the tetrahedra take $k=4$ and sort the entries $p_i=c_i-1$, where $c_i$ is the number of tetrahedra on face $i$. They lie in $[0,a-4]$ with $a$ the number of active points. The lemma gives $\sum_B W_1(B)\le m$. Independently assume [the residual estimate and six iterations](https://github.com/Javilop/erdos-719-rotational-design/blob/55c47fb2daec7b7f2e7dce58b46f50e9426c5649/paper.tex#L235-L536) giving $\sum_B W_2(B)\le m$ on those same rows.

Use $q=16,20,22,26$ for active counts 14–17, 18–20, 21–22 and 23–26 respectively here. In the order-27 article the last range ends at 25 and $a=26,27$ uses $q=28$. Pad the active set to $N=\max(a,q)$ for $W_2$. This preserves the family and its conflicts. Use $s=\max(a,\min(q,22))-4$ for $W_1$. Both tables cover the given profile. The scale of the incidence problem remains $L=10^{15}\binom{n-3}2$ at the original order $n$.

[The first block record](ci/check.py#L204-L233) takes one integer $r$ from **hybrid** for the whole case $(n,a)$, default zero. Because $0\le r\le 10^9$, the two bounds imply

$$
\sum_B\big((10^9-r)W_1(B)+rW_2(B)\big)\le10^9 m.
$$

No simultaneous choice of optimal packings is required. The same coefficient throughout the sum is essential. For table entries $w_i=KW_i$, the initial charge is

$$
\left\lfloor\frac{3L\big((10^9-r)w_1+r w_2\big)}{10^9K}\right\rfloor.
$$

Its sum is at most $3Lm$. Each hole belongs to $\binom{n-3}2$ five-sets, giving the other $Ld$. The second block record $Z$ receives no initial charge. Subsequent adjustments, subject to their own sign proofs, leave the [two-record lower bound](paper.tex#L696-L716) $\binom n4\min(0,B_*+Z)$, because both records occur once per tetrahedron.

**Example from the smallest surplus at order 26.** In [the case $a=21$](data/n26-a21.json), $r=515525450$, $N=q=22$, $s=18$. At the minimising face degrees $(11,11,11,11)$, use profile $(10,10,10,10)$. The entries are $5020053957903$ from [the potential](data/potential-26-18.json) and $5384472041962$ from [the recurrence](ci/residual.py#L88-L156). The floored charge is $39528118527988212$. The following changes take it to $B_*=-174550446$.

| Rule | Signed change |
|---|---:|
| F | −135789898446643738 |
| sts | 6920581607057160 |
| C | −1054324482247316 |
| meet | 2980857025812948 |
| rank | 548870828024691257507840 |
| mint | −548870740610025664025552 |
| maxt | 0 |

With $Z=-30018493$, this uses $-204568939$ per possible tetrahedron. The [full comparison](counts.txt#L20) has excess $5122675433148555$. This example checks the interface to the two estimates. Establishing the global packing result also requires the other record minima, the signed incidence identities, the minimal-counterexample bounds and the previous order.

## A second computation of the mixed comparison

Run `python3 -B ci/mixed.py` from the repository root and compare the output with [mixed.txt](mixed.txt). Keep assertions enabled. [The program](ci/mixed.py) uses the candidate slopes, curves and residual table from the article's programs. It recomputes the finite inequalities for the first bound, the directed prices and the interaction of both bounds in the block record. It checks all 25 recorded block minima against the data for orders 25 and 26. The original totals outside the block record are held fixed in this test. The derivation of the residual estimate remains a separate input.

As a diagnostic the last two columns replace the mixing parameter in the whole row by one endpoint, keeping all other coefficients at their published values. A positive entry gives a simpler certificate for this case. A nonpositive one concerns only that substitution. In particular it cannot rule out other choices of prices. OpenAI Codex prepared this second calculation with access to the first implementation.

With the other prices fixed, the first estimate alone suffices at $(26,23)$ and $(26,24)$. The second suffices at $(26,15)$, $(26,16)$ and $(26,17)$. The remaining twenty rows all need more than either endpoint with those coefficients.

The separate [counting argument for the increments](https://github.com/Javilop/erdos-719-active-points/blob/edafca9160d1273f0e56ad946e26888124161b4a/REVIEW-edzezn.md) derives the score comparison giving 153 and 166 here, then 180 at order 27. The [replay](https://github.com/Javilop/erdos-719-active-points/actions/runs/52297293050) uses the two published tables from this article unchanged.

## 4. Which residual tables enter the bound?

The [20 December supplement review](https://erdosproblemaday.com/submission/pefvq6) covers the residual inequality for arbitrary families of four-sets, at nine pairs of parameters. This section identifies the five pairs that occur here. The underlying [recurrence](ci/residual.py) is byte-identical to [the supplement's code](https://github.com/Javilop/erdos-719/blob/09c5e020355ae96ce2e2e1024729d00ee96a95b1/supplements/residual-sampling/checks/residual.py).

Let $a$ be the number of active vertices. Add $N-a$ vertices in no block. The set of blocks and its conflict graph stay the same, so the packing number $m$ and the four incident degrees of each original block stay the same. Apply the residual estimate on $N$ vertices with the indicated $q$. Each sorted key $p_i=c_i-1$ lies in $[1,a-4]$, within the table domain $[0,N-4]$. The [block generator](ci/check.py#L204-L225) indexes that table after this subtraction. The scale $10^{14}$ and all six iterations agree.

| Active vertices | $N$ | $q$ | Cases at orders 25 and 26 | Cases with nonzero residual weight | Table size |
|---|---:|---:|---:|---:|---:|
| 14–16 | 16 | 16 | 6 | 6 | 1,820 |
| 17 | 17 | 16 | 2 | 2 | 2,380 |
| 18–20 | 20 | 20 | 6 | 6 | 4,845 |
| 21–22 | 22 | 22 | 4 | 4 | 7,315 |
| 23–26 | 26 | 26 | 7 | 5 | 14,950 |

At $(26,23)$ and $(26,24)$ the residual coefficient is zero. In the other 23 cases Section 3 applies a single mixing coefficient to the whole case. The five tables contain 31,310 weights, including entries not needed by those cases.

Run `python3 -IBS ci/sampling_link.py`. The [test](ci/sampling_link.py) checks the choices of parameters in all 25 certificates, compares the profile sets and ordered table digests with [profiles.out](https://github.com/Javilop/erdos-719/blob/09c5e020355ae96ce2e2e1024729d00ee96a95b1/supplements/residual-sampling/checks/profiles.out), and rejects a transposition preserving the sum and minimum. [The offline reference](sampling-reference.txt) is an exact copy of that output.

This comparison identifies the residual input only. The first packing bound, order 24, the increments and the score inequalities are separate steps. Javi Lopez directed this work. OpenAI Codex wrote the comparison and this note.
