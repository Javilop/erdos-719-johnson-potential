# Sources and scope

The article cites Erdős's formulation of the problem of Erdős and Sauer and the link reduction by C. Davis and contributors. The earlier theorems used in the proof are listed in the [README](README.md).

The cyclic lower bound, Zykov's clique bound and complete Steiner quadruple systems are classical. The use of local sums of squares has precedents in flag algebras. We cite [A. A. Razborov's work on forbidden four-point configurations](https://people.cs.uchicago.edu/~razborov/files/turan.pdf). [Section 5 of the previous paper](https://github.com/Javilop/erdos-719-local-squares/blob/ae903cc0c1006bc786fc98ef393266d6b2e6dfc5/paper.pdf) gives the expansions used in these certificates.

The incidence counts and checking code adapt Javi Lopez's [twenty-four-point calculations](https://github.com/Javilop/erdos-719-rotational-design/tree/55c47fb2daec7b7f2e7dce58b46f50e9426c5649). That work uses the same MIT license for the original code and CC BY 4.0 for the text and data. Section 5 describes the quadruple system used in the two new orders.

HiGHS through SciPy was used to find multipliers for the inequalities. The proof checker needs only exact arithmetic and the Python standard library. The repository distributes no solver.
