# Most of the binary valuation must come from simple nonseed primes above the fourth power of the exponent

Let \(n\) be unitary perfect with \(a=v_2(n)>0\). Write \(c=\prod_{p>2,\ E_p\ge2}p^{E_p}\), where \(E_p=v_p(n)\). Call an odd prime simple if \(E_p=1\). Let \(\mathcal P(c)\) be the union of the simple primes occurring in **any** unitary perfect number with this core. For \(\gamma=\log_2(19/16)<1/4\) and each \(s>\gamma\), there are constants \(B_s,\tau_s>0\), independent of \(c\), such that
\[
               \sum_{p\in\mathcal P(c)}p^{-s}\le B_s c^{\tau_s}.
\]
In particular the sum of inverse fourth roots of all possible simple primes converges at each fixed core. There is no bound on the missing predecessors or the number of simple children of a vertex.

Consequently, along any sequence with \(a\to\infty\) and \(\log c=o(\log a)\), for every \(\alpha<1/\gamma\),
\[
       \sum_{\substack{p>a^\alpha,\ E_p=1\\p\nmid 2^a+1}}v_2(p+1)
          = (1-o(1))a .
\]
This includes \(\alpha=4\) at every fixed powerful odd core. The following proof uses the full simple-prime valuation balance and a previously verified finite transition matrix for chains. It does not establish a uniform count of the branches at one binary root. [Live fixed-core reduction](https://lefttosolve.com/p/Erdos1052.erdos_1052)

## A series over simple-prime trees

For a simple prime \(p\mid n\), factor
\[
            p+1=2^v d\prod_{u\ {\rm child\ of}\ p}u .
\]
Here \(d\) is the part supported on primes of \(c\), and each child is a simple prime smaller than \(p\). The unitary product identity says that a simple prime is supplied exactly once throughout all increments, with exponent one. Hence the descendants of \(p\) form a finite tree with distinct labels. The product of the \(d\)'s over this tree divides \(c\), since the whole ledger at a prime divisor of \(c\) uses at most its exponent in \(n\). These two facts also hold for any subset of the tree. The root can be any simple prime.

First consider a string of consecutive nodes with one child and \(d=1\), extending upward from an odd prime \(u\). A step from \(y\) to \(2^v y-1\) uses \(v\) binary digits: \(v-1\) doublings and one doubling minus one. A string using \(L\) digits has endpoint at least \(2^L(u-1)+1\). Its odd checkpoints are distinct primes, so at most eight can be divisible by one of \(3,5,7,11,13,17,19,23\). The previously certified matrix bound therefore counts at most \(C(L+1)^8(19/16)^L\) words **uniformly in the starting prime**. The empty word is included. For \(s>\gamma\), summing over lengths shows that the sum of the endpoint weights \(p^{-s}\) over such strings is at most \(U_s u^{-s}\) for an absolute-in-\(u\) constant \(U_s\). This argument uses the word estimate, which applies to arbitrary starting residues. It does not need a bound on missing values. [Word bound and two independent finite certificates](quarter-power-checkpoints.md) · [Lean growth and series gate](SimpleForestBudget.lean)

Compress each maximal one-child string of that kind. At the bottom of the string that ends at the root there is exactly one of three kinds of node:

1. A leaf with \(d=1\), labelled by a Mersenne prime \(2^v-1\).
2. A node with \(d=1\) and at least two children.
3. A node with odd \(d\ge3\) and any number of children, possibly none.

For the estimate allow every odd \(d\ge3\) in the third case. Penalize that node by \(d^{-\tau}\). Penalize each leaf of the first kind with label at most \(T\) by a fixed factor \(0<\eta<1\). Define the weight of a tree as its root to power \(-s\) times all the penalties in the tree. Count trees with their actual prime labels and choices of \(d\); relaxing child choices to ordered lists gives an upper bound. The one-child strings have no penalties.

Let \(t<1\) bound the total weight of trees at the previous compressed height. Put \(V_s=(3/2)^s\sum_{v\ge1}2^{-vs}\). This bounds the sum of the parent multipliers, since \(p\ge3\) and \(p^{-s}\le(3/2)^s(2^v d\prod u)^{-s}\). Let \(L\) be the weighted sum of \(p^{-s}\) over leaves of the first kind, and \(D=\sum_{d\ge3,\ d\ {\rm odd}}d^{-s-\tau}\). Including all possible final one-child strings, the next total is at most
\[
                   U_s L+ U_s V_s\,\frac{D+t^2}{1-t}.
\]
The \(t^2\) term begins with two ordered children; the \(D\) term starts with zero children. Each actual tree is covered by this unique decomposition and can be counted at its bounded compressed height. Taking the starting total zero covers the first height.

Choose \(0<h\le1/2\) so \(U_sV_s h\le1/8\). Choose \(\tau\) large enough that \(U_sV_s D\le h/8\). Finally choose \(T\), then \(\eta\), so \(U_sL\le h/4\). This is possible because \(\sum_{v\ge2}(2^v-1)^{-s}\) converges for every \(s>0\). For \(0\le t\le h\) the display is at most \(h\). Induction and monotone convergence bound the sum over all finite trees by \(h\).

A tree from an actual solution incurs a product of core penalties at least \(c^{-\tau}\). Since its prime labels are distinct, at most \(\lfloor T\rfloor\) small-leaf penalties occur. For each \(p\in\mathcal P(c)\), select one actual tree with that root. Distinct roots give distinct trees, and their weights are at least \(\eta^{\lfloor T\rfloor}c^{-\tau}p^{-s}\). This proves the uniform inequality. The same proof gives an absolute upper bound with \(c\) replaced by the maximum allowed product of the \(d\)'s in the selected individual trees. For example the union of all roots of trees spending no repeated prime has a convergent inverse-fourth-root sum across all cores.

For a finite check, factoring every possible simple root through one million under six core choices gives the expected disjoint forests of all five known unitary perfect numbers. With no core expenditure and no label 3 there are 101 locally admissible roots through one million in the six checks. The computation tests the tree bookkeeping, while the convergence proof uses the uniform word estimate at arbitrarily long lengths. [Forest reconstruction](check_simple_forest_budget.py)

## Where the factors of 2 come from

The binary valuation identity is \(a+1=\sum_{p>2,\ p\mid n}v_2(p^{E_p}+1)\). Repeated odd components contribute at most \(2\log_2 c\). For \(0<\alpha<1/\gamma\), choose \(s>\gamma\) with \(\alpha s<1\). The simple primes at most \(a^\alpha\) contribute at most
\[
         O_s\!\left(c^{\tau_s}a^{\alpha s}\log(2a)\right)=o(a)
\]
in the stated regime. Finally all simple seed primes together contribute \(o(a)\), whether small or large. At odd \(a\) they are 1 or 3 modulo 8 and at even \(a\) they are 1 modulo 4, so each contributes at most two. Also \(\omega(2^a+1)=O(a/\log a)\), already from \(\omega(2^a+1)!\le 2^a+1\). Removing these contributions proves the assertion. [Earlier bounds for the binary seed](primitive-seed-mass.md)
