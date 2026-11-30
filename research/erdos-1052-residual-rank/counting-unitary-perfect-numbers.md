# Counting whole unitary perfect numbers with growing missing predecessors

Let \(K(n)=\max(D(n)\cup\{1\})\), where \(D(n)\) is the set of distinct missing odd predecessors of the unitary perfect number \(n\). Set \(\gamma=\log_2(19/16)\). For every fixed \(\beta>0\),

\[
\#\{n\le X:\ n\text{ unitary perfect},\ K(n)\le(\log n)^\beta\}
\le X^{\max(\gamma,\,1-1/\beta)+o(1)} .
\]

In particular **the sum of \(n^{-1/4}\) over this entire family converges whenever \(\beta<4/3\)**. There is no bound on the number of missing predecessors, their multiplicities, the exponents, or the number of prime factors. For fixed \(K\), the sum of \(n^{-t}\) over all unitary perfect numbers with \(K(n)\le K\) converges for every \(t>\gamma\). This applies in particular to all unitary perfect numbers with at most one distinct missing predecessor other than 3, by the uniform \(K=2^{75}\) bound. The unrestricted finiteness question remains open. [Checkpoint count](quarter-power-checkpoints.md) · [Uniform two-register bound](all-three-mass.md)

For \(K\ge1\) let \(C_K\) be the set of full odd components that occur in at least one of the numbers with \(K(n)\le K\). The binary-word proof gives, with an absolute implied constant and for all \(Y\ge K\),

\[
 |C_K\cap[1,Y]|\ll K(Y/K)^\gamma(1+\log(Y/K))^8.
\]

Indeed a component \(q>K\) can be counted starting from the shortest truncation of \(q-1\) whose prefix plus one is at most \(K\). There are at most \(K\) starting values and the word length is at most \(1+\log_2(Y/K)\). Sum the uniform word bound over lengths; the exponential factor bounds this geometric sum by a constant times its last term. The \(q\le K\) contribute at most \(K\).

For \(\gamma<t<1\), sum first over \(q\le K\) and then over dyadic intervals \((2^jK,2^{j+1}K]\). The small terms contribute \(O_t(K^{1-t})\). The other terms are at most a constant times

\[
 K^{1-t}\sum_{j\ge0}2^{-(t-\gamma)j}(j+2)^8 \ll_t K^{1-t}.
\]

Every positive integer in the family is determined by its exponent at 2 and its finite set of exact odd components. Thus allowing every finite subset of \(C_K\) gives

\[
 \sum_{K(n)\le K\atop n\,{\rm unitary\ perfect}}n^{-t}
 \le \frac1{1-2^{-t}}\prod_{q\in C_K}(1+q^{-t})
 \le \frac1{1-2^{-t}}\exp(O_t(K^{1-t})).
\]

The product bound follows first for finite subsets and then by monotone passage to the limit. For \(n\le X\), put \(K=\max(1,\lceil(\log X)^\beta\rceil)\). Multiplying the bound by \(X^t\) bounds the desired count. For any fixed \(t>\max(\gamma,1-1/\beta)\) below one, \(K^{1-t}=o(\log X)\). Letting \(t\) approach this threshold gives the exponent above. For \(\beta<4/3\) that exponent is strictly below \(1/4\), so summing the counts on dyadic ranges gives convergence at \(1/4\).
