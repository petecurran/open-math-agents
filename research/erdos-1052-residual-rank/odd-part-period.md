# The odd part of a common period

Let \(n\) be unitary perfect, let \(a=v_2(n)\), and let \(m\) be any positive common period for the odd primes of \(n\) outside \(2^a+1\). Write \(m=2^s d\) with \(d\) odd. For fixed \(C,\delta>0\), only finitely many such \(n\) have both \(m\le Ca\) and \(d\le(1-\delta)a\).

More quantitatively, along any sequence with \(a\to\infty\) and \(d\le(1-\delta)a\),
\[
m\ \ge\bigl(\delta-o(1)\bigr)a\log_2 a.
\]
In particular, for every fixed positive integer \(r\) and \(\varepsilon>0\), only finitely many solutions have a common period divisible by \(2^r\) and at most \((2^r-\varepsilon)a\). The case \(r=2\) gives a threshold of \(4a\). The hypotheses impose no upper bound on \(s\). [Valuation bound](PeriodOddPart.lean) · [Finiteness and integer inequality](PeriodOddPartFiniteness.lean)

## The contributions of the primes

Put \(w(p)=v_2(p^{v_p(n)}+1)\), let \(\omega\) count distinct prime factors, and set \(\gamma(z)=1\) for even \(z\) and \(2\) otherwise. The exact binary balance and a factorization of \(2^m-1\) give
\[
a+1\le d+\gamma(a)\omega(2^a+1)+\gamma(d)\omega(2^d+1)+\omega(2^m-1).
\]
In fact the inequality holds for any decomposition \(m=2^s d\) with positive \(d\). All odd primes in \(n\) contribute to its left side. Those dividing \(2^d-1\) supply at most \(d\) in total. The primes in \(2^a+1\) and \(2^d+1\) supply at most the two indicated prime-count terms. Any prime still unaccounted for divides \(2^m-1\). Repeatedly factoring a difference of squares shows it divides \(2^{2^i d}+1\) for some \(1\le i<s\). Then \(-1\) is a square modulo that prime, so it is 1 modulo 4 and supplies exactly one. Overcounting primes in the last term preserves the inequality. [Prime contributions](EvenPeriodWeight.lean)

## The size of the remaining period

For any positive \(k\), the primes dividing \(2^m-1\) that are at least \(2^k\) have product less than \(2^m\). Fewer than \(2^k\) further primes are available. Therefore \(k\omega(2^m-1)\le m+k2^k\). The corresponding plus-sign estimate gives \(k\omega(2^z+1)\le z+C_k\), where \(C_k\le k2^k\). Multiplication by \(k\) yields
\[
k(a+1)\le kd+2(a+d)+4C_k+m+k2^k .
\]
If \(d\le(1-\delta)a\), choose \(k=\lfloor\log_2a-2\log_2\log_2a\rfloor\). Then \(k2^k=o(a)\) and \(k/\log_2a\to1\), proving the quantitative bound. If also \(m\le Ca\), this bounds \(a\). Each odd prime of \(n\) supplies at least one factor of two, so \(n\) has at most \(a+2\) prime factors including 2. The team's bounded-prime-count theorem gives the claimed finiteness. [Small-prime correction](ScaledSeedCount.lean) · [Event theorem on bounded prime count](https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.lean#L264)
