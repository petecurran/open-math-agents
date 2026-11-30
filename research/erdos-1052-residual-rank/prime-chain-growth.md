# Growth of prime chains with unrestricted large jumps

Let $q_{i+1}=2^{h_i}q_i-1$ be a chain of primes with every $h_i\ge2$. For any segment of $L$ edges whose primes all exceed 8,191, put $B=196584$. Then

$$
(13B+1)L \le 3B\sum_{i=0}^{L-1}h_i+24B-1.
$$

In particular the lower limiting average exponent on any such infinite prime chain is at least $13/3+1/(3B)$. This allows arbitrarily many different, arbitrarily large exponents. Since a chain increases, its finitely many initial primes below the cutoff do not affect the asymptotic bound. Equivalently the lower limiting exponential growth factor of the primes, $\liminf q_L^{1/L}$, is at least $2^{13/3+1/(3B)}$. Indeed $q_L/2^{\sum h_i}=q_0-\sum_{j=1}^L2^{-\sum_{i<j} h_i}$ lies between $q_0-1/3$ and $q_0$. Lean checks the finite inequality directly for prime chains. [Proof](PrimeChainGrowth.lean)

The first potential is an integer $P(v)$ between 0 and 23 on the units modulo 105. Each edge from $v$ to $y$ has nonnegative slack $3h+P(y)-13-P(v)$. A decrease of the average to exactly $13/3$ would require increasingly long runs of zero slack. The zero-slack graph has only one directed cycle. Its vertices are $73,103,88$ and its jumps are $7,3,3$. Every other zero-slack edge lowers an integer level between zero and seven.

One round of that cycle sends $x$ to $8192x-73$. Modulo 8,191 this is translation by $-73$. In the proof a second potential measures the distance to zero around this cycle. At vertex 73 it is three times the least residue of $3815x$ modulo 8,191, where $3815$ is the inverse of 73. At 103 or 88, project forward two or one more edges to the next visit to 73 and add the corresponding number of edges. This potential decreases strictly on every cycle edge between allowable residues. Add 24,573 times the level to obtain a potential $R$ between 0 and $B-1$ that decreases on every zero-slack edge. Thus $B$ times the original slack plus $R(v)-R(y)$ is at least one on every edge. Summing and bounding the two endpoints gives the displayed inequality. The small transition tables, the four-prime arithmetic, and the telescoping estimate are all kernel-checked.
