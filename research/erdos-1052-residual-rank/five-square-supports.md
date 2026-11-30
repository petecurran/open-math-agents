# The first four square bases are forced if there are exactly five

Consider a unitary perfect number with at most four odd primes occurring once and exactly five odd primes occurring twice. Its five exact square bases are necessarily
$$
                              11,\ 17,\ 19,\ 31,\ p,
$$
where $p$ is among the following 40 primes.
$$
\begin{gathered}
311,331,349,379,389,401,409,419,431,439,\\
449,461,479,491,509,521,569,571,599,601,\\
631,641,659,661,691,701,709,719,739,751,\\
761,769,809,821,839,859,881,911,919,929.
\end{gathered}
$$
The sieve gives necessary supports. It allows arbitrarily many further odd prime divisors of exponent at least three. The only simple bases are $3,5,7,13$ by @Baseball6438's four-simple argument; the known four numbers have fewer than five exact squares. The preceding reciprocal-mass proof already bounds the fifth square base by 1054. [Bound on the fifth base](four-simple-square-tail.md) · [Complete enumerator](five-square-supports.py)

Enumerate ordered square bases from the primes between 11 and 1054 excluding 13, beginning with the empty tuple. The unconditioned odd abundance is bounded using a cube at every available prime, with the simple factors included exactly. For each chosen square multiply by $(p^3+p)/(p^3+1)$. These upgrades decrease with $p$, so appending the smallest allowed bases bounds the best possible completion of each prefix. The same bound decreases as the next base grows. Prune a prefix if the bound, including the binary factor $1+2^{-12}$, falls below 2. The known odd lower abundance must be below 2. Increments of the chosen components together cannot use more than one copy of any simple prime.

These tests leave 128 complete tuples. For each tuple, factor the increments of the nine known odd components. Call their product $D$, and their abundance $B$. If $v_p(D)$ exceeds the known exact exponent of any of the nine bases, the tuple is impossible. Every other odd prime dividing $D$ is an additional compulsory base. Thus $a+1$ is at least $v_2(D)$ plus the number of such bases. Increase the lower bound on $a$ to the next even integer, or multiple of four when 5 is spent. Also require $B(1+2^{-a})<2$ whenever an additional compulsory base exists.

For every other prime $q\le2000$, start at exponent $e=\max(3,v_q(D))$. For each fixed component $p^h$, the candidate $q^e+1$ cannot be divisible by $p^{h-v_p(D)+1}$. The inequality $B(1+q^{-e})\ge2$ also excludes the candidate because the binary abundance is strictly greater than one. Increase $e$ while either test excludes it, stopping the test at $q^e\ge10^{20}$ and allowing that entire remaining tail. Even when $q$ is absent its allowance $1+q^{-e}$ gives an upper bound. Sum the reciprocal allowances rounded upward in units of $10^{-18}$. Above 2000 sum $r^{-3}$ in the eight invertible residue classes modulo 30 using the integral bound from the preceding proof. For reciprocal sum $t$, the full abundance is at most $B(1+2^{-a_{\min}})/(1-t)$. Exactly the 40 listed tuples survive this last upper comparison. No surviving tuple has been shown to extend to a unitary perfect number.
