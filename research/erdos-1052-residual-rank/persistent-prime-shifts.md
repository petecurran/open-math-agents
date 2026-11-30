# Small simple primes with prescribed exclusions on their binary shifts

For a unitary perfect $n$, write $a=v_2(n)$ and $H=\sum_{p>2,\ p^2\mid n}1/p$. Fix positive integers $u\equiv1\bmod4$ and $v\equiv3\bmod4$. For every fixed $b\ge0$ and $j\ge1$, there are constants $A,C$ with the following property. Every solution with $a>A$ satisfies at least one of these conditions below the cutoff $Y=\exp(C(1+H))$.

1. More than $b$ repeated odd prime bases divide $n$ below $Y$.
2. At least $j$ odd primes $p<Y$ divide $n$ to exponent one and satisfy one or both of the following. The exponent $v_2(p+1)$ is odd and lies outside $\{u,v\}$, or $p+1$ has a repeated odd prime base of $n$ as a divisor.

The cutoff is at most $(\log(a+3))^{O_{b,j,u,v}(1)}$. There is no restriction on the sizes of the repeated exponents, on the binary exponent's parity, or on missing factors. Strict endpoints can always be obtained by increasing $C$. The argument uses a uniform reciprocal-tail estimate from [the accompanying shifted-prime proof](small-odd-prime-divisors.md).

**At each fixed repeated odd core** $c=\prod_{p>2,\ p^2\mid n}p^{v_p(n)}$, this gives a fixed cutoff for $j$ simple primes with $v_2(p+1)$ odd and outside $\{u,v\}$ in every sufficiently large solution. Indeed the number of simple primes whose increments meet $c$ is at most $\Omega(c)$, counting the prime factors of $c$ with multiplicity. Their increments together divide $2n$. Apply the general result with $b=\omega(c)$ and $j+\Omega(c)$ and use the constant value of $H$. In particular, with $(u,v)=(1,3)$ these $j$ primes are all $-1\bmod32$, and the exact power of 2 dividing each increment is odd in exponent. They all lie outside $2^a+1$. At odd $a$ $-2$ is a quadratic residue modulo every seed prime, which is then $1$ or $3\bmod8$. At even $a$, $-1$ is a square modulo every seed prime, which is then $1\bmod4$. [Seed-prime residues](primitive-seed-mass.md)

## Taking a limit of actual solutions

Suppose the first assertion failed. Choose solutions with $a_i\to\infty$, taking $C_i\to\infty$ in the failed cutoff. Then $Y_i\to\infty$, $(1+H_i)/\log Y_i\to0$, at most $b$ repeated odd bases are below $Y_i$, and at most $j-1$ simple primes counted by condition 2 are there. By a diagonal subsequence, each fixed prime has exponent eventually constant or tending to infinity. An exponent tending to infinity contributes zero in the limit to the logarithm of the abundance. At most $b$ fixed odd primes can be eventually repeated. Denote these by $R$, including those whose exponent diverges, and denote the set of eventually simple odd primes by $S$.

The tail estimate (1) in the accompanying proof bounds simple and repeated contributions beyond $Y_i$ by $O_b((1+H_i)/\log Y_i)=o(1)$. For $3\le Z\le t\le Y_i$ the counting estimate in the same proof gives $A_{n_i}(t)\ll_b t/\log^2t$, since $h_i(t)\le b/3$. Partial summation from $Z$ to $Y_i$, including its upper boundary term, bounds the simple contributions in this range by $O_b(1/\log Z)$. Repeated components at bases above $Z$ contribute $O(1/Z)$. These bounds allow the abundance identity to pass to the infinite product on the stable components. Its value is 2 because the binary abundance tends to 1.

Consequently $S$ is infinite. Otherwise the limit would be the abundance of a finite odd integer, with at most $b$ surviving repeated components as well as the finitely many simple ones. An odd integer with two or more exact components has a unitary-divisor sum divisible by 4, whereas twice that integer is $2\bmod4$. One odd component $x>1$ gives $1+x<2x$, and the empty product gives 1.

## The forest on the primes that persist

Each odd prime factor of $p+1$ for $p\in S$ belongs to $R$ or $S$ by the unitary identity and stabilization. The factors in $S$ occur to the first power and each can be a factor of at most one such increment. Any violation of these finite conditions would already occur in an actual solution. Give $p$ a child for each member of $S$ dividing $p+1$. Children are smaller than the parent, and each node has at most one parent. Thus every node has a finite tree of descendants, even though the whole forest is infinite.

At most $j-1$ vertices have an increment meeting $R$ or have an odd binary shift outside $\{u,v\}$. Indeed any $j$ distinct such vertices, together with fixed repeated factors witnessing the first property, would eventually occur together below $Y_i$. Every leaf outside these finitely many exceptions has $p=2^h-1$ prime. Its exponent $h$ must be prime, so either $h=2$ or its odd value is one of $u,v$. This gives at most three further leaves.

There are finitely many branching vertices. For any finite selection of them, take the union of their finite descendant trees. Every resulting leaf is a leaf in the original forest. The elementary edge count bounds branching vertices by the number of leaves minus one in a nonempty finite forest. With finitely many leaves and at most one parent per vertex, there must be an infinite upward path from some leaf. Otherwise every leaf's upward path would be finite, and all vertices lie on these finitely many paths. After the finitely many exceptions and branching vertices, the infinite path would have odd primes $y_i$ satisfying
$$
                          y_{i+1}+1=2^{h_i}y_i .
$$

Eventually every $y_i$ avoids both 0 and $-1$ modulo each of 3 and 5. A zero would be the modulus itself, and a $-1$ would force its predecessor to be the modulus. Strict increase makes both occurrences finite. Thus $y_i=1\bmod3$ on the tail, forcing $h_i$ odd there. It can only be $u$ or $v$. Modulo 5, their respective multipliers are 2 and 3. The only allowed transitions are

| Source modulo 5 | Target modulo 5 | Shift |
|---|---|---|
| 1 | 1 | $u$ |
| 1 | 2 | $v$ |
| 2 | 3 | $u$ |
| 3 | 3 | $v$ |

The path must therefore have a constant shift on a tail. Take its first prime $p$. For that fixed shift $h$, the map $x\mapsto2^hx-1$ permutes the residues modulo $p$. Starting at 0 it returns to 0 after a positive number of steps, producing a larger prime divisible by $p$. This contradiction proves the assertion. [Lean check of the residue transitions](PersistentPrimeSupport.lean) · [Earlier prime-ray recurrence theorem](PrimeRayRecurrence.lean)

This identifies small primes that must persist alongside the very large simple primes carrying nearly all of the binary valuation in the fixed-core case. Whether either requirement precludes every unbounded family is open. [Large simple primes at fixed core](fixed-core-simple-primes.md)
