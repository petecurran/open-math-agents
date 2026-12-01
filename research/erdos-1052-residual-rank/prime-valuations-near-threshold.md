# Small prime valuations when the largest outside prime is small

Let $n$ range over unitary perfect numbers, let $a=v_2(n)$ tend to infinity and let $X$ be the largest prime divisor of $n$ outside $2(2^a+1)$, with value one for the empty set. The unrestricted lower bound is $X\ge(1/2-o(1))a\log a$. The following constraints describe the interval near that bound. [Unrestricted bound and notation](outside-prime-growth.md)

* If $X\le (3/5)a\log a$, then $v_3(n)\ge(1/48-o(1))a$.
* Suppose $v_q(n)=o(a)$ for every fixed odd prime $q$. Then $X\ge (1-o(1))a\log a$. If also $X=O(a\log a)$, for every fixed $J\ge1$ the number of outside primes whose exponent in $n$ is divisible by $2^J$ is $(1+o(1))a$. Consequently $\log n/(a\log a)\to\infty$.
* In particular, if $v_q(n)=o(a)$ at each fixed odd prime and the powers of two dividing the nonzero odd-prime exponents are uniformly bounded, then $X/(a\log a)\to\infty$. The odd parts of these exponents can vary without a uniform bound.

All limits concern sequences of solutions. Existence of such a sequence remains the open question.

## An explicit inequality at a fixed set of odd primes

Put $w(p)=v_2(p+1)-1$ for odd primes. Let $Q$ be a finite set of odd primes. Call a prime $p$ avoided if no member of $Q$ divides $p+1$. For any integer $k\ge0$, the total binary weight from the outside primes is at most
$$
 \pi(X) + \sum_{p\le X,\ p\ {\rm avoided}} w(p)
 + \sum_{p\le X,\ p\ {\rm not\ avoided}}(w(p)-k)_+
 + k\sum_{q\in Q}v_q(n),
$$
where the sums run over odd primes. Indeed, start by assigning one unit per outside prime. Only an odd exponent $e$ contributes any excess, and its excess equals $w(p)$. If $q\mid p+1$ at such a prime, then $q\mid p^e+1$. Assign one such $q$ to each applicable $p$. The unitary balance allows at most $v_q(n)$ assignments to $q$. The terms in the bound account for the entire remaining excess. [Exact valuation identities](SuccessorPayments.lean)

Among reduced residues modulo $\prod_{q\in Q}q$, the avoided residues have fraction $d=\prod_{q\in Q}(1-1/(q-1))$. The Chinese remainder theorem makes this condition independent of any fixed power-of-two congruence. The prime number theorem for fixed progressions then gives the two weighted sums asymptotics $d X/\log X$ and $(1-d)2^{-k} X/\log X$, respectively, with additive $o(X/\log X)$ errors, including zero coefficients. Indeed $w$ sums the indicators $p=-1\bmod 2^j$ for $j\ge2$, and $(w-k)_+$ starts at $j=k+2$. The tails beyond fixed $j=H$ are $O(2^{-H}X/\log X)+o(X/\log X)$ uniformly after dropping the odd-residue condition. This follows by Brun–Titchmarsh for moduli through $\sqrt X$ and direct integer counts above that limit. The seed contributes $o(a)$ as proved in the unrestricted bound. [Fixed-modulus PNT](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/BrunTitchmarsh.pdf) · [Montgomery–Vaughan, equation 1.12](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

If $X\le c a\log a$, use $X/\log X\le(c+o(1))a$. For $Q=\{3\}$, $c=3/5$ and $k=3$ the right side excluding its capacity term is at most $(15/16+o(1))a$. Thus $3v_3(n)\ge(1/16-o(1))a$. More generally, under the hypothesis $v_q(n)=o(a)$ for each fixed $q$, the capacity term is $o(a)$ for each fixed $Q,k$. Let $k$ tend to infinity and exhaust all odd primes with $Q$. The product $d$ tends to zero by divergence of the reciprocal primes. The inequality rules out $X\le(1-\epsilon)a\log a$ along any subsequence, for every fixed $\epsilon>0$.

## Counting exponents divisible by high powers of two

Assume $v_q(n)=o(a)$ at every fixed odd prime and $X=O(a\log a)$. Fix $t\ge0$ and put $h=2^t$. Consider outside primes $p$ with $v_2(v_p(n))=t$. For each such $p$, $p^h+1$ divides its component successor. For a fixed set $Q$ of primes congruent to one modulo $2h$, the number for which some $q\in Q$ divides $p^h+1$ is bounded by $\sum_{q\in Q}v_q(n)=o(a)$. The other primes occupy a fraction $\prod_{q\in Q}(1-h/(q-1))$ of the reduced residues modulo $\prod Q$. Each prime $q$ has exactly $h$ roots for $u^h=-1$ in its cyclic group. Fixed-modulus PNT bounds the uncharged count by this fraction times $X/\log X$, up to $o(a)$. Primes dividing the fixed modulus cost $O_Q(1)$. The sum of reciprocals of primes in the progression $1\bmod 2h$ diverges by fixed-modulus PNT and partial summation. Letting $Q$ grow after taking the limsup therefore gives $o(a)$ outside primes of this exponent type.

Their total binary weight is also $o(a)$. Indeed, truncate $v_2(p+1)$ at any fixed $K$ and apply the same geometric tail bound over all primes up to $X$. Sum over $0\le t<J$. All other outside primes have an even exponent and supply precisely one binary unit. Since the outside weight is $a-o(a)$, the asserted count follows. These distinct primes have product at least the factorial of their count. Each occurs to exponent at least $2^J$. Stirling's formula gives $\liminf\log n/(a\log a)\ge2^J$ for each fixed $J$.

The checker tests the exact finite inequality on the five known numbers at six sets of recipient primes and eight truncations. It also enumerates 56 sets of reduced residue classes for the cyclic-root densities. Run `python3 prime_valuations_near_threshold.py`. [Finite checks](prime_valuations_near_threshold.py)
