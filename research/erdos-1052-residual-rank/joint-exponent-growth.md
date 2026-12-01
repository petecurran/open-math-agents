# An unconditional joint growth restriction

For a unitary perfect number write $a=v_2(n)$, $\ell=\log a$, and $X$ for the largest odd prime divisor outside $S=2^a+1$ (or one for the empty set). Let $K$ be the maximum odd part of a nonzero odd-prime exponent in $n$. Fix $0<\gamma<1/104$ and put
$$
  Z=a\exp(\gamma\ell/\log\ell),\qquad
  V=\sum_{r\mid S,\ r>Z}v_r(n)\log r .
$$
Along any hypothetical sequence of unitary perfect numbers with $a\to\infty$,
$$
 \boxed{\displaystyle
    \left(1+\frac{X}{a\log a}\right)(1+K)^2
    \left(1+\frac{V}{a}\right)\ \ge\ (\log a)^{1-o(1)}.}
$$
The precise meaning is that for every fixed $\epsilon>0$ the left side exceeds $(\log a)^{1-\epsilon}$ for all sufficiently large $a$ on solutions. There is no initial bound on the sizes, multiplicities or number of odd prime factors.

Equivalently for the proof, fix $u,v,w\ge0$ with $u+2v+w<1$. There are only finitely many solutions satisfying **all three** bounds $X\ll a\ell^{1+u}$, $K\ll\ell^v$, $V\ll a\ell^w$, with fixed implied constants. For example all three parameters can grow beyond their earlier constant bounds when $u=v=w=1/8$. If $K$ is bounded and the product of the full prime powers at seed primes above $Z$ is polynomially bounded in $2^a+1$, any infinite sequence would require $X\ge a(\log a)^{2-o(1)}$. [Fixed-modulus bounds](large-seed-valuation-budget.md)

## Medium-prime valuations

Assume the three bounds along a sequence with $a\to\infty$. Choose $w+v<\nu<1-u-v$. Use $E=a\exp(-\alpha\ell/\log\ell)$ and $y=\exp(\beta\ell/\log\ell)$, where $0<\beta<\alpha$ and $\gamma+\alpha<\kappa<1/104$. Now take $z=\exp(\ell^\nu)$. Eventually $z<y<X^{1/100}$, since the unconditional [outside bound](outside-prime-growth.md) gives $X\gg a\ell$. The uniform component estimate and exact allocation of large successor factors still give
$$
 \sum_{z<q\le y} v_q(n) \le yE+(1+o(1))V/\log z
      = O(a\ell^{w-\nu}) .
$$
Here $Z>X$ even for the larger range of $X$. [Smooth-part estimate](cyclotomic-smooth-mass.md) · [Allocation to seed primes](large-seed-valuation-budget.md)

## Uniform sieve as the dyadic order increases

Choose the integer $J$ by $\ell^{u+1}\le 2^J<2\ell^{u+1}$. For each $0\le t<J$ let $h=2^t$. An outside source $p$ with $v_2(v_p(n))=t$ that has a divisor $q\in(z,y]$ of $p^h+1$ uses one of the medium-prime valuations. The number of such charged sources **across all** $t$ is $O(a\ell^{w-\nu})$.

For the rest use the same excluded-residue sieve as in the fixed-modulus argument. Omit the sources $p\le X^{1/100}$ at cost $O(X^{1/100})$. The number of uncharged sources for each $h$ is
$$
  O\left(\frac{X}{\log X}\frac{\log z}{\log y}\right)
$$
uniformly for $h<2^J$. Here are the uniformity details. For $s\in(z,y]$ the modulus $2h=O(\ell^{u+1})$ is bounded by $(\log s)^A$ for some fixed $A>(u+1)/\nu$. The Siegel–Walfisz theorem and partial summation therefore give, uniformly in these $h$,
$$
 h\sum_{z<s\le y,\ s\equiv1\bmod 2h}\frac1s
       =\log(\log y/\log z)+o(1),\qquad
 h\sum_{z<s\le y,\ s\equiv1\bmod 2h}\frac{\log s}{s}
       =O(\log y),
$$
with prime indices. The main terms use $\varphi(2h)=h$. After multiplying by $h$, the endpoint and integrated PNT errors still tend to zero in the first display estimate: the exponential decay from $\sqrt{\log z}=\ell^{\nu/2}$ dominates every fixed power of $\ell$. The quadratic error in the logarithm of the sieve product is $O(h^2/z)=o(1)$. Thus the full sieve weight is bounded below by a constant times $(\log X)(\log y/\log z)$. The expected logarithm of its squarefree moduli is at most $(1+o(1))\log(X^{1/100})+O(\log y)$ uniformly. Truncation at $\sqrt X$ retains at least half the weight. This proves the count by Montgomery–Vaughan. [Siegel–Walfisz theorem, Koukoulopoulos, chapter 12](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=129) · [Montgomery–Vaughan, Corollary 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Let $N_{\rm low}$ count all outside sources with $2^J\nmid v_p(n)$. Summing over $J=O(\log\ell)$ possible values of $t$ gives
$$
 N_{\rm low}\ll a\ell^{w-\nu}+
            a\ell^{u+\nu-1}(\log\ell)^2+X^{1/100}.
$$
Our choices of $\nu$ make both main exponents strictly smaller than $-v$. In particular $N_{\rm low}=o(a/(\ell^v\log\ell))$.

Their binary weight is $o(a)$. Truncate $v_2(p+1)$ at $H=\lceil(u+2)\log_2\ell\rceil$; the truncated sum is at most $H N_{\rm low}$. For higher powers of two use Brun–Titchmarsh through $\sqrt X$ and direct integer counts above it. The total excess over $H$ among all primes up to $X$ is $O(2^{-H} X/\log X+\sqrt X+\log X)=o(a)$. Seed primes have total binary weight $o(a)$. Therefore $(1+o(1))a$ outside primes have exponent divisible by $2^J$, and each supplies one binary unit.

## The excluded residue class cannot receive enough factors

Brun–Titchmarsh bounds the number of primes at most $X$ congruent to one modulo $2^{J+1}$ by $O(X/(2^J\log X))=o(a)$. The remaining $(1+o(1))a$ high-exponent outside primes demand full prime powers of aggregate logarithm at least $(1-o(1))2^J a\ell$, using the factorial lower bound on the product of distinct bases.

All those powers must divide the binary seed times the successors of odd primes with exponent not divisible by $2^J$. Every such exponent is at most $2^{J-1}K$. The outside donors have total log-successor size $O(2^J K N_{\rm low}\log X)=o(2^J a\ell)$. The seed donors have total size $O(2^J K a)=o(2^J a\ell)$ by $v<1$ and $\sum_{p\mid S}\log p\le\log S$. The binary seed adds $O(a)$. These estimates contradict the demand. [Exact divisibility in Lean](ResidueClassPayments.lean)

The contradiction bounds $a$ for the displayed class, and the event's bounded-exponent theorem makes the set finite. To obtain the boxed inequality, suppose it fails by a fixed $\epsilon$ along a sequence. Take the logarithms of the three positive factors $1+X/(a\ell)$, $1+K$ and $1+V/a$ and divide by $\log\ell$. They admit a convergent subsequence with nonnegative limits whose weighted sum, with weights $1,2,1$, is at most $1-\epsilon$. Choose $u,v,w$ slightly above those limits and still satisfying $u+2v+w<1$. The three bounds just excluded would all hold. The case in which the boxed lower bound is met remains open. [Full event problem](https://lefttosolve.com/p/Erdos1052.erdos_1052)
