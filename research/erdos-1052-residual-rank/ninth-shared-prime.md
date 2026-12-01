# The ninth shared odd prime in a solution coprime to three

Let $n$ be unitary perfect, $a=v_2(n)$, and suppose $3\nmid n$. List its shared odd primes in increasing order. A shared prime divides the successors of two distinct full components. There are at least nine. Write $P$ for the ninth, $B$ for the eight smaller shared primes, and $H=\sum_{q\text{ shared},\ q\ge P}1/q$. Then there are absolute constants $c,C>0$ such that
$$
 1+H\ge c\log P,\qquad P\le C(\log(a+3))^C.
$$
There is a stronger restriction on the actual number of suppliers. Fix $\eta>0$ and take $W(q)$ as in the [simple-supplier estimate](simple-supplier-concentration.md). For all sufficiently large $P$, **one shared $q\ge P$ divides $p+1$ for at least $W(q)\exp(P^c)$ distinct simple prime leaves $p$ of $n$**, with some absolute $c>0$ (the threshold can depend on $\eta$). Thus $v_q(n)$ is at least that large. Both the eight exceptional primes and $q$ may vary. The same conclusions apply with the sixth or seventh shared prime and the corresponding five- or six-prime prefix. For general unitary perfect numbers the supplier conclusion applies to the **least** shared prime as it tends to infinity. These are necessary conditions on any further solutions. [Eight-prime exclusion](three-free-shared-primes.md) · [Unrestricted forest estimate](least-shared-prime.md)

## A lower bound for the abundance lost at the remaining leaves

Use the existing forest of full odd powers. Call a leaf $x$ additional if the odd part of $x+1$ uses a prime outside $B$. Write $J=\sum 2/(x+1)$ over the additional leaves. Then
$$
 J>2/199.
$$
The existing exact eight-prime replay takes the reciprocal budget $h=1/200$. At any partial prefix $E\subseteq B$, if there are $s$ more named primes at least $t$, the excess between the geometric upper bounds at budgets $h$ and zero is
$$
 2\prod_{r\in E}(1-1/r)^{-1}(1-1/t)^{-s}\frac h{1-h}\ \ge\ \frac{2h}{1-h}.
$$
The zero-budget bound accounts for all not-yet-counted leaves supported on the actual eight primes. An upper bound $J\le2h/(1-h)$ would therefore give the same contradiction at every successful stopping point in the existing replay, including full prefixes with $s=0$. The bound for the product of paths uses $\prod(1-z_i)\ge1-\sum z_i$. This proves the claim. The five- and six-prime calculations give $J>2/59$ and $J>2/99$, respectively, in exactly the same way.

Every additional leaf satisfies $x+1\ge2P$. The total weight from prime powers $x$ of exponent at least two is $O(P^{-1/2})$, by splitting their bases at $\sqrt P$. For large $P$ there is thus an absolute $h_0>0$ such that the **simple prime** additional leaves contribute $\sum_p1/p\ge h_0$. The simple-leaf collection in the unrestricted case has this same property, using the earlier forest bound at its least shared prime with $B$ empty. [Unrestricted lower bound](least-shared-prime.md)

## How large a supplier count is necessary?

Each prime leaf in this collection has $p+1$ free of odd primes below $P$ except the at most eight primes in $B$. Count its suppliers at each $q\notin B$ by $d_q$, and put $D=\max(\{1\}\cup\{d_q/W(q):q\notin B\})$. Positive counts here occur only at shared primes $q\ge P$. The uniform tail bound shows $D\to\infty$ as $P\to\infty$; otherwise the entire reciprocal mass above $2P-1$ would vanish. The part at $p>D^2$ now tends to zero. Consequently a fixed positive reciprocal mass lies between $P$ and $D^2$.

In each interval $[t,2t)$ starting at $t\ge P$, apply the two-level sieve with $y=\min(P-1,t^{1/4})$. Then $\log y\gg\log P$ and the reciprocal weight there is $O(1/(\log t\log P))$. Summing only up to $D^2$ gives
$$
 h_0/2\ \ll\ \frac{1+\log(\log(2D^2)/\log P)}{\log P}.
$$
Thus $\log D\ge P^c$ for some absolute $c>0$ and sufficiently large $P$. Taking a maximizing $q$ proves the supplier bound. Each donor is an odd component of $n$, so $D\le a+1$, giving the bound on $P$ as well. [Two-level sieve and the uniform tail](simple-supplier-concentration.md)

## The sum over the remaining primes

For the bound in terms of $H$, count additional prime leaves up to $t$ by allowing every prime whose shifted odd part is supported on the full shared set. Ford's shifted-prime estimate used in the earlier proof gives
$$
 \ll \frac{t}{\log^2 t}\exp\left(\sum_{q\le t,\ q\text{ shared}}\frac1q\right).
$$
The eight primes in $B$ contribute a bounded factor. Above $P$ the exponential is at most a constant times $\min(e^H,\log t/\log P)$ by Mertens' bound. Partial summation starting at $P$ bounds the reciprocal mass by $O((1+H)/\log P)$. Comparing with $h_0$ proves the claim. [Ford, Corollary 3](https://www.ford126.web.illinois.edu/wwwpapers/HR_shift.pdf) · [Partial summation details](least-shared-prime.md)

## Many suppliers in each residue class and at high exponent

Fix a modulus $m$, a reduced class $b\bmod m$, integers $J\ge0$ and $k\ge1$. For all sufficiently large $P$, there is a shared prime $q\ge P$ in that class with $2^J\mid v_q(n)$ such that at least
$$
 \exp(P^c)\exp\big((\log q)^k\big)
$$
distinct simple prime leaves supply $q$. The threshold can depend on the fixed parameters. This also applies to the least shared prime in the unrestricted forest case.

For each $0\le j<J$ choose nine different odd primes $\ell_{j,i}\equiv1\pmod{2^{j+1}}$, all distinct across $j$ and coprime to $m$. Dirichlet's theorem supplies them. Refine the class $b$ by prescribing at each such prime a residue of exact order $2^{j+1}$. Call the resulting fixed reduced class $A$; its prime density $\alpha$ is positive. If $q\in A$ and $v_2(v_q(n))=j$, each corresponding $\ell_{j,i}$ divides $q^{v_q(n)}+1$. For large $P$ at least one of the nine test primes lies outside $B$ and below $P$. It cannot have two suppliers. Therefore for each $j$ at most one such $q$ occurs. Adjoin these at most $J$ exceptional $q$ to the eight primes already excepted.

Use the whole collection of simple additional leaves, but count their suppliers only at the remaining $q\in A$. Let $D_A$ be the maximum of one and $d_q/\exp((\log q)^k)$ there. At $t=D_Au$ take $\log y=c_k(\log u)^{1/k}$ with $c_k>0$ small. Then $y\exp((\log y)^k)\le\sqrt u$. As before the charged leaves in the interval cost $O(u^{-1/2})$ in reciprocal weight. For the uncharged leaves there are no prime factors of $p+1$ in $A$ below $y$ except for the bounded exceptional list. Ford's estimate with these classes removed from the allowed prime set, and Mertens' theorem in the fixed progression, give a count of
$$
 O_{A,J}\left(\frac{t}{\log t\,(\log y)^\alpha}\right).
$$
Indeed the exponential sum over allowed reciprocal primes up to $2t+1$ is $O_{A,J}(\log t/(\log y)^\alpha)$. The resulting dyadic reciprocal tail above $D_AU$ is $O_{A,J,k}((\log U)^{-\alpha/k}+U^{-1/2})$. It tends to zero uniformly. The lower mass between $P$ and $D_A^2$ and the same two-level sieve up to $P-1$ force $\log D_A\ge P^c$ as before. Every counted nonexceptional $q\in A$ has the required exponent. The same partial summation also gives a reciprocal sum $\gg_{m,J}\log P$ over these high-exponent shared primes, by omitting the chosen reduced class from the other prime factors and splitting the integral at $v=\exp(H_A/\alpha)$, exactly as in the unrestricted argument. [Residue-class integral](least-shared-prime.md) · [Mertens in a fixed progression](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

The rational margin used at each prefix is proved in Lean as `leaf_margin`. The large-sieve and residue-class arguments above are written proofs. [Lean source](SupplierConcentration.lean) · [Finite arithmetic controls](supplier_weight_controls.py)
