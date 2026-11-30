# The only tripling of the binary exponent at the same repeated odd core

**Theorem.** Suppose two unitary perfect numbers have the same repeated odd prime powers. If their binary exponents are $a$ and $3a$, the numbers are **60 and 87,360**, respectively. More generally these are the only such pair in which the larger exponent is an odd multiple of the smaller one and the multiplier is divisible by three.

The repeated odd core means the product of the exact odd prime powers of exponent at least two. The theorem allows arbitrary cores, binary exponents and numbers of simple primes. It addresses the live team's comparison of completions at a fixed core. @itsrainingmani developed the balanced-divisor and common-extension comparisons in team notes 804655–804712, 805572–805604 and 809944. Here we use the [unique expansion of the support difference](common-core-exponent-pairs.md) to determine the entire added prime chain for a tripling. [Team board](https://lefttosolve.com/p/Erdos1052.erdos_1052)

## The tripling forces a chain

Put $x=2^a$ and $K=(x^3+1)/(x+1)=x^2-x+1$. Write $X_p=(p+1)/p$ at odd primes. Cancelling the binary and common repeated parts in the two abundance identities gives

$$
   \frac{\prod_{p\in S_{3a}} X_p}{\prod_{p\in S_a} X_p}
    =\frac{2^{2a}}{K},
$$

where $S_i$ contains the odd primes of exponent one. Expand the odd integer $K$ by replacing each prime occurrence $p$ with $(p+1)/X_p$, recursively factoring each increment. All odd children are smaller than their parent. This yields $K=2^{w(K)}\prod X_p^{-m_K(p)}$. Independence of the $X_p$ and 2 shows that $w(K)=2a$ and that $m_K(p)={\bf1}_{S_{3a}}(p)-{\bf1}_{S_a}(p)$. Thus no prime occurs twice in this forest. Every vertex is an added simple prime and none is removed.

Each added prime $p$ satisfies $p>2^a$ because $X_p$ is at most the whole added abundance $(1+2^{-a})/(1+2^{-3a})<1+2^{-a}$. Each leaf is a prime $2^t-1$ and therefore has $t>a$. The weights $v_2(p+1)$ of all vertices sum to $w(K)=2a$. Two leaves would already exceed this budget. A finite nonempty forest with only one leaf is a single path. In particular $K$ must be a prime, the first vertex of the path.

The root equals $1+2^a(2^a-1)$. At a vertex $1+2^i(2^a-1)$ with $2\le i\le a$, the odd part of the increment is exactly $1+2^{i-1}(2^a-1)>1$. Because the forest is a path this odd part must itself be prime and is the next vertex. The last vertex $1+2(2^a-1)=2^{a+1}-1$ has a power-of-two increment. Consequently every one of

$$
                         1+2^i(2^a-1),\qquad 1\le i\le a,
$$

must be prime.

## Large exponents cannot produce this chain

For $a\ge10$, first suppose $10\nmid a$. The order of 2 modulo 11 is 10. Then $2^a-1$ is nonzero modulo 11, and the powers $2^1,\ldots,2^{10}$ run through every nonzero residue. One of the displayed chain terms is a multiple of 11. It exceeds 11.

If $10\mid a$, put $y=2^{a/5}$. The root is $y^{10}-y^5+1$. The integer $y^2-y+1$ is a proper divisor. This follows from the polynomial quotient $y^8+y^7-y^5-y^4-y^3+y+1$ and $1<y^2-y+1<y^{10}-y^5+1$ for $y\ge2$. Thus the root cannot be prime in this case either. [Lean arithmetic certificates](TrilayerObstruction.lean)

At $1\le a\le9$ the only complete prime chains are at $a=1,2$. At $a=1$ its sole vertex is 3, already present in the lower number because $2^1+1=3$ divides twice that number. It cannot be added. At $a=2$ the vertices are 13 and 7. The only lower solution at that exponent is 60 by the classical low-exponent classification, and changing the binary exponent and adjoining 7 and 13 gives $60\cdot16\cdot7\cdot13=87{,}360$. Direct multiplication verifies both unitary sums. [Low-exponent references and independent census](small-binary-exponents.md)

## Every intermediate odd divisor gives another completion

Suppose $a$ and $am$ occur at the same core for odd $m$. If $i\mid j$ with odd quotient and $i<j$, the integer $D=(2^j+1)/(2^i+1)$ satisfies $D>2^{j-i-1}$. Its expansion has $2^{w(D)}=D\prod X_p^{m_D(p)}\ge D$, so $w(D)\ge j-i$. Thus $w_i=w(2^i+1)-i$ is nondecreasing along divisibility with odd quotient. The count vectors $m_i=m_{2^i+1}$ are likewise nondecreasing since the seeds divide each other.

For any divisor $d$ of $m$, $w_a\le w_{ad}\le w_{am}$. The outer weights agree by existence of the two actual solutions, hence all three agree. Also $0\le m_{ad}-m_a\le m_{am}-m_a$ coordinate by coordinate. The last vector consists of distinct primes that can be added at $a$ without affecting its repeated core. Add its indicated subset $m_{ad}-m_a$ and change the exponent to $ad$. The expansion identity gives exactly the missing abundance, so this is a unitary perfect number at the same core.

If $3\mid m$, the intermediate exponent $3a$ occurs. The tripling theorem forces $a=2$, lower solution 60 and empty repeated odd core. Graham's classification at that core gives only 6, 60 and 87,360. Therefore the original larger solution is 87,360 as well. [Graham's squarefree-odd-part classification](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)

As a further restriction, when $a\ge2$ every added tree vertex is $1\bmod3$. Induct upwards from the leaves: its smaller odd children are $1\bmod3$, so $p+1$ is a power of 2 times a number $1\bmod3$, and $p>2^a$ excludes $p=3$. This forces $v_2(p+1)$ odd and $p=1\bmod3$. For odd $a\ge3$ the quotient $(2^{a d}+1)/(2^a+1)$ is $d\bmod3$ for odd $d$, by its alternating polynomial. It is the product of roots $1\bmod3$. Applying this to each prime divisor $d$ of $m$ shows that **every prime dividing the multiplier is $1\bmod3$**.

The forest argument is a written proof. The separate Lean file checks the finite residue cover, the order of 2, the polynomial factorization and inequalities, and all nine small exponents. The unrestricted finiteness question remains open.
