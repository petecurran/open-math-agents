# Finiteness from arithmetic relations between the roots of the simple-prime forest

Fix an odd cofactor $m$, consisting of full prime-power components. All odd primes outside $m$ must occur exactly once. This includes the case where $m$ is precisely the repeated odd core. Write $C=\sigma^*(m)$. In the forest of the remaining primes, $q$ is a child of $p$ when $q\mid p+1$. Every prime has at most one parent, by its valuation in the unitary perfect identity.

Partition the whole trees arbitrarily into nonempty groups. For group $i$, let $R_i$ be the product of its root primes, $H_i=\sum v_2(p+1)$ over its vertices, and $b_i$ the product of the odd factors of the increments supported on $m$, with multiplicity. Define $z_i=R_i/2^{H_i}$. Then $\prod b_i\mid m$, and
$$
 0<z_i<b_i\le m,\qquad
 \prod_i z_i=\lambda(1+2^{-a}),\qquad
 \lambda=\frac{C\prod_i b_i}{2m}.
$$
Indeed, internal simple factors cancel in each group's abundance, leaving $2^{H_i}b_i/R_i$. Each group's abundance is also strictly less than two, so $R_i>b_i2^{H_i-1}$. The product of these abundances, the binary abundance and $C/m$ is two.

**For fixed $m$ and $d\ge0$, there are only finitely many unitary perfect numbers that admit at least two such groups with $2^d(z_i-z_j)$ integral for every pair of groups.** There is no bound on the number of groups, their internal branching, or the number of primes. For weights exceeding $d$, this condition forces all the $H_i$ equal to some $H$ and the $R_i$ congruent to one another modulo $2^{H-d}$. This follows from the odd numerators of the reduced fractions. The general fixed-core problem still permits independent normalized root values.

To prove the statement, distinct groups have distinct $z_i$, since their nonempty products of roots are odd, pairwise coprime and greater than one. There are finitely many possible differences from the smallest $z_i$, all in the fixed grid between 0 and $m$. This also bounds the number of groups. Fix the differences $t_i$, including zero, and one of the finitely many values of $\lambda$. Put $T=\min_i z_i$. The polynomial
$$
                     f(T)=\prod_i(T+t_i)-\lambda
$$
takes the value $\lambda2^{-a}$. It has a simple positive real root because the product starts at zero and is strictly increasing with positive derivative on the positive real axis. Since it has degree at least two it has two distinct algebraic roots $\alpha,\beta$.

In its splitting field enlarge a finite set of places to contain the archimedean places, the primes above two, the denominators of the coefficients, and every place at which $\lambda$ or $\alpha-\beta$ is not a unit. The monic polynomial has integral roots outside this set. The dyadic rational $T$ is integral there too. Since $f(T)$ is a unit outside the set, each factor $T-\alpha$ is a unit there. Thus $(T-\alpha)/(\beta-\alpha)$ and $(\beta-T)/(\beta-\alpha)$ are two such units summing to one. The two-variable $S$-unit theorem gives finitely many possibilities. Each $T$ fixes $a$; the team's bounded-exponent theorem finishes the proof. This step uses a classical external theorem. [Evertse on equations in two units](https://ir.cwi.nl/pub/2471/2471D.pdf) · [Accepted bounded-exponent result](https://lefttosolve.com/p/Erdos1052.erdos_1052.R3.H1)

The same proof works on a fixed rational affine line $z_i=u_iT+v_i$ with at least two nonconstant coordinates, including slopes of different signs. Choose a nonconstant coordinate to parameterize the line, so the parameter is integral outside fixed finitely many places. When the nonzero slopes all have the same sign, orient the line to make them positive. On the interval where all coordinates are positive, their product goes from zero to infinity with positive derivative. With slopes of both signs this interval has two finite endpoints where the product vanishes, and the value at an actual completion exceeds $\lambda$. Hence there are two distinct real crossings. Constant coordinates are positive. In either case the polynomial obtained after subtracting $\lambda$ has two distinct roots. Its fixed leading coefficient can be included among the units.

## Two exhaustive classifications

**87,360 is the only solution** in either of the following classes, for any fixed odd cofactor $m\le100001$ and exactly two rooted trees of remaining simple primes.

* The two losses $b_i-z_i$ are equal. This includes two pure prime chains with arbitrary lengths and jumps when both follow the same sequence of jumps. The two trees may instead branch.
* The odd part of $C$ does not divide $m$. Let $q$ be the least prime dividing $\operatorname{oddpart}(C)/\gcd(\operatorname{oddpart}(C),m)$. The second tree's total binary weight is at most twice the weight under $q$. Every actual solution in this class has $q$ as a root. In particular the condition holds whenever the weights are within a factor of two.

For the first class the odd numerators force $H_1=H_2=H$. The losses and distinct roots give $P<Q$ and $b<d$ with $Q-P=(d-b)2^H$. Put $A=\operatorname{oddpart}(C)bd$ and reduce $A/m=u/v$. The equations become
$$
        a=2H+v_2(C)-1,\qquad PQ=(u/v)(2^a+1).
$$
For $u>1$ a prime divisor of $u$ is one endpoint, while both endpoints exceed $2^{H-1}$. This bounds $H$ by the bit length of $2u$. For $u=1$ set $t=v_2(C)-1$, $y=(P+Q)/2$ and $K=v((d-b)/2)^2+2^t$. Then $vy^2=K4^H+1$. Distinct admissible $b,d$ require $m>1$, so $t\ge0$.

If $v\ne1\bmod8$, only $H=1$ needs checking since the endpoints agree modulo eight at $H\ge2$. If $v=s^2$, one of the two neighbors of the odd number $sy$ has binary valuation one. Its odd part divides $K$; enumerating these divisors gives all $H$. If $vK$ is square, the two positive factors of $(vy)^2-vK4^H=v$ bound $2^H$ by $v$. In the remaining profiles the code checks whether $v$ ever divides the seed, then uses small odd primes to sieve the discriminant $(Q-P)^2+4PQ$ for a square and $PQ$ for nonzero residues. Every test uses a complete period. The few small $H$ where a root could equal a sieve prime are checked directly. All 602,687 profiles closed. The unique representation has $m=21$, $b=3$, $d=7$, $H=1$, and roots 5 and 13.

For the second class the odd excess from $C$ divides the product of the two distinct roots. The root $q$ and its entire tree are fixed: factor its increment, allocate the odd factors supported on $m$, and descend through every remaining prime. Reject repeats and collisions. Once its weight $h$ and debit $b$ are known, enumerate each $1\le H\le2h$. For the remaining debit $d$ dividing $m/b$ the second root is $Q=(2^a+1)\operatorname{oddpart}(C)bd/(mq)$, with $a=H+h+v_2(C)-1$. Its primality and tree are checked exactly. The 49,820 nonclosed cofactors gave five representations, all of 87,360, with $m$ equal to 5, 13, 35, 39 or 65. More generally, for fixed $m$ with this excess, a fixed bound on the ratio of maximal to minimal tree weight gives finiteness even with arbitrarily many trees: the forced root has fixed weight and every root is now bounded by $m2^{\max H_i}$.

The two replays reconstruct every candidate's odd prime support and test the full unitary-divisor identity. They also independently extract the eligible representations from the five known numbers. Their dependencies are Python 3, GNU coreutils, and the linked files from this revision. The algebraic identities have separate Lean checks. [Equal-loss replay](equal_tree_losses.py) · [Forced-root replay](nonclosed_two_roots.py) · [Lean identities](NormalizedForestRoots.lean)
