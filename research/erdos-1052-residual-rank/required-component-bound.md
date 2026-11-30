# A finite search using only prime bases that already divide a known increment

Fix the binary exponent of a unitary perfect number. At every incomplete consistent partial factorization, at least one already required odd prime has a bounded full power. An explicit bound depends only on the current rational abundance, the number of required bases and the number of free slots. This gives a second complete algorithm for a fixed binary exponent. Every trial base is obtained by factoring an earlier increment.

Use the notation of the [low-exponent census](small-binary-exponents.md). The missing abundance is a reduced fraction $T=A/B>1$. Let $U$ be the odd primes dividing the numerator of the current abundance but outside the known components. Write $u=|U|$ and let $s$ be the remaining binary valuation budget minus $u$. At a proper partial factorization of an actual solution $u>0$. Otherwise the current numerator divides twice its denominator, whereas $1<T<2$. Every completion uses the $u$ required components and at most $s$ others.

Let $V$ be the product of the abundance factors $1+1/x$ over the other components. The missing required components ensure $V<T$. Set $g=1-V/T$. For $s\ge1$ put $C=2As$. Then

$$
 g\ \ge\ \frac{1}{2A\,C^{2^s-1}}.
$$

Indeed, order the optional components by increasing numerical value. At a prefix write its abundance as $P_i/D_i$ with $D_i$ the product of those $i$ components. Its relative deficit $d_i=1-BP_i/(AD_i)$ is at least $1/(AD_i)$ by integer separation. If a next component $x$ exists, the finite product deficit inequality gives $d_i\le g+s/x$. To see this, write the prefix abundance divided by $T$ as $(V/T)z$, where $z$ is the product of $y/(y+1)$ over the optional suffix. Then $d_i-g=(V/T)(1-z)\le\sum_y1/(y+1)\le s/x$. If $g<1/(2AD_i)$, this forces $x\le2AsD_i$ and hence $D_{i+1}\le CD_i^2$. Starting from $D_0=1$ gives $D_i\le C^{2^i-1}$ until the first failure of the strict inequality. At the full prefix $g=d_i\ge1/(AD_i)$, so there must be such a failure. This proves the bound. [Lean checks of the rational and prefix inequalities](RequiredComponentBound.lean)

Since $V/T$ also equals the product of $y/(y+1)$ over the required components, $g\le\sum_{y\text{ required}}1/(y+1)$. Some required power is therefore at most $u/g$. For $s=0$ use $g=1-B/A$. For $s=1$, if all components are at least $L$, let $z=\max(L,\lfloor B/(A-B)\rfloor+1)$. Then $g\ge 1-B(z+1)/(Az)$, since this is the largest admissible single optional factor below the target. For any $s$ a simpler bound is $g\ge 1-B/A-s/(L+1)$ when the right side is positive.

Enumerate powers up to the resulting bound at every base in $U$, and check each consistent choice after factoring its increment. The positivity of $u$ and the bound guarantee that every genuine completion occurs among these branches. Each step uses at least one factor of 2 in the numerator of the unitary divisor sum. The tree consequently terminates. This constructive form of bounded-exponent finiteness can have very large bounds; it supplies no uniform bound on the binary exponent. The separate ordered census uses smaller numerical bounds on its search cases.

Run `python3 required_component_gap.py` to check the bounds at all 2,069 proper binary-containing partial factorizations of the five known examples and on 20,770 rational products. [Exact checks](required_component_gap.py)
