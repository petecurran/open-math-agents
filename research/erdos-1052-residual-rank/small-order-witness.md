# A small exact component outside each tower

Let $n$ be unitary perfect, apart from $6,60,90$, and put $a=v_2(n)$. For every prime $b$ there exists an odd prime divisor $p$ whose order divides no $2b^t$ and whose **entire prime-power component** satisfies
$$
 25\,p^{v_p(n)} < 256(a+1).
$$
When $a=b^h$ the same witness lies outside $2^a+1$. These two statements are unconditional and Lean verifies them end to end. [Lean theorem and nonseed specialization](OrderMassWitness.lean)

The [uniform mass estimate](PrimePowerPeriodEscape.lean) makes the reciprocal sum of all outside components greater than $25/256$. If there are $s$ such components, one must be smaller than $256s/25$. The odd shifts consume at most $a+1$ powers of 2, hence $s\le a+1$. A prime of the seed has order dividing $2a$, giving the specialization.
