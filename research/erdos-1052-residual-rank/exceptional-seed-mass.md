# How much reciprocal mass must lie beyond the smallest exceptional primes?

Write $a=v_2(n)$ and $S=2^a+1$. From the odd prime divisors of a unitary perfect number $n$, remove those that divide $S$ and occur to exponent one in $n$. Call the remaining set $E$. It consists of all odd primes outside $S$ together with all repeated seed primes.

Except for 6, 60, 90 and 87,360, $E$ has at least four primes. Let $p<t$ be its two smallest members. We prove the strict inequalities

$$
\sum_{q\in E,\ q>p}\frac1q>\frac1{19},\qquad
\sum_{q\in E,\ q>t}\frac1q>\frac1{98}.
$$

The second sum exceeds $1/20$ unless $p=3$, $t=7$, both occur to exponent one, $a\equiv6\pmod{12}$, and both 5 and 13 occur to exponent one in $n$. There is no upper bound on the number or size of primes in $E$ in these assertions. The fifth known number is included. The four exceptions and the reduction to $a\ge16$ follow from the [small exponent census](small-binary-exponents.md) and [three-exception classification](three-exceptional-seed-bases.md).

## Bounding all the higher primes at once

For any tail $T$ of $E$, suppose $\sum_{q\in T}1/q\le1/d$. Then every $q\in T$ is at least $d$. Also
$$
\prod_{q\in T}(1-q^{-1})^{-1}\le G=d/(d-1)
$$
by the finite product inequality. This bounds both the geometric sum over tail-supported odd integers and the total unitary gain of the exceptional prime powers in the tail. A simple seed prime $r$ receives its whole valuation from $S$. Consequently $r+1=2^w z$, with $z$ supported on $E$. We have $w\in\{1,2\}$, and $w=1$ for even $a$. The reciprocal sum of allowed successors bounds the gain through $\prod_r(1+1/r)\le (1-\sum_r1/(r+1))^{-1}$.

Put $g(b)=b/(b-1)$. If $p=5$, grant the gain $4/3$ for the root 3 and $6/5$ for the exceptional prime 5. The remaining root sum is at most $(3/4)(g(5)G-1)-1/10$. The subtraction removes the composite candidate $2\cdot5-1$. For $p\ge7$, grant $4/3$ and $8/7$ and use $(3/4)(g(7)G-1)$. If 3 is outside $S$, then $a$ is even. Grant $4/3$ and use $(g(3)G-1)/2$. If 3 is a repeated seed prime, then $a$ is odd and 5 cannot be a seed prime. Grant $10/9$ and use $(3/4)(g(3)G-1)-1/6$, removing the candidate 5. In each case the subtraction of one inside the parentheses removes $z=1$, whose only possible prime root is 3. Multiplying the resulting root gain by the binary gain bound $65537/65536$, the granted gains and $G$ gives at most $1245203/626688<2$ for $d=19$. This proves the first inequality.

Now take $T=E\setminus\{p,t\}$. If $t\ge313$, repeat the four estimates with $g(313)G$ for the geometric sum and $(314/313)G$ for the exceptional gains beyond $p$. All estimates give less than two for $d=20$ and $d=98$. Thus it suffices to examine the pairs $p<t<313$.

The [exact pair calculation](exceptional_seed_bases.py) enumerates the two exponents, binary order classes and valuation capacities as in the [three-exception proof](three-exceptional-seed-bases.md). In tail mode a specified successor can have any number of residual prime divisors at least $d$. A residual prime below $d$ after removing $2,p,t$ rules it out. The upper gain of the tail is $G$. For the omitted roots, use the sum bound
$$
c\left(g(p)g(t)-\sum_{p^it^j\le 10000}(p^it^j)^{-1}+g(p)g(t)(G-1)\right)
$$
with $c=3/4$ for odd $a$ and $1/2$ for even $a$. At either denominator precisely one profile survives. Its two smallest exceptional primes are 3 and 7, both to exponent one, and $v_2(a)=1$.

## The profile with simple 3 and 7

Here $5\mid S$ and 5 is a simple seed prime because $5\notin E$. The successor 6 uses the whole 3-valuation. If $13\mid S$ then 13 too is a simple seed prime, since every member of the tail is at least 20. Its successor 14 uses the whole 7-valuation. All remaining simple seed successors have $w=1$ and nontrivial odd part supported on $T$. Their reciprocal sum is at most $(G-1)/2$.

If $13\nmid S$, each remaining simple seed successor likewise contains a prime in $T$. The only possible nontrivial tail-free odd part is 7 to exponent one, which would give the absent root 13. In this case 7 can occur to exponent at most one in the odd part, giving a sum bound $(1+1/7)(G-1)/2$. Include the gains of 3, 5, 7, and of 13 when present, together with the binary bound and $G$. At denominator 98 the total upper gains are $3211313/1728000$ without 13 and $3211313/1605760$ with 13, both below two. At denominator 20 the bound without 13 is $65537/33024<2$. Presence of 13 forces $a\equiv6\pmod{12}$ by its order at base two. This proves the assertions.

Run `python3 exceptional_seed_mass.py` for the pair enumeration and the rational bounds. [Checker](exceptional_seed_mass.py)
