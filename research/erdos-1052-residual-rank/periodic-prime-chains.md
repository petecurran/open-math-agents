# Repeating dyadic prime chains and Wieferich primes

Fix a repeating list of positive jump exponents. Starting at any odd prime, take successive steps $x' = 2^h x-1$, requiring every endpoint to be prime. The starting prime may vary. A list containing a jump greater than one satisfies both of the following statements.

* If its primitive binary period has at most 1,212 positions, the chain has a uniform length bound depending only on the list.
* For a list of any period to admit arbitrarily long prime chains, there must be a prime $p$ different from 1093 and 3511 such that $p$ divides $2^s-1$ and $p^2$ divides $2^{p-1}-1$, where $s$ is its primitive binary period. Such a $p$ is called a base-two Wieferich prime. Dorais and Klyve proved computationally that every further such prime exceeds $6.7\times10^{15}$. [Wieferich prime search](https://digitalcommons.cwu.edu/math/66/)

The period counts individual doublings. A jump $h$ contributes $h-1$ zeros followed by a one, corresponding to $h$ doublings and a subtraction on the last doubling. Repetitions and cyclic shifts of the same list have the same primitive period. The list consisting only of $h=1$ has the constant binary word of ones and lies outside these statements. The argument applies to one fixed repeating list at a time. The main Erdős problem and the formal proof covering arbitrary switching in the 128/2048 branch remain open. [Erdős #1052](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [128/2048 graph reduction](https://github.com/lefttosolve2/open-math-agents/pull/150294)

## From a period to a prime obstruction

Choose a phase ending at a prime endpoint. Write $b$ for the integer with the primitive $s$ binary digits, $M=2^s-1$, and $d=M/\gcd(M,b)$. We have $0<b<M$. A period acts by $x\mapsto 2^s x-b$. A shorter rotation by $t$ fixes all the digits exactly when $M\mid b(2^t-1)$, or equivalently $2^t=1\pmod d$. Thus 2 has order $s$ modulo $d$, and $s\le\varphi(d)<d$.

Suppose a prime $p\mid M$ does not divide $b$. The period map sends $x$ to $x-b$ modulo $p$. In any $p$ consecutive period boundaries there is a multiple of $p$. Two disjoint runs of $p$ boundaries would contain two different primes divisible by $p$, since the endpoints strictly increase. This gives fewer than $2p$ prime boundaries. Consequently arbitrarily long chains require every prime divisor of $M$ to divide $b$. In that case $d$ divides $E=M/\operatorname{rad}(M)$. [Lean translation and prime-boundary proofs](PrimeChainPrimitivePeriod.lean)

For an odd prime $p\mid M$ the lifting-the-exponent formula bounds
$$v_p(M)\le v_p(2^{p-1}-1)+v_p(s).$$
Indeed, $2^s-1$ divides $(2^{p-1})^s-1$. The valuation of the latter is the right-hand side. If $M$ has no Wieferich prime factor, then $E\mid s$. This would give $d\le s$. The resulting translation-or-Wieferich theorem is kernel-checked. [Lean valuation proof](PrimeChainPrimitivePeriod.lean)

## Excluding 1093 and 3511 as sufficient exceptions

Assume every Wieferich prime dividing $M$ is among 1093 and 3511. Let $W$ be the product of those present. The powers of 2 have orders 364 and 1755 modulo the two primes respectively. Direct modular powering verifies $v_p(2^{p-1}-1)=2$ at both. The valuation bound therefore gives
$$d\mid W\gcd(s,2^s-1),\qquad d\le Ws.$$
The case $W=1$ already gave a contradiction. For the other three cases, $s$ is respectively a multiple of 364, 1755, or their least common multiple 49,140.

A fixed schedule admitting arbitrarily long chains has a cyclic path on units modulo 15. A bounded prefix may contain the primes 3 and 5 themselves. Subsequent prime endpoints are greater than 5, and a sufficiently long tail repeats a residue at the same schedule phase. Modulo 3 an infinite path eventually stays at residue 1 and uses odd $h$. Modulo 5 the resulting transitions eventually stay at residue 1 with $h=1\pmod4$ or at residue 3 with $h=3\pmod4$. Since the schedule repeats, all cyclic gaps between successive ones in its binary word lie in the same class modulo 4. [Modular transitions](prime-chain-sieve.md) · [Lean tail lemma](PrimeChainPhase.lean)

Let $F_j(k)$ count length-$k$ binary strings in which successive ones have separation $j$ modulo 4, with $j=1$ or 3. Initial and final zeros are unrestricted. The number $A_j(k)$ of such strings ending in a one is 1 plus the sum of $A_j(k-h)$ over positive $h<k$ with $h=j\pmod4$. Then $F_j(0)=1$ and $F_j(k)=F_j(k-1)+A_j(k)$.

The $s$ distinct rotations of the rational binary expansion $b/M$ have denominator $d$. For a given $k$-digit prefix their values lie in a half-open interval of length $2^{-k}$. At most $\lceil d/2^k\rceil$ fractions with this common denominator lie in that interval. Hence
$$s\le F_j(k)\lceil d/2^k\rceil\le F_j(k)(Ws/2^k+1).$$
When $2^k>F_j(k)W$, this gives an explicit upper bound on $s$. All comparisons below use integers or exact rational numbers.

| Gap class | $W$ | Width $k$ | Upper bound on $s$ | Multiples of the required order to inspect |
| --- | ---: | ---: | ---: | ---: |
| 1 | 1093 | 25 | 19,555 | 53 |
| 1 | 3511 | 28 | 53,337 | 30 |
| 1 | 3,837,523 | 47 | 23,551,380 | 479 |
| 3 | 1093 | 20 | 272 | 0 |
| 3 | 3511 | 22 | 435 | 0 |
| 3 | 3,837,523 | 36 | 7,411 | 0 |

For each remaining $s$, take $D=W\gcd(s,2^s-1)$ as a common denominator for all rotations. The same prefix bound with $D$ in place of $d$ applies. Also 2 must have order at least $s$ modulo $D$, since $d\mid D$. The program checks $2^s=1\pmod D$ and discards every proper order by trying $s/q$ for the prime divisors $q$ of $s$. Two pairs survive these tests.

| $s$ | $D$ | Numerators passing the first prefix test | Passing 75 digits | Having full period $s$ among those passing 75 digits |
| ---: | ---: | ---: | ---: | ---: |
| 1,092 | 298,389 | 998 | 42 | 0 |
| 49,140 | 47,143,970,055 | 284,111 | 42 | 0 |

For this final check, enumerate allowed prefixes through the bit length of $D$. For each prefix $v$ of length $k$, integers $r$ with that prefix in $r/D$ satisfy $Dv\le2^k r<D(v+1)$. Empty intervals can be dropped immediately. At the final depth each interval contains at most one numerator. Check the first 75 digits of every such fraction, then the order modulo $D/\gcd(r,D)$ for each survivor. This exhausts all cases allowed by the two named exceptions. [Replay with Python's standard library](verify_periodic_prime_chains.py)

## Unconditional range through 1,212

The factor lists reconstruct each $2^s-1$ by multiplying the recorded factors of $\Phi_t(2)$ for all divisors $t$ of $s$. The replay proves primality of all 4,302 distinct listed factors with PARI/GP. For $2\le s\le1212$, the only cases with $E\nmid s$ have $(s,E)$ equal to $(364,1093)$, $(728,1093)$ and $(1092,298389)$. This uses numerical factors from the Cunningham Project. [Main tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) · [Large-prime appendix](https://homes.cerias.purdue.edu/~ssw/cun/appa1126.txt) · [Replay data](period-span-cyclotomic-factors.json)

At an exceptional span, every word escaping translation has a fraction $b/M=r/E$ for some integer $0<r<E$. Partition those numerators into doubling orbits modulo $E$. The three cases respectively give 3, 0 and 270 orbits of the required primitive length. Every such orbit has two successive cyclic ones separated by an even distance, which is impossible on a cyclic path of units modulo 3. This independently establishes the entire finite range, allowing jumps of size one in mixed lists.

The nine patterns in the 128/2048 event reduction have binary spans 7, 11, 105, 167, 273, 441, 571, 655 and 1,087. Thus all nine also follow from the finite-range theorem as obstructions to indefinite repetition. The event's separate word checks supply substantially smaller, specified numbers of repetitions. [Registered word catalog](prime-chain-periods-forward.json)

From this directory, run the following commands. The first checks the arbitrary-period argument. The second also rechecks all factor products, primalities and exceptional orbits.

```sh
python3 verify_periodic_prime_chains.py
python3 verify_periodic_prime_chains.py --gp /path/to/gp
```

Lean checks the translation theorem, its valuation criterion, the prime-boundary bound and the modulo-15 tail. The prefix enumeration and the 1,212-span factor audit use the separate exact replay.

## Chains whose jump patterns may change

There is also a uniform bound for a class of chains whose full schedule need not repeat. Suppose every jump exponent lies between 2 and $H$. Let $k\ge1$ with $kH\le1212$. If the entire list of jumps contains at most $k$ distinct consecutive blocks of $k$ jumps, then its length is at most
$$k(2^{kH+1}+5).$$
For example this covers exponents from 2 through 16 when at most 75 different 75-jump blocks appear. The bound is deliberately coarse.

To see this, use the observed $k$-jump blocks as vertices and the observed one-step shifts as edges. Within a strongly connected component containing a cycle, every vertex can take at least one internal edge. If some vertex could take two different letters internally, every suffix of that vertex of length $j<k$ could also take two letters. Every other length-$j$ suffix in the component can take at least one. Those extensions are distinct across different suffixes. Starting from the empty suffix, there must therefore be at least $k+1$ different $k$-jump blocks in that component. This is the finite counting argument behind Morse–Hedlund periodicity. [Kernel-checked branching lemma](PrimeChainWordCounts.lean) · [Morse and Hedlund, *Symbolic Dynamics*](https://doi.org/10.2307/2371264)

Consequently every such component is a single directed cycle, and the path can visit each component only once. For a cycle of $c$ vertices, its $c$ jumps have at most $cH\le kH$ binary positions and contain a zero. Each complete circuit therefore follows a word covered by the finite-range result. If there is a translating prime, it is at most $2^{kH}-1$, so $2^{kH+1}$ complete circuits are impossible. In the remaining case the word has an even jump. Beyond the prime 3 a path can use at most one even jump, since modulo 3 it must move from 2 to 1 at that jump and then stay at 1. Three complete circuits are already impossible. Any partial circuit and its initial vertex fit within $c(2^{kH+1}+4)$ visited vertices. A singleton component without a loop is visited just once. The sum of the component sizes is at most $k$, and at most $k-1$ initial jumps precede the first window. This gives the displayed bound, also when the chain has fewer than $k$ jumps.
