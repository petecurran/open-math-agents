# A complete census through binary exponent 15

Let $a=v_2(n)$. The unitary perfect numbers with $1\le a\le15$ are exactly **6, 60, 90, and 87,360**. There are no unitary perfect numbers with $a=17,19,21$ either. The search covers all odd primes and all multiplicities, with no upper bound on $n$ or on a prime divisor of $n$. Thus a further solution would require an even binary exponent at least 16 or an odd binary exponent at least 23. The fifth known number has $a=18$.

Subbarao and collaborators established earlier low-exponent exclusions. Wall records the complete list through $a=10$ in section 2 of his 1975 paper. Here a single exact enumeration recovers that range and checks the further values just listed. We claim no priority over other computations. [Subbarao, Cook, Newberry and Weber](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf) · [Wall, section 2](https://doi.org/10.4153/CMB-1975-021-9)

## The complete search

Fix $a$ and some exact odd prime powers with distinct bases, collected in $F$. Let $N/D$ be their combined unitary abundance including the binary factor, before cancellation. Thus $N=(2^a+1)\prod_{x\in F}(x+1)$ and $D=2^a\prod_{x\in F}x$. If $N>2D$, positive further factors cannot complete the product. At equality, direct prime-power multiplication gives a solution. For $N<2D$ the remaining components must have abundance $A/B=2D/N$, written in lowest terms.

Every odd prime in $N$ outside the fixed bases is required in the remaining odd part, to at least its valuation in $N$. At fixed bases reject any valuation exceeding its exact exponent. There remain $k=a+1-v_2(N)$ powers of two available for the increments of additional odd components. Their number is at most $k$. If $U$ denotes the set of required new bases, at most $s=k-|U|$ other bases are possible. A negative $s$ is impossible. If $U$ is empty and $N<2D$, then $N\mid2D$ after the valuation checks, but $1<2D/N<2$.

Enumerate the remaining exact powers in increasing order of their numerical values. If the next one is $x$, then
$$
                 1-\frac{N}{2D}\le\sum_{\mathrm{remaining}\ y}\frac1{y+1}
                      \le \frac{k}{x}.
$$
The first inequality follows from $N/(2D)=\prod_y(1-1/(y+1))$ and the finite product inequality $1-\prod(1-w_i)\le\sum w_i$. Thus $x\le2Dk/(2D-N)$. We also bound remaining reciprocal contributions using the minimum power allowed at each required base and the smallest remaining numerical value for the other $s$ bases. Every rounding in this upper bound is upward. [Lean verification of the product deficit and least-value bound](OrderedComponentGap.lean)

When $k\le2$ the search can instead solve the last equations exactly. One component requires $x=B/(A-B)$. Two require
$$
                   ((A-B)x-B)((A-B)y-B)=AB .
$$
Try positive divisor pairs of $AB$ with the smaller divisor first. Its factorization is already known from $N$ and $2D$. When the number of divisors exceeds the implementation's inexpensive-pair threshold, the ordinary ordered search still covers the node. Exact powers in a purported solution must have distinct prime bases and the completed abundance must equal 2.

For other nodes we enumerate every odd prime power through 350,000 in the allowed numerical interval. Powers at required bases above the table are enumerated separately up to the *mathematically derived* bound. With one free slot, a new optional power above the table must spend exactly one factor of 2 and introduce no other new base. It therefore has the form $2d-1$, where all prime factors of $d$ already belong to the fixed or required bases. The program enumerates all such $d$ up to the stated bound or its secondary cutoff, respecting the remaining valuation capacities of fixed bases. The secondary cutoff and the end of the prime table both have explicit fallback handling. If the still-uncovered large components might supply enough abundance, the program records an **open node**. A closed census requires zero such nodes. No numerical cutoff is used to discard an unexamined possible completion.

For each retained component, factor its increment and update the exact required valuations at its prime divisors. The budget tests include every new odd base introduced this way. The search begins with only the binary component and has depth at most $a+1$, since each newly fixed odd component spends at least one factor of 2. Small factorizations use a least-prime-factor sieve. For larger integers GNU factor supplies candidates; product checks and trial division or recursive Lucas primality certificates verify them.

## Exact replay

Run from the research directory with Python 3 and GNU coreutils.

~~~sh
python3 fixed_binary_ordered.py --check-known --limit 350000 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 17 19 21
~~~

All 18 exponents finish with zero open nodes. For $a=11,12,13,14,15$ the search visits 114, 678, 272, 6,558, and 377 nodes, respectively. It visits 1,346, 3,595, and 11,199 nodes for $a=17,19,21$. Only $a=1,2,6$ return solutions. The replay checks the complete returned set against the known examples at each tested exponent. The numerical census is a written computer-assisted proof. Lean checks the displayed inequalities and two-component identity; the entire enumeration has not been formalized in Lean. [Enumerator](fixed_binary_ordered.py)
