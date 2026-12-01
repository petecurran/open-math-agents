# No unitary perfect number has binary exponent 23

The odd binary exponent of any further unitary perfect number is at least **25**. The earlier census covers $1\le a\le15$ and $a=17,19,21$. Here an exhaustive search excludes $a=23$ for all possible odd prime factors and multiplicities, with no upper bound on the number. [Earlier census and derivation of the search bounds](small-binary-exponents.md)

The binary increment is $2^{23}+1=3\cdot2796203$ with the second factor prime. If its exponent in the putative solution were one, removing that component and reducing the binary exponent from 23 to 21 would preserve abundance. Indeed the combined abundance at $2^{23}$ and the simple prime $(2^{23}+1)/3$ equals $1+2^{-21}$. The replay first excludes every solution at 21. Thus the exponent of 2796203 is at least two. [Transfer proof](common-core-exponent-pairs.md)

The [ordered enumerator](fixed_binary_ordered.py) retains exact components, outstanding mandatory prime bases and the remaining valuation budget at 2. The square requirement is applied when choosing exact powers and when bounding their possible reciprocal contribution. At a node with current abundance $N/D<2$, a further component $q$ must satisfy $q\ge N/(2D-N)$ to avoid overshooting 2. For a proposed lower cutoff $L$ on every remaining component, round the minimum full power at each required base up to at least $L$ and past any increment that spends an exhausted odd prime. Grant each free slot a reciprocal $1/L$. The sum of these reciprocals, rounded upwards, must cover $1-N/(2D)$. This is a nonincreasing test in $L$, so bisection can lower the upper bound on the next component. A new optional prime power cannot spend more factors of 2 than the number of free slots; choosing a required base permits one additional factor of 2.

If the optional-prime table is exhausted while the bound still allows a solution, save the complete fixed factorization and the lower cutoff for the unexamined tail. Reconstructing the exact valuation ledger from these components and searching every completion above that cutoff covers that tail. Duplicate saved states need only be replayed once. Replaying required bases already considered in an earlier stage can only duplicate work. No open node is treated as an exclusion. The final census requires an empty list of pending states and zero returned solutions.

The four successive table limits are 9,000, 3,000,000, 35,000,000 and 90,000,000. A packed sieve marks each composite with one of its prime divisors, enumerates all odd prime powers, and checks its entries against the original sieve on every integer through 100,001. The driver also recovers the known solutions at exponents 1, 2 and 6. Larger factorizations use GNU factor followed by product and primality checks as in the earlier census. Python 3 and GNU coreutils suffice.

~~~sh
python3 binary_exponent_23.py
~~~

This is a computer-assisted written proof. The algebraic transfer and the basic inequalities have separate Lean proofs. [Complete replay](binary_exponent_23.py)
