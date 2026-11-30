# The first available binary exponent with four simple odd primes

Apart from 6, 60, 90 and 87,360, any unitary perfect number with at most four odd prime divisors of exponent one has binary exponent at least **28**, divisible by four. All numbers and exponents of the other odd components are allowed.

The team's four-simple argument forces simple bases 3, 5, 7, 13, the exact component $11^2$, and $4\mid a$ beyond the four listed solutions. Their proof of divisibility uses the unique square supplying 5 (team note 801477). The [unrestricted census](small-binary-exponents.md) already covers $a\le15$. Apply its ordered enumeration to $a=16,20,24$ with these five components fixed and with every other exponent at least two. Each search closes, with no solutions. [Team branch and attribution](four-simple-four-squares.md) · [Enumerator](fixed_binary_ordered.py)

The sparse table includes all $p^e\le10^{10}$ with $e\ge2$. This only requires sieving possible bases through $10^5$. The same explicit unresolved-branch check covers the upper boundary. When a fixed odd prime has already received its full target valuation, every further increment must be coprime to it. Thus required powers can be rounded up to the next value satisfying this test when bounding the remaining reciprocal mass. In the one-free-slot case every optional component is obtained from the smooth-increment enumeration. The separate original ordered run visited 46, 1,488 and 40,914 nodes; the refined implementation visits 44, 1,418 and 35,188. Both returned zero open nodes.

~~~sh
python3 fixed_binary_ordered.py --check-known --four-simple --limit 10000000000 12 16 20 24
~~~
