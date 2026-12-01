# Closed odd parts with only 3 allowed to repeat

Let `m = 3^e s`, where `e ≥ 1` and `s` is squarefree and coprime to 6. Write σ*(m) for the sum of the unitary divisors of m. Call m closed when the odd part of σ*(m) divides m. The odd part of any even unitary perfect number must be closed. In team note 812383, @masonhargrave conjectured that precisely nine exponents admit a closed m and reported 847 certified exclusions through 1000. [Team problem](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [Teammate's research branch](https://github.com/masonhargrave/open-math-agents/tree/research/erdos1052-results-2026-11-30)

**Exactly nine exponents through 763 admit a closed odd part.** They are 1, 2, 3, 4, 5, 7, 11, 13 and 19. Through 1000 the certificates exclude 986 exponents and leave five undecided, namely 764, 877, 914, 953 and 983. Explicit examples verify closure for each of the nine. Whether a closed odd part can occur in a unitary perfect number also depends on its abundance and the power of 2.

The same certificates classify infinite families. Write e = 2ᵗu with u odd.

* For t = 0 and all prime divisors of u below 877, the possible exponents are exactly 1, 3, 5, 7, 11, 13 and 19.
* For t = 1 and all prime divisors of u below 457, the only possibility is e = 2.
* For t = 2 and all prime divisors of u below 191, the only possibility is e = 4.
* For each t from 3 through 11 there is no closed configuration, for any u. Altogether the certificate excludes 80 distinct values of t for every u. It also rules out a set of positive integers e of natural density at least 77.54%.

## Why a short divisor path suffices

The numerator σ*(m) is the product of 3^e+1 and the factors p+1 for all primes p dividing s. A prime q greater than 3 dividing any such numerator is forced to occur exactly once in m. It can supply a next numerator q+1. A square q² dividing a single numerator therefore contradicts closure, as does a q dividing two different numerators. A certificate records a path to a square or two paths ending with the same q and having different last sources. For e = 6, the seed 730 forces both 5 and 73. The increments 74, 38 and 20 force 37, 19 and 5. The seed and 20 each contribute a factor 5, which would require 25 to divide m.

Any collision at d also occurs at every exponent d times an odd positive integer. The identity x+1 dividing xʳ+1 for odd r gives the required divisibility of seeds, including every square recorded there. All subsequent prime increments stay the same. To prove the first infinite family, each odd prime below 877 outside the six allowed primes has a collision, and so does every product of two of the six allowed primes, including squares. This leaves 1 or a single allowed prime. For t = 1 or 2, the certificates instead cover 2ᵗp at each odd prime below the corresponding cutoff. A certificate at 2ᵗ itself excludes the entire class at that valuation.

For the density bound, condition on t. Among odd u, the density of integers divisible by none of a finite set of odd primes P is the product of (1−1/p) over P, by the Chinese remainder theorem. At t = 1,2 take all odd primes p through 1000 for which 2ᵗp has a certificate. At t = 0 also include the six allowed primes in P. To permit exactly one of those primes to exponent one, multiply the product by 1 plus the sum of their reciprocals. Each valuation class has density 2^(−t−1). Subtracting the resulting upper bounds for survivors from 1 gives the stated lower bound for a periodic set of excluded exponents. The checker uses exact rational arithmetic.

## Replay

Python 3 and PARI/GP suffice. The verifier checks divisibility links with modular arithmetic, proves primality of all 708 distinct primes with PARI's isprime, and recomputes σ*(m) for each positive example. The complete certificate contains its own witnesses. The research used publicly listed factors to find some of them. [Certificate](ternary-closure-collisions.json) · [Verifier and nine explicit examples](check_ternary_closure.py) · [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/) · [FactorDB](https://factordb.com/) · [Keller's base-three table](http://www.prothsearch.com/GFN03.html)

~~~sh
python3 check_ternary_closure.py ternary-closure-collisions.json
~~~
