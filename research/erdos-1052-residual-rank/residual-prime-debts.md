# Unpaid prime valuations in the fixed-exponent search

For a partial factorization let $P$ be the product of fixed full components and $D$ the product of their successors. In any completion, $D/\gcd(D,2P)$ divides the product of the remaining components, by the full unitary balance. Remove all powers of the compulsory remaining bases from this integer and call the result $R$. Every prime of $R$ must occupy one of the genuinely undetermined odd bases.

The checker takes the gcd of $R$ with the primorial through $T$, usually $125000000$, strips its full small part, and checks the product in Python. Each named small prime becomes compulsory. A remaining cofactor greater than one demands at least one prime above $T$. When it fails a Fermat congruence and is not a perfect power, it demands at least two distinct primes above $T$. A pseudoprime that passes the tests is given only the one-prime bound. Independent gcd splits among the separate fixed successors can produce pairwise-coprime parts. Lower bounds for their distinct prime counts add. [Primorial calculation](residual_prime_sieve.cpp) · [Coprime splitting and arithmetic](residual_prime_debt.py)

Let $U$ be the current upper bound on the smallest remaining component. If all undetermined bases must exceed $U+1$, only a compulsory power can be the next ordered choice. If all but one must exceed $U+1$, a least undetermined power $x\le U$ has a successor supported on known and compulsory bases. These are exactly the small-successor cases in the earlier [three-base search](three-unknown-components.md).

When an odd prime divides $p^e+1$, the 2-adic valuation of the multiplicative order of $p$ at that prime is $1+v_2(e)$. Indeed the order divides $2e$ and does not divide $e$. A residual part that divides this successor can therefore have odd prime divisors only in the progression $1\bmod 2^{1+v_2(e)}$. When the interval is short enough, the checker tests every integer in this progression from the primorial cutoff through $U+1$. This can identify a new compulsory prime or certify that all prime divisors of the residual part exceed $U+1$. Multiple applicable successors allow the strongest of their power-of-two moduli.

## The two-base equation

Suppose only two undetermined bases are left, $1<R$ has no prime factor at most $T$, and $U+1<(T+1)^2$. Try all compulsory least powers and all least undetermined powers with known-smooth successors as before. For any other least power $x$, the other undetermined prime $r$ must divide $x+1$, and so both undetermined bases are at most $U+1$.

If $R$ has just one prime base, it is a pure prime power and its base is compulsory. Try every integer-root possibility in the exact size range and certify the primality of any recovered base. With two distinct prime divisors of $R$, one of them is the base of $x$. Since that base exceeds $T$ and $x\le U$, $x$ is itself a prime and can pay only a single copy of itself. Also $r>T$ and $r^2>U+1$. Hence
$$
        R=(hr-1)r^j,\qquad x=hr-1,\qquad 2\mid h,\quad j\ge1.
$$
We enumerate all feasible $h\le(U+1)/(T+1)$ and $j\le\log_{T+1}R$. For fixed $h,j$ the right-hand side is strictly increasing in $r$, so an integer binary search tests it exactly. The ordinary smooth-successor branches and all pure-power branches are retained.

For a compulsory odd power, use the size bound obtained from the least-component inequality and the positive integral deficiency. Any subset of already fixed components is also a valid starting state for this size bound, adding the removed components to the remaining slot count. This permits a smaller upper bound when a very large power has just been fixed out of order. A specified exponent with too many new small divisors in its successor is excluded. If the residual of this successor has a factor coprime to the already unpaid $R$, it needs one further distinct prime. These tests use multiplicity in the identities and distinct bases in the slot counts. [Compulsory-exponent choices](compulsory_power_exterior.py)

## Binary exponent 16

The simple case at the binary seed prime 65,537 is excluded in a [previous checked calculation](common-core-exponent-pairs.md). The unrestricted ordered search with its exponent at least two gives 8,747 distinct open states at component cutoff 9,000, after 1,052,388 visits. A fresh reconstruction compared the entire sorted list exactly. The 1.5-million continuation took 63,525,599 visits and left 6,262 distinct states. Both checkpoints are supplied. In each state the remaining binary valuation bounds the number of additional odd components. The new pass tries every possible total cardinality. It applies compulsory exponents and residual valuations, then records any unresolved states exactly. The second pass also enables the successor enumeration. All solutions found and the number of unfinished states are reported separately.

The first 200 states of the 6,262-state checkpoint returned zero solutions. The preliminary pass left three states and the successor pass exhausted all three. Positive controls hide pairs of primes in the fifth known solution and compare the emitted candidates against direct trial factorization. Further controls test primorial splitting on 165 constructed integers and check the integer-root and order-progression cases. A complete exclusion for $a=16$ requires exhaustion of the entire saved tree.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra residual_prime_sieve.cpp -lgmpxx -lgmp -o /tmp/erdos1052-debt
python3 check_residual_debt.py --debt-checker /tmp/erdos1052-debt
python3 binary_sixteen_frontier.py binary16-stage-9000.json 9000
python3 binary_sixteen_debts.py binary16-stage-1500000.json /tmp/erdos1052-pending.jsonl --end 200 --debt-checker /tmp/erdos1052-debt
python3 binary_sixteen_debts.py /tmp/erdos1052-pending.jsonl /tmp/erdos1052-after.jsonl --revisit --debt-checker /tmp/erdos1052-debt
~~~

To recheck the whole first stage remove the end-of-interval option. The coarser checkpoint can also be used directly with the cutoff option set to 8,000, or regenerated through 1.5 million by passing the coarser file to the frontier builder's prior option.
