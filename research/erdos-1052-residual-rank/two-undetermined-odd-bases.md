# Choosing the binary component when two odd bases are still unknown

This is a search lemma for the unrestricted-exponent fixed-cardinality enumeration. It extends the one-free-base binary bound in @Baseball6438's event notes 824412 and 824595. The team's later certificate 824861 classifies all numbers with at most eleven odd prime divisors. The implementation here independently recovers that result. A twelve-prime search is still open.

Let $D$ be the product of the successors of the already fixed full components and $P$ their product. Suppose $2$ is still absent, $s$ components remain, the set $M$ of compulsory but unspecified bases contains 2, and there are exactly two as yet undetermined odd bases. Let
$$
 H=v_2(D)+\sum_{p\in M,\ p\ne2}v_2(p+1),\qquad
 U=\left\lfloor\frac{2Ps}{2P-D}\right\rfloor-1.
$$
The least remaining full power is at most $U$, by $1-\prod(1-1/(q+1))\le\sum1/(q+1)$. Each compulsory odd prime contributes at most $v_2(p+1)$ to the binary balance at any positive exponent.

If both undetermined bases are at most $U+1$, then $a+1\le H+2\lfloor\log_2(U+2)\rfloor$. Insert every binary power up to this bound, retaining the previous lower bound for the odd powers, so that any smaller odd component can still be found. If the exponent exceeds the bound, an undetermined odd prime is larger than $U+1$, and the binary power exceeds $U$. A least remaining odd power $x\le U$ either has a compulsory base, or it uses the other undetermined base. In the latter case $x+1$ cannot contain its own base or the base above $U+1$. Therefore $x+1$ factors entirely over already fixed and compulsory bases, including 2. Its possible values are obtained by multiplying powers of those bases up to $U+1$. At a fixed odd base the allowed exponents are capped by the unpaid valuation. Compulsory odd powers are tried separately. The two branches may duplicate choices, which preserves exhaustiveness. [Full search](distinct_odd_components.py) · [Binary-weight dichotomy in Lean](OutsideSupportCensus.lean)

The search also uses an exact congruence whenever the full power $3^e$ is fixed and $v_3(D)=e$. Every remaining component is one modulo 3 since its successor cannot supply another 3. Dividing the identity by $3^e$ and reducing modulo 3 requires $(D/3^e)(-1)^s=2P/3^e\bmod3$. This includes arbitrary positive $e$. A compulsory odd base with residue two modulo three must receive an even exponent in this case.

The run over one through eleven odd primes has no unresolved branches and gives the five known numbers. In the twelve-prime exploration the two-base argument completely resolved the first 204 saved exterior states after 50,035 recursive calls. In the first 1,447 saved states it left two cases with three undetermined bases. The initial twelve-prime search had processed only part of its tree at that checkpoint. These exploratory counts give no twelve-prime exclusion. To run the complete through-eleven check, use Python with assertions and PARI/GP.

~~~sh
python3 distinct_odd_components.py --gp gp 1 2 3 4 5 6 7 8 9 10 11
~~~
