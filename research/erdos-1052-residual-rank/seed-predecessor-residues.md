# The base of a prime-power predecessor of a binary seed factor

Let \(a>0\), \(k=v_2(a)\), and let \(P\) be an odd prime dividing \(2^a+1\). Suppose \(P^E+1=2r^t\) with positive \(E,t\) and odd \(r>1\). Then
\[
2^{k+1}\mid r^2-1 .
\]
If \(t\) is odd one also has \(2^k\mid r-1\). In particular, for \(k\ge2\), the base satisfies \(r\equiv1\) or \(-1\pmod {2^k}\), regardless of \(E\). This is a written generalization of the [Lean-checked obstruction for base 3](TernarySeedOrder.lean).

The order of 2 modulo \(P\) divides \(2a\) but does not divide \(a\), so its 2-adic valuation equals \(k+1\). Since \(2r^t\equiv1\pmod P\), this order is also the order of \(r^t\) in the multiplicative group modulo \(P\). The order-of-a-power formula implies
\[
 k+1+v_2(t) = v_2(\operatorname{ord}_P r)\le v_2(P-1).
\]
On the other hand \(P-1\mid P^E-1=2(r^t-1)\mid r^{2t}-1\). The last divisibility uses the even integer \(r^t+1\). Lifting at 2 gives
\[
 v_2(P-1)\le v_2(r^2-1)+v_2(t).
\]
Combining the inequalities proves the result. For odd \(t\) the intermediate factor \(2(r^t-1)\) gives the sharper upper bound \(1+v_2(r-1)\). For the residue conclusion, one of \(r-1,r+1\) has valuation exactly one and the other has valuation at least \(k\).

In a unitary perfect number with \(k\ge1\), each odd seed prime \(P\) is 1 modulo 4. The predecessor of its exact power is therefore \((P^E+1)/2\). Whenever this is a prime power, its prime base is in the two residue classes above. Every other predecessor of such a seed component has mixed prime factors and is missing. For example, when \(a\equiv16\pmod{32}\), the only possible prime bases are \(1,15\pmod{16}\); of the primes below 31 only 17 qualifies. The result allows any set of missing predecessors or seed factors.
