# A prime of order divisible by four in a shifted component

If $x$ is a positive integer congruent to 3 or 5 modulo 8 and $v_2(e)\in\{1,2,3,4\}$, some odd prime $q\mid x^e+1$ satisfies $4\mid\operatorname{ord}_q(2)$. The odd part of $e$ can be arbitrary. This argument uses classical criteria for power residues of 2. It is a written proof.

Consequently, let $n$ be unitary perfect, with odd binary exponent $a=v_2(n)$. If $p\mid n$ is 3 or 5 modulo 8 and $v_2(v_p(n))$ is between 1 and 4, every common period outside $2^a+1$ is divisible by four. In particular, if some even period is twice an odd number, each such $v_p(n)$ is odd or divisible by 32. This applies to $p=3$, since $3\mid2^a+1\mid n$.

To prove the consequence, $p^{v_p(n)}+1$ divides $2n$ by the unitary balance identity. The odd prime $q$ supplied by the theorem therefore divides $n$. It cannot divide the seed because every seed order divides $2a$ and $4\nmid2a$. Thus $q$ is an outside prime. [Binary balance and order bounds](outside-order-budget.md)

At $p=3$ there are explicit prime witnesses for each $t=v_2(v_3(n))$ from 1 through 11. Thus an odd binary exponent and a common period indivisible by four force $v_3(n)$ to be odd or divisible by 4,096. In the latter case $3^{4096}\mid n$. For $t=1,\ldots,11$ the witnesses in order are $5$, $41$, $17$, $21523361$, $926510094425921$, $1716841910146256242328924544641$, $257$, $12289$, $134382593$, $59393$ and $790529$. The arithmetic verifier checks primality using the prime factors of $q-1$, the congruence $3^{2^t}=-1\bmod q$, and that $2$ raised to twice the odd part of $q-1$ is different from one. It also tests all 64 eligible base and valuation pairs with $x\le63$ and $1\le t\le4$. [Exact arithmetic verifier](shifted_order_obstruction.py) · [Cunningham tables for the factors through exponent 512](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt)

The $t=1$ statement has an elementary Lean proof. Under the hypotheses forcing four to divide the period, only finitely many such numbers can have a common period at most $(4-\varepsilon)a$ for any fixed $\varepsilon>0$. [Elementary Lean proof](ShiftedOrderObstruction.lean) · [Odd part of a common period](odd-part-period.md)

## The four cases

Write $t=v_2(e)$. The odd quotient $e/2^t$ gives $x^{2^t}+1\mid x^e+1$. Put $N=(x^{2^t}+1)/2$. Every odd $q\mid N$ has $\operatorname{ord}_q(x)=2^{t+1}$ and hence $2^{t+1}\mid q-1$. If $4\nmid\operatorname{ord}_q(2)$, then 2 is a $2^t$-th power modulo $q$. Indeed in the cyclic group of order $q-1$, the discrete logarithm of 2 must be divisible by $2^{v_2(q-1)-1}$.

For $t=1$, $N$ is 5 modulo 8 since $x^2$ is 9 modulo 16. Its prime factors are 1 modulo 4. Some prime factor is therefore 5 modulo 8. At that prime 2 is a quadratic nonresidue and its order is divisible by four.

For $t\ge2$ set $y=x^{2^{t-1}}$ and take
$$
A=(y+1)/2,\qquad B=(y-1)/2.
$$
Here $A$ is odd, $A^2+B^2=N$, and $v_2(B)=t$. Indeed $v_2(x^2-1)=3$ and each subsequent squaring increases the valuation by exactly one. In the Gaussian integers, $\alpha=A+Bi$ is therefore a factor of norm $N$ with a specified imaginary part. Every $q\mid N$ splits there. A Gaussian prime above $q$ can be chosen with odd real part, and its conjugate has the opposite imaginary part. The unit in a product representing $\alpha$ is $1$ or $-1$ since $A$ is odd and the imaginary parts of the factors are even.

For $t=2$, assume all the primes admit 2 as a fourth power. Gauss's criterion says every such $q\equiv1\bmod8$ has a representation $q=a_q^2+b_q^2$ with $8\mid b_q$. By unique factorization every Gaussian prime above $q$ can be normalized with that property. Products preserve divisibility of the imaginary part by eight. This contradicts $v_2(B)=2$. For $t=3$, all $q$ are 1 modulo 16. Western's octic criterion then gives $16\mid b_q$ if 2 is an eighth power. The same product argument contradicts $v_2(B)=3$. [Hudson and Williams, equations (1.2) and (1.4)](https://msp.org/pjm/1983/104-1/pjm-v104-n1-p10-s.pdf)

For $t=4$, suppose 2 is a sixteenth power at every $q\mid N$. Write
$$
q=a_q^2+b_q^2=c_q^2+2d_q^2
$$
with $a_q,c_q$ odd. Then $16\mid b_q$, $4\mid d_q$, and
$$
b_q/16\equiv d_q/4\pmod 2 .
$$
Indeed $q\equiv1\bmod32$ and the octic criterion gives $16\mid b_q$. For a choice of signs and a primitive root with discrete logarithm $m_q$ of 2, Hasse's congruence reads $b_q\equiv4d_q+2m_q\bmod32$. The sixteenth-power assumption gives $16\mid m_q$. The resulting parity comparison holds for either sign of either coefficient. [Hudson and Williams, Theorem 1 and equation (2.12)](https://msp.org/pjm/1983/104-1/pjm-v104-n1-p10-s.pdf)

Alongside $\alpha=A+Bi$ use $\beta=x^4+B\sqrt{-2}$, also of norm $N$, since $y=x^8$. Both $\mathbb Z[i]$ and $\mathbb Z[\sqrt{-2}]$ are norm-Euclidean. In the former ring, the parity of the imaginary coefficient divided by 16 is additive on products of these normalized factors. In the latter, the parity of the coefficient of $\sqrt{-2}$ divided by four is additive. Both assertions follow by multiplying two factors with odd real coefficients. Conjugation and the applicable units preserve these parities. For each rational prime $q$, the factorizations of $\alpha$ and $\beta$ contain $v_q(N)$ factors of norm $q$, counted with multiplicity. Adding the prime-wise parity comparisons gives $B/16\equiv B/4\bmod2$. But $v_2(B)=4$. This contradiction completes the fourth case.
