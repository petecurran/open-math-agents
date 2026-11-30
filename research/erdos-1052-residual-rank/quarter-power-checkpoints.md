# A quarter-power counting bound for full components and their exponents

Write \(D(n)\) for the distinct missing odd predecessors of a unitary perfect number. A full odd component is \(p^{v_p(n)}\) for an odd prime divisor \(p\); its predecessor is the odd part of one plus that component. Set \(\gamma=\log_2(19/16)<1/4\).

* Fix \(K\ge1\). Across **all** unitary perfect numbers satisfying \(D(n)\subseteq[1,K]\), the total number of distinct full odd components \(q\le X\) is \(O_K(X^\gamma(1+\log X)^8)\).
* For any fixed odd prime \(p\), the number of exponents \(E\le X\) that occur for such a component \(p^E\) is also \(O_{p,K}(X^\gamma(1+\log X)^8)\). Both the components and the positive exponents therefore have **convergent sums of inverse fourth roots** in this family.
* In particular, among numbers having **at most one distinct missing value other than 3**, the number of possible positive exponents \(B=v_3(n)\le X\) is \(o(X^{1/4})\). This combines the bounded missing value theorem with the exponent bound. Beyond 47 these exponents are odd primes exceeding one million by the separate congruence calculation. [Missing value bound](all-three-mass.md) · [Million-exponent calculation](two-predecessor-exponents.md)

These estimates restrict infinite families. Finiteness of the possible exponents and the unrestricted Erdős problem are open. The binary-checkpoint method builds on @Nuxy1's event note 744363, which avoids a second multiple of 3 and counts exceptional words with Fibonacci numbers. Here we use the uniqueness of each prime base at eight different primes, and allow any odd prime as the base of the initial power. [Team desk](https://lefttosolve.com/p/Erdos1052.erdos_1052)

## Counting checkpoint words

For an odd component \(q\), put \(b_i=1+\lfloor(q-1)/2^i\rfloor\). Starting at \(b_0=q\), the next odd checkpoint is the odd part of \(q+1\). Indeed, if \(q+1=2^j t\) with odd \(t\), the intervening \(b_i\) are even for \(0<i<j\) and \(b_j=t\). Restarting there gives the whole predecessor chain by the floor identity. Once it reaches 1, further leading zeroes are irrelevant.

Read a block of bits of \(q-1\) from most to least significant. If the current prefix plus one is \(u\), a one sends it to \(2u\) and a zero sends it to \(2u-1\). Each zero gives an odd checkpoint. Whenever all these checkpoints exceed \(\max(D(n)\cup\{1\})\), they are distinct full components by backwards induction from \(q\). This induction includes the lower bits between the block and \(q\), whose checkpoints are even larger. Fix the primes \(3,5,7,11,13,17,19,23\), with product \(M=111546435\). At most eight zeros can land on a nonunit modulo \(M\). Each such checkpoint uses one of these prime bases, and no prime divides two distinct full components.

On a segment with no such zero, work first on the units modulo \(M\). Its adjacency matrix \(A\) has one edge from \(u\) to \(2u\) and an additional edge to \(2u-1\) exactly when that is a unit. With \({\bf1}\) the all-ones column vector and \(w=A^{84}{\bf1}\), the exact certificate verifies in all 36495360 states that

\[
16^{12}A^{12}w\le 19^{12}w .
\]

The largest entries of \(w\) and \(A^{12}w\) are 39239267 and 293767189. Each entry of \(w\) is at least one, since the all-ones word is always allowed. Iterating the inequality in blocks of twelve and bounding the remaining zero to eleven steps shows that the number of allowed words of length \(s\) from each unit is \(O((19/16)^s)\). For an arbitrary starting residue, either the word has only ones or its first zero lands in the units. Summing over the length of its initial run of ones gives the same bound. To allow up to eight exceptional zeros, choose their positions and split the word into at most nine good segments. Thus the number of words from any starting value, or from the union of all \(M\) possible initial residues, is \(O((s+1)^8(19/16)^s)\). All constants in this word estimate are absolute.

For the first claim, choose the shortest truncation of \(q-1\) whose prefix plus one is at most \(K\). There are at most \(K\) initial values. Every subsequent prefix plus one exceeds \(K\); any zero is a full checkpoint. The length is at most \(1+\log_2 X\). Summing the word bound over lengths gives the stated estimate.

## Turning words into exponent bounds

Fix an odd prime \(p\), let \(h=v_2(p^2-1)\), and write \(E=2k+e\), \(e\in\{0,1\}\). For each parity, the \(s\) bits of \(p^E-1\) starting at bit \(h\) permute all \(2^s\) words as \(k\) ranges modulo \(2^s\). In fact for distinct \(k,l\), factoring the difference and applying the doubling identity to \(p^2\equiv1\pmod8\) gives \(v_2(p^{2k+e}-p^{2l+e})=h+v_2(k-l)\). The low \(h\) bits agree, so division by \(2^h\) followed by truncation induces a bijection. This includes the constant low-bit offset for large \(p\).

Take \(s=\lceil\log_2(X+1)\rceil\). Apart from \(O_{p,K}(1+\log X)\) small exponents, \(1+\lfloor(p^E-1)/2^{h+s}\rfloor>K\). Every zero in the block is a full checkpoint, and the word bound applies. Each word occurs at most once per parity in the range. This proves the second claim. For the third claim, the classification with at most one missing value and the bound on a single missing value beyond 3 give \(K=2^{75}\) uniformly, including the four small exceptions. Finally \(19^4=130321<131072=2\cdot16^4\); summing the count bound over dyadic ranges proves the inverse-fourth-root convergence.

There is also an unrestricted consequence. For fixed \(p\), apart from \(O_p(X^\gamma(1+\log X)^8)\) exponents \(E\le X\), every unitary perfect number with full component \(p^E\) has a missing predecessor at least \(p^E/(2^{h+3}E)\). On each dyadic range \(Y\le E<2Y\), choose \(s=\lceil\log_2(2Y)\rceil\). If all missing values are smaller than the claimed threshold, then \(2^{h+s}\le 2^{h+2}E\) ensures the inspected block is above all missing values and above 1 for sufficiently large \(E\). Summing over the dyadic ranges yields the estimate.

## Exact certificate

The first program uses two CRT coordinates for the transitions. The second enumerates natural residues modulo the whole product, computes ranks by counting bits, and verifies the inequality in every state independently. Both use checked integer path counts. The numerical certificate and the counting argument are a computer-assisted written proof.

```sh
g++ -O3 -std=c++17 checkpoint_word_bound.cpp -o /tmp/checkpoint-words
/tmp/checkpoint-words
g++ -O3 -std=c++17 checkpoint_word_crosscheck.cpp -o /tmp/checkpoint-word-crosscheck
/tmp/checkpoint-word-crosscheck
```
