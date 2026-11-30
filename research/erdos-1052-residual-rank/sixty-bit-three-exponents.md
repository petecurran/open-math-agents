# Excluding all intermediate 3-exponents through one quintillion

Suppose \(n\) is unitary perfect and there is **at most one distinct missing predecessor other than 3**. Put \(B=v_3(n)\), \(a=v_2(n)\). Then either \(B\le47\), or all of the following hold:

\[
 B\text{ is an odd prime }>2^{60}=1152921504606846976,\qquad
 a>3\cdot10^{32},\qquad
 n\text{ has more than }9\cdot10^{31}\text{ decimal digits}.
\]

The earlier congruence result excluded every composite \(B\ge48\) and all exponents up to one million in this range. In the large case the missing set is \(\{3,d\}\) with \(d<2^{75}\), using the classification for at most one missing value. Here two separately implemented exhaustive covers and two separately implemented direct traces exclude the entire remaining range through \(2^{60}\). Large prime exponents beyond this bound and the unrestricted Erdős problem remain open. [Previous exponent proof](two-predecessor-exponents.md) · [Unconditional bound on the other missing predecessor](all-three-mass.md)

## The forced checks

For \(B>10^6\) every odd checkpoint \(1+\lfloor(3^B-1)/2^i\rfloor\) for \(0<i\le128\) exceeds \(2^{75}\). It must be a full component, since these odd checkpoints are precisely the backwards predecessors and neither missing value is that large. It is smaller than the full \(3^B\), so it cannot be divisible by 3. It cannot have two different prime divisors, or have exact valuation one at a prime smaller than itself. Two such checkpoints cannot share a prime, since each prime has only one exact full power. [Binary-checkpoint argument](quarter-power-checkpoints.md)

For the class cover use the primes \(5,7,11,13,17,31,41,61,73,97\), taking the squares of 5 and 11 as well. Their tested orders for 3 all divide \(15\cdot2^8\), a fact checked directly in both programs. The modulus also includes 3. Every remaining prime exponent is odd and coprime to 15.

* The first cover writes \(B=2k+1\), fixes \(B\bmod15\) and the low seven bits of \(k\), and lifts one exponent bit at a time. Each node has two children, with either zero or one added at the next exponent bit. These determine the next bit of \(3\cdot9^k-1\) by unsigned modular multiplication. As the known prefix is divided by two, the full odd-modulus residue tracks the corresponding shift exactly. A failed checkpoint discards the whole class. At depth 59 each surviving leaf is matched to its specified odd residue class. [First cover](lift_exponent_residues.cpp)
* The second cover instead enumerates the bits of \(-3^B\) modulo \(2^{62}\). At a set bit \(i>0\) with lower-bit sum \(c\), the checkpoint is \((3^B+c)/2^i\), so its odd divisibility tests can be run on \(3^B+c\) without dividing. After enumerating the suffixes, a base-256 discrete logarithm recovers \(k\) from \(9^k\) modulo \(2^{62}\). At each byte the program verifies the lookup is a permutation and cancels the recovered factor by its exact odd inverse. The final low residue is checked. This cover visits the possible words directly and reconstructs the exponent only at the leaf. [Independent offset cover](exponent_offset_cover.cpp)

Both covers leave **16514326** candidate exponents below \(2^{60}\); one is below the prior cutoff. Each independently checks all **16514325** large survivors using up to 128 bits of the true predecessor trace. One tracer uses accumulated additive offsets and prime-square tables through 251. The other repeatedly divides the current modular residues by the actual power of two, using separate cycles and primes through 193. Both return zero survivors. Each program also checks its finite arithmetic, and direct exhaustive enumeration at three small widths independently tests the complete class lists. The endpoint \(2^{60}\) itself is composite. [Offset tracer](check_lifted_exponents.cpp) · [Direct-division tracer](exponent_direct_trace.cpp)

## Size of any remaining example

Let \(m_3,m_d\) be the birth multiplicities. The full 3-power is terminal; after cancellation its valuation gives

\[
B=v_3(2^a+1)+m_3+m_d v_3(d).
\]

Here \(v_3(d)\le47\), and the distinct dyadic exponents within each register give \(m_3^2+m_d^2\le2(a+1)\). Cauchy–Schwarz bounds the final two terms by \(\sqrt{4420(a+1)}\). If \(a\le3\cdot10^{32}\), lifting gives \(v_3(2^a+1)=0\) for even \(a\) and \(1+v_3(a)\le72\) for odd \(a\). But \((2^{60}-72)^2>4420(3\cdot10^{32}+1)\). This contradicts the exponent bound. The decimal claim follows from \(n\ge2^a\) and \(2^{10}>10^3\).

The following command builds the four verifiers, checks both coarse enumerators against direct evaluation on small domains, and streams the full 60-bit computation through both tracers.

```sh
python3 large_exponent_cover.py
```
