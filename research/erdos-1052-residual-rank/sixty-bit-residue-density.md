# A fixed congruence test for arbitrarily large exponents

Let \(P=15\cdot2^{60}=17293822569102704640\). Among its 4611686018427387904 invertible residue classes, exactly **247715840** pass the coarse checkpoint tests in the 60-bit exponent certificate. This is less than one in 18.6 billion of the invertible classes. The fraction counts residue classes, independent of any conjecture about primes.

Each surviving offset word fixes one odd exponent modulo \(2^{60}\) via the power-of-nine bijection and one invertible residue modulo 15 via the seed class. The Chinese remainder theorem therefore associates exactly one residue modulo \(P\) to it. The independent program counts all 247715840 leaves *before* selecting the 16514326 representatives actually below \(2^{60}\). The small-prime tests depend only on these residues, and the dyadic checkpoint bits only on the low 60 exponent bits. [Exhaustive proof and verifier](sixty-bit-three-exponents.md) · [All-leaf count](exponent_offset_cover.cpp)

For any odd \(B>10^6\) coprime to 15 outside those classes, every unitary perfect number with \(v_3(n)=B\) has a missing predecessor at least

\[
  1+\left\lfloor\frac{3^B-1}{2^{61}}\right\rfloor .
\]

Indeed if all missing predecessors were smaller, every odd checkpoint at bit positions 2 through 61 would be full. These are too large to equal any of the trial primes. The obstructing congruence records a repeated base, two different prime divisors of a single component, or a proper prime divisor of exact valuation one. In the case with at most one missing predecessor other than 3 the absolute \(2^{75}\) cap thus eliminates these classes for **all** large exponents. This does not settle the remaining classes.

The short direct oracle takes a positive exponent coprime to 30 and reports the first obstructing bit and arithmetic reason. A surviving class is still subject to the other restrictions. [Residue oracle](sixty_bit_residue.py)
