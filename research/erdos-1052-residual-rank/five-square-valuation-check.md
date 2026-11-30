# Checking the remaining square supports against their required prime factors

Of the 40 candidates for the fifth square base, **17 are excluded for every binary exponent**. The following 23 still pass at least one branch of this check:
$$
311,331,349,379,389,401,409,419,431,439,449,461,479,491,509,
521,569,571,599,601,631,641,661.
$$
This result concerns unitary perfect numbers with at most four simple odd primes and exactly five exact odd squares. The simple bases must be $3,5,7,13$ and the first four square bases must be $11,17,19,31$. All other odd exponents can vary from three upward. [Starting list and proof](five-square-supports.md) · [Branch verifier](five_square_frontier.py)

The increments of the fixed components spend all available copies of 3, 5, 7 and 13. Also $4\mid a$ and $a\ge20$ by the earlier four-square argument with these four fixed squares. Check $a=20,24,\ldots,76$ separately, and all $a\ge80$ together. In a finite case include $2^a+1$ in the required prime valuations and its exact factor in the abundance. In the unbounded case, omit all requirements from the binary increment and use the interval $[1,1+2^{-80}]$ for its abundance.

Keep a finite set of fixed odd components. For each prime through 1999 keep the sum of its valuations in their increments, adding the binary increment in a finite case. Discarding factors beyond this threshold only relaxes requirements. If a known component cannot cover its required valuation, discard the branch. Every newly required odd prime must occur. For a fixed $a$, deduct its minimum binary cost of one, and the exact known binary costs of the fixed components, from $a+1$. This bounds how many further optional bases can occur.

For each undecided prime $p\le1000$, start at its current exponent floor, at least three and at least the known required valuation at $p$. Reject a candidate $q=p^e$ when $q+1$ overspends an actual fixed odd component's remaining valuation. Also reject it if adding its abundance makes the lower bound strictly greater than 2. Stop rejecting at $q\ge10^{19}$ and allow the entire remaining range, including absence. From the resulting $q$ obtain an upper allowance of $1/q$ rounded upward in units of $10^{-20}$. Include the allowances for all required bases and the largest remaining allowances up to the finite-case count limit. In the unbounded case include all of them. Beyond 1000 add the integral bound for cubes in the eight invertible classes modulo 30. For reciprocal total $t$, the factor contributed by undecided components is at most $1/(1-t)$. A total upper abundance strictly below 2 closes the branch.

For additional precision, choose one candidate power below $10^{19}$ and split into its occurrence and the alternative of a higher exponent or absence. If an earlier test skipped an exponent it had proved impossible in this branch. In the occurrence branch update the fixed contributions and recompute every lower and upper bound. The other branch increases that prime's exponent floor. Both alternatives are necessary for an exhaustive search. At depth eight record any still-open branch as a possible continuation.

Run the exact integer verifier with the following command.

```sh
python3 five_square_frontier.py --depth 8 --cutoff 1000
```

The 640 initial cases visited 41,144 nodes. All sixteen binary-exponent cases close for each of the 17 eliminated bases. No candidate has been shown to complete the unitary identity.
