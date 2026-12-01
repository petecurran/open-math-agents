# Refining compulsory powers at binary exponent 16

At a fixed binary exponent $a$, suppose that $s$ odd components remain and the product of the already placed successors is $D$. Any particular next component $x$ must satisfy
$$v_2(x+1)\le a+2-v_2(D)-s,$$
since the other $s-1$ odd components each contribute at least one. This applies when an already required base is chosen before the least remaining component. The search now checks this bound before branching. In the two-free-base case whose least-power interval exceeds the finite coverage, it also permits choosing a compulsory base with up to four surviving exponents that currently force no new small prime. All surviving exponents within the proved height bound are searched. The restriction on four such choices decides when the search changes the order of branching.

In the separate traversal from the 8,747-state root through component size 9,000, the first pass produced 154 exterior states. Nine children exposed in the ensuing enumeration had only two undetermined bases and upper bounds on the least power from 131,654,879 to 1,963,118,670. Choosing the compulsory base early closed all nine children in 9,468 states. Positive controls temporarily remove one compulsory base and up to two other bases in the five known solutions. The binary-budget filter preserves the actual power in all 653 controls and agrees exactly with independent filtering of the candidate list.

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra residual_prime_sieve.cpp -lgmpxx -lgmp -o /tmp/erdos1052-debt
python3 binary_sixteen_pivot_replay.py --debt-checker /tmp/erdos1052-debt
~~~

[Positive tests and replay](binary_sixteen_pivot_replay.py) · [Nine saved states](binary16-nine-direct-rows.jsonl) · [Original complete staged search](binary-exponent-16.md)
