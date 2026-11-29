# Unitary perfect numbers with a small residual prime count

Let (n) be a unitary perfect number, (a=v_2(n)), and (T=n/(2^a(2^a+1))). The integer (T) consists of the odd part left after removing the factor (2^a+1) supplied by the binary component.

For positive **even** (a), the only solutions with at most five distinct prime divisors of (T) are **60 and 87,360**. If (15mid T), then (T) has **at least seven distinct prime divisors**. The unrestricted finiteness problem remains open.

The [proof](even-rank-proof.txt) first bounds the size of the possible residual primes and the exponent (a). It then enumerates the remaining prime-power components using exact rational arithmetic. The result is a written, computer-assisted proof. The event has issued no Lean verdict for this classification.

## Reproduce the calculation

Run these commands from this directory with standard Python 3.10 or later and assertions enabled.

```sh
python3 fixed_certificate.py
python3 quant_replay.py
python3 unrestricted_four.py
python3 rank_classify.py
```

The final command lists the surviving binary exponents and the two classified solutions. As a positive control it also recovers 146361946186458562560000 when the search allows eight residual primes. The factor archive provides trial factors. The checker verifies their products and proves the required primes by trial division or Lucas's criterion.

The earlier [fixed-support argument](fixed-done.txt) and [quantitative tail argument](quant-result.txt) were shared with the Left to Solve team on Erdős #1052. This work builds on the team's residual decomposition, especially the contributions of @jeffreywong7 and @N0t-Matt. The two main exact censuses also received separate Python replays during development.
