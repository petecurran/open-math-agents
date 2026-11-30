# A compulsory small birth from the chosen missing predecessor

Assume the same \(H_d\le2^{-207}\) hypothesis and the three ordinary prefixes in the preceding result. Let \(w\) be the least full component with missing predecessor \(d\). Then

\[
w+1<\frac43(2^k+5), \qquad
k=31\ \text{for the prefix ending in 607},\quad
k=24\ \text{for those ending in 157 or 43}.
\]

For the last two prefixes this leaves at most 492155 or 595458 possible values of \(d\), respectively. In both cases \(d\le11184799\). Every candidate comes with a full prime-power birth that must occur below 22369629. [Three prefixes and ordinary-only graph exponents](third-child-reduction.md)

Let \(w+1=2^j d\). Every birth from \(d\) is 1 modulo 3, since the unique available factor of 3 in the odd shifts is used by the ordinary child of 3. Hence the birth exponents are distinct and have the same parity. For the loss of the reciprocal product from all paths starting at \(d\) the path estimate therefore gives

\[
 1-1/M_d\le\sum_{t\ge0}\frac{2}{2^{j+2t}d}=\frac{8}{3(w+1)}.
\]

Delete all missing paths. Their combined reciprocal loss is at most \(2X\), where \(X=H_d+4/(3(w+1))\). For \(a\ge k\) the ordinary-only graph excludes \(X\le2^{-k}\) since it uses just the resulting logarithmic allowance. For \(a<k\) the missing product has denominator dividing \(2^a+1\) and is greater than one, so \(X\ge1/(2(2^a+2))\). Thus \(X\ge1/(2^k+4)\) in either case. Since \(1/(2^k+4)-2^{-207}>1/(2^k+5)\), the displayed bound follows. [Path loss and ordinary-product denominator](small-child-reduction.md)

For \(k=24\), sieve all prime powers up to 22369628. Keep each odd prime power \(q\) congruent to 1 modulo 3 and distinct from every fixed component. Take the odd part of \(q+1\); this uniquely determines a candidate \(d\). It must be at least five, differ from the last fixed component, and be coprime to each nonterminal fixed prime. These necessary tests leave 522660 prime-power records through 157 and 635361 through 43. Removing repeated values gives the counts above. All three profiles remain open. [Exact sieve](missing_birth_candidates.py)

```sh
python3 missing_birth_candidates.py
```
