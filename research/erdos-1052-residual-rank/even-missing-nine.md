# One possible missing pair at every even binary exponent

Let \(D(n)\) consist of the odd parts of \(q+1\) which exceed 1 and are absent from the exact odd prime powers of a unitary perfect number \(n\), as \(q\) ranges over those powers. Write \(a=v_2(n)\). Suppose \(|D(n)\setminus\{3\}|\le1\) and \(a\) is even. Then either

* \(n=60\) or \(87360\), or
* \(D(n)=\{3,9\}\), and either \(a\equiv2\bmod4\) with full terminal 5 or \(a\equiv4\bmod8\) with full terminal 17.

In particular **every unitary perfect number with \(8\mid v_2(n)\), \(v_2(n)>0\), has at least two distinct missing predecessors besides 3.** For every second missing value other than 9, all the even cases have been excluded. The odd cases, the two alternatives at 9, and the full finiteness problem remain open.

This is a computer-assisted proof using FermatSearch's published trial divisions. The interval arithmetic, the database coverage and the uncovered endpoints have been checked separately. Two Lean lemmas verify the saving in terminal paths. The distributed trial divisions are external computational input. [Earlier four-number classification](five-exclusion.md) · [Previous five higher cases](remaining-fermat-indices.md) · [Low valuations](seed-factor-residues.md)

## A terminal first birth lowers the cutoff

For a family of removed ordinary paths, let \(P\) be their reciprocal abundancy, \(W=\sum 1/(q+1)\) over their first vertices, and \(W_0\) the corresponding sum over one-vertex paths. Each path starting at \(q\) has reciprocal loss at most \(2/(q+1)\). A one-vertex path has reciprocal loss exactly \(1/(q+1)\). Multiplying the reciprocals gives \(1-P\le 2W-W_0\). This estimate holds for any collection of disjoint paths. [General path bound](actual-birth-weight.md) · [Lean proof](TerminalBirthSaving.lean)

For any additional member of the stated family, the earlier classification gives \(D=\{3,d\}\), \(B=v_3(n)>2^{60}\) and \(a>3\cdot10^{32}\). Remove the paths born at \(d\). The established height-80 forest on roots 1 and 3 excludes \(1-P\le 2/2^{71}\). Indeed, under that hypothesis the log of the removed product is at most \(2/(2^{71}-2)\), exactly the charge passed to the earlier exhaustive test. Its extra allowances for the seed and \(3^B\) still apply. Since the distinct shifts from \(d\) give \(W\le1/d\), this recovers \(d<2^{71}\). If \(2d-1\) is a full terminal component, \(W_0\ge1/(2d)\), so \(1-P\le3/(2d)\). Hence
\[
d<3\cdot2^{69}.
\]
The saving holds at arbitrary birth multiplicity. More generally the same forest and effective-weight bound \(2W-W_0>2/2^{71}\) hold for the union of all paths born outside 1 and 3 whenever 3 is missing, \(a\ge200\), and \(B\ge128\). Here the full \(3^B\) is terminal and its log costs less than \(2^{-199}\). [Height-80 forest and loss allowance](parity-birth-weight.md)

## Covering the possible Fermat divisor

Put \(k=v_2(a)\ge3\), \(S=2^a+1\), and \(F_k=2^{2^k}+1\). The prior result leaves \(k=20,24,33,34,35\). Since \(F_k\equiv2\bmod3\), choose a prime \(q\equiv2\bmod3\) of odd valuation in \(F_k\). The increasing descent produces \(P\ge q\) in the same residue class of odd valuation in \(S\). Either \(P\mid d\), or its full component \(P^E\) is terminal with mixed missing predecessor \((P^E+1)/2=d\). In the first case \(P<2^{71}\). In the second case \(P^E=2d-1\) is a terminal first birth, so the improved cutoff applies. Both cases give
\[
q<3\cdot2^{70}.
\]
[Fermat descent](fermat-missing-predecessors.md) · [Mixed-predecessor theorem](ternary-seed-obstruction.md)

For each of the five \(k\), \(q-1=m2^N\) with \(m\) odd and \(N\ge k+2\), by the exact order of 2 and its quadratic character. In FermatSearch's notation a completed trial range at \(N,m\) tested the candidate against Fermat indices up to \(N-2\); this includes \(k\). The factor catalogue lists no factor for these five indices. Only rows marked “factoring” in the completed table are used. The argument does not infer a size bound merely from the absence of a listed factor. [Trial-division algorithm](https://www.fermatsearch.org/algorithm.html) · [Completed ranges](https://www.fermatsearch.org/stat/done.php) · [Factor catalogue](https://www.fermatsearch.org/factors/faclist.php)

Thirty original numerical intervals cover every required odd \(m\) except the small endpoints tested directly. The replay treats both endpoints of every published coefficient interval as open. For each exact \(N\) it counts all required odd coefficients covered by their union and verifies \(2^{2^k}\not\equiv-1\bmod(1+m2^N)\) at each remaining coefficient. The two counts summed over \(N\) equal \(\lfloor(3\cdot2^{70}-2)/2^{k+2}\rfloor\), independently obtained without subdividing by exact valuation. There are 398 direct endpoint tests in total. At \(k=20\) and \(N=22\) the earlier cutoff \(2^{72}\) would have exceeded the published contiguous coefficient interval. The terminal saving brings the upper coefficient below \(10^{15}\). This excludes all five cases. [Numerical intervals](fermat-trial-intervals.txt) · [Coverage checker](check_published_fermat_cover.py)

The full March 2026 tables also cover the larger bounds \(2^{77},2^{94},2^{95},2^{95}\) for \(k=24,33,34,35\), respectively. For any unitary perfect number, with no restriction on the number of missing predecessors, the earlier descent gives \(q\le2\max D-1\). Thus \(\max D\) exceeds \(3\cdot2^{69},2^{76},2^{93},2^{94},2^{94}\), respectively, at the five indices in order. The extended bounds use the original completed-range table supplied to the checker with its source option. These numeric inputs were checked against 374 catalogue entries on 30 November 2026.
