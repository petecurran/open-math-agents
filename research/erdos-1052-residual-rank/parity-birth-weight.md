# A restriction on the exponent of 2 for arbitrary missing sets

Write a unitary perfect number as \(n=2^a3^Bu\), with \(u\) coprime to 6. Each exact odd prime power \(q\) has predecessor equal to the odd part of \(q+1\). Let \(T\) be the sum of \(1/(q+1)\) over components whose predecessor exceeds 1, differs from 3 and is absent from the exact components of \(n\).

If \(a\equiv2\pmod4\) and \(a\ge10\), then **\(T>2^{-23}\)**. For \(B\ge2\) in the same range, **\(T>1/128\)**. For \(B\ge7\) and \(a\ge13\) in this residue class, **\(T>1/64\)**. These statements allow any number of missing predecessors.

Suppose instead that the missing predecessors are exactly \(3,d\). In this family, **\(a\equiv2\pmod4\) forces \(d=9\)**, with 5 an exact terminal component and \(5\nmid a\). Also **\(d<2^{71}\)** for every parity of \(a\).

## Forest bounds

The seed \(2^a+1\) is divisible by 5 for \(a\equiv2\pmod4\). If the component 5 occurs, it must be terminal since an ordinary child would consume its whole 5-adic valuation a second time. Delete paths from all missing predecessors except 3. If \(T\le 2^{-k}\), this deletion charges the log of the abundance product by at most \(2/(2^k-2)\). The ordinary forest retains roots 1 and 3. Its finite calculation encloses the log of each factor \(1+1/q\), allows at most one child per full component, and uses each prime base at most once. All starts at 3 are allowed unless the table gives a cap. [Path loss estimate](actual-birth-weight.md) · [Forest and tail bounds](small-two-register-exponents.md)

| Exact exponent of 3 | Status of 5 | Fixed components or additional charge | Height | Certified lower bound on \(T\) |
|---|---|---|---:|---:|
| 0 | Either | No starts at 3 | 18 | \(1/8\) |
| 1 | Full | Freeze \(3,5\) and allow no further starts at 3 | 18 | \(2^{-10}\) |
| 1 | Absent | Freeze 3 and allow at most one start at 3 | 40 | \(2^{-23}\) |
| At least 3 | Absent | Cut the suffix starting at \(3^B\), costing at most \(2/(3^B-1)\) | 26 | \(1/128\) |
| 3 | Full | Freeze terminal paths \(7,27\) and \(5\) if 7 is full | 26 | \(1/128\) |
| At least 4 | Full | Freeze 5 and charge terminal \(3^B\) at most \(3^{-B}\) | 26 | \(1/128\) |
| At least 7 | Absent | Cut the suffix at \(3^B\), with \(a\ge13\) | 18 | \(1/16\) |

For \(B=2\), the predecessor of 9 is 5, so a full terminal 5 is impossible and \(T\ge1/10\). For \(B=3\), if 7 is missing the birth at 27 gives \(T\ge1/28\). If 5 is full and \(B\ge2\), its predecessor 3 is missing, so \(3^B\) is terminal. If 5 is absent the calculation still allows every other power of 5. Cutting a suffix at a component \(q\) costs at most \(2/(q-1)\) by the same path-product inequality. In the row with \(B=1\) and 5 absent, the seed costs at most \(2^{-30}\) for \(a\ge30\). For the five smaller exponents the verifier inserts the exact seed interval and the binary budget \(a-1\) after freezing 3. When 5 is full, \(B\ge7\) and \(a\ge13\), the previously verified terminal-5 bound supplies \(T>1/64\). [Terminal-5 bound](ternary-seed-obstruction.md) · [Certificate](parity_birth_weight.py)

In the two-missing-value family the earlier theorem gives \(B>2^{60}\) and \(a>3\cdot10^{32}\). Since \(T\le1/d\), the parity estimate forces \(d<64\). The census leaves only 9, 27 and 31. With 5 absent the bound \(T>1/16\) forces \(d<16\). With 5 full the height-17 graph closes 27 and 31. For \(d=9\) the ternary seed result already forces full terminal 5 and \(5\nmid a\). For the parity-independent bound, cut the suffix at \(3^B\) at cost below \(2^{-199}\), retain roots 1 and 3, and charge the seed at most \(2^{-200}\). At height 80 the exact forest excludes \(T\le2^{-71}\). Hence \(d<2^{71}\). [Small census](small-missing-census.md) · [Bounded-exponent theorem](five-exclusion.md)
