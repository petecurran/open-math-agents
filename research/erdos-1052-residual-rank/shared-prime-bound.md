# A lower bound for the sum of reciprocals of shared primes

For every unitary perfect number other than **6, 60 and 87,360**, the distinct odd primes that divide the increments of at least two different exact components satisfy

$$\sum_{p\ {\rm shared}}\frac1p > 10^{-11}.$$

This statement applies to every binary exponent and any number of prime factors. A lower bound for the sum permits both a small shared prime and many larger shared primes. The proof below is computer-assisted. [Exact replay](forest_frontier.py)

Write \(a=v_2(n)\), \(B=2^a+1\), \(C\) for the shared odd primes and \(H=\sum_{p\in C}1/p\). Suppose \(H\le10^{-11}\) and put \(D=10^{11}\). Every prime in \(C\) is at least \(D\). At \(a\ge10\) the [terminal argument](suppliers.md) forces \(a\) even and the exact component 3 to have supplier 5 or 11.

## Small binary exponents

Assume \(1\le a<50\), omitting odd \(a\ge10\) by the preceding result. Each exact prime-power factor of \(B\) is at most \(4,278,255,361\), by the certified seed tables. Its prime is unshared, so the whole prime power is the corresponding component of \(n\). An odd factor of the increment of a reached component \(x\) supplies an entire component smaller than \(x\). Its prime is also unshared. Starting from the seed and iterating therefore reaches a finite forest. Two encounters of the same base violate the unshared assumption.

If the process succeeds, the abundance of the binary component and the whole reached forest is a power of two. Every odd numerator factor cancels the corresponding reached component exactly once. This power of two exceeds one, so it is at least two. The abundance of the full number equals two and every additional component would increase it. Thus the reached number must itself be the full solution. Direct integer evaluation in the replay gives precisely 6, 60 and 87,360. There are no odd unitary perfect numbers, as shown in the odd-exponent proof.

## Large binary exponents

Assume \(a\ge50\). Use the forest on odd components from the terminal argument. For \(K+1<D\) consider every component of value at most \(K\). The odd factors of its increment are all unshared and strictly smaller. Thus the forest below this cutoff is closed under taking children. Each maximal tree at the cutoff is determined by its root \(r\). Its children are exactly the prime-power components of the odd part of \(r+1\). Repeated bases within the tree or between different trees are impossible. Its leaves are Mersenne primes since a non-Mersenne leaf has an increment divisible by a shared odd prime.

The replay constructs every possible small rooted tree in increasing order of its root. Its generator combines previously admitted subtrees with disjoint prime bases. For each product \(d\) of their roots it tests the possible new roots \(2^u d-1\le K\) for being a prime power with a fresh base. The empty product gives Mersenne terminals. Every tree occurs this way by induction on the root. Each composite prime-power test in this generator uses exact trial division. An independent construction that scans odd prime powers and factors their increments agrees on all trees through 40,000.

The possible forests are the collections of these trees with disjoint bases. To pass to a larger cutoff, require the portion below the old cutoff to equal one of the surviving forests. A new rooted tree that meets an old tree must contain its entire old root, since each vertex in a forest has at most one parent. After assembling the trees the checker tests that every required old root occurs. Enumerating in order of each root's smallest terminal visits each such collection once.

Let \(L\) be the exact abundance of the selected forest below \(K\), computed as \(\prod(x+1)/x\), with the product taken over its components. Necessarily \(L<2\). Bound the remaining odd components by assigning each to its smallest descendant leaf, as in Graham's argument. There are three possibilities.

* An assigned path reaching beyond a current tree with root \(r\) can continue only from that root. If its first further component is at least \(y\), the whole extension costs at most \((y+1)/(y-1)\) by telescoping. A first lower bound is \(y\ge\max(K+1,2r-1)\).
* A path from a Mersenne terminal \(2^j-1>K\) costs at most \(1/(1-2^{1-j})\). Sum the denominator losses over candidate odd prime exponents up to 61. Exponents provably composite or expressions provably not prime powers may be dropped. For the odd exponents from 63 onward add the whole geometric bound \(4/(3\cdot2^{62})\). Replacing the product of the denominators by one minus the loss sum gives a rational upper bound.
* All paths assigned to leaves with a shared prime in their increment together cost at most \((D-1)/(D-3)\), by the smooth reciprocal sum in the terminal argument. The binary component costs at most \(1+2^{-50}\).

For the first bound we can test which immediate parents are possible. If a parent increment is below \(2r(K+1)\), every other odd factor in its odd part is the entire component of another child of size at most \(K\). A shared prime is at least \(D>K+1\) and cannot occur as such an additional factor. Each such child must be one of the other current roots. For this parent to be assigned to the path under consideration, all those roots must have smallest terminal larger than the smallest terminal below \(r\). Thus the candidate parent has value \(2^u r\prod t-1>K\), where \(t\) runs over a subset of those roots. Enumerate the possibilities below \(2r(K+1)-1\) and take the first value that could be a prime power, or that boundary if there is none. This gives a lower bound on the first parent whenever an assigned parent exists. The fast filter discards a number only if a Fermat test proves it composite and integer root tests prove it is no prime power. Accepting extra candidates weakens the upper bound safely. A path stopping at the root costs no further factor.

Discard the current forest when its exact abundance is already at least two or its complete upper bound is below two. Also require the components 3 and its supplier 5 or 11 to occur in the same tree. All error factors are positive rationals. The following numbers of forests survive.

| Cutoff \(K\) | Surviving forests |
| ---: | ---: |
| 511 | 8 |
| 2,000 | 8 |
| 10,000 | 12 |
| 40,000 | 10 |
| 150,000 | 16 |
| 600,000 | 12 |
| 2,000,000 | 10 |
| 8,000,000 | 3 |
| 32,000,000 | 4 |
| 128,000,000 | 3 |
| 512,000,000 | 5 |
| 2,048,000,000 | 2 |
| 8,192,000,000 | 0 |

At the final cutoff the generator admits 37,649 individual rooted trees. No collection extending either of the two preceding configurations can reach abundance two. This contradicts \(H\le10^{-11}\) for \(a\ge50\) and completes the proof.
