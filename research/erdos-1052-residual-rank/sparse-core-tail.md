# Allowing arbitrarily many additional repeated primes

Fix one of the following products of exact repeated components:

$$c\in\{9,27,49,81,125,169,225,289,343,361,441,529\}.$$

Suppose \(c\) divides the odd part of a unitary perfect number \(n\) with exactly the displayed exponents at those bases. Write \(L\) for the set of **other** odd primes occurring in \(n\) with exponent at least two. If \(a=v_2(n)\ge40\), then

$$\sum_{p\in L}\frac1p>\frac1{500}.$$

The other repeated exponents and the number of additional primes are unrestricted. For example, when \(3^3\) is an exact component and exactly one other odd prime is repeated, that prime is below 500 for \(a\ge40\). The theorem concerns the prime bases themselves, whether or not they are shared. [Exact replay](sparse_core_tail.py)

Consequently the subclass with reciprocal sum at most \(1/500\) is finite for each listed \(c\). There are only 39 positive binary exponents left, and Subbarao and Warren proved finiteness at each fixed binary exponent. [Subbarao and Warren, *Unitary Perfect Numbers*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf)

Assume the sum is at most \(h=1/500\). Each prime in \(L\) exceeds 500 because 500 is composite. Use the [fixed-core forest](fixed-cores.md) on the simple components, deleting the repeated components at \(c\) and at \(L\). All prime factors of the increments of the prescribed core components are below 500 for the listed \(c\). The forced simple subtrees from these increments are still valid. Any constraints supplied by increments of the additional repeated components may be discarded for an upper bound.

The additional repeated components have combined abundance at most \(1/(1-h)\), by the product inequality applied to their bases. A new type of simple leaf \(x\) may have \(x+1=2^u d_0 d_1\) with \(d_0\mid c\) and \(d_1>1\) supported on \(L\). Its path costs at most \(1/(1-2/(x+1))\). Each possible triple gives at most one leaf. Sum the denominator losses over \(u\ge1\), all divisors \(d_0\mid c\), and all nontrivial \(L\)-smooth \(d_1\). The sum is at most \(2\sigma_{-1}(c)h/(1-h)\), where \(\sigma_{-1}(c)=\sum_{d\mid c}1/d\). The new paths and the unknown repeated components together therefore cost at most

$$G=\frac1{1-(1+2\sigma_{-1}(c))h}.$$

At each cutoff \(K\le497\), the possible simple forests below \(K\) are covered by the original enumeration. No additional repeated prime can divide a shift below \(K+2\). In the refined parent estimate at \(r\), any extra factor at a prime of \(L\) already puts the parent at or above \(2r(K+1)-1\). All smaller parent choices are therefore covered as before. The ordinary tree bounds and the new paths may be charged independently. Taking the previous exact upper bound times \(G\), every interval closes for the listed cores. None of the binary-seed parent restrictions used for cores 25, 121 and 625 is used in this perturbation proof.
