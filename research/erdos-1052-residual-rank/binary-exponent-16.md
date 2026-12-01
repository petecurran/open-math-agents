# Search at binary exponent 16

The completed local enumeration found zero unitary perfect numbers with $v_2(n)=16$. It covers every odd prime and exponent. A separate verification starting from a clean source archive is running. Combined with the earlier complete searches, the only solutions with $v_2(n)\le17$ in these computations are 6, 60, 90 and 87,360. The fifth known number has binary exponent 18. [Earlier census](small-binary-exponents.md)

Every candidate is divisible by $2^{16}+1=65537$, a prime. If it occurred simply, removing it and replacing the binary power by $2^{15}$ would preserve the unitary abundancy, since $(1+2^{-16})(1+1/65537)=1+2^{-15}$. The calculation at exponent 15 gives no solution, so the exponent of 65,537 is at least two. [Component transfer identities](common-core-exponent-pairs.md)

The ordered search through component size 9,000 visited 1,052,388 states. A fresh reconstruction exactly matched the 8,747 pending states. Extending the search through 1,500,000 visited 63,525,599 further states, with zero solutions and 6,262 distinct states remaining. The remaining binary valuation bounds the number of additional odd components. All eligible cardinalities were tried for each state. A first pass using compulsory powers and unpaid valuations visited 258,427 states, leaving 106. The current successor search processed all 106 in a single run. It visited 116,978 states with zero solutions and no unresolved branches. Differences in when a search chooses a compulsory prime can change intermediate counts. [Valuation bounds and positive controls](residual-prime-debts.md) · [Saved ordered frontier](binary16-stage-1500000.json)

The following command reconstructs the ordered frontiers before applying the final checks. It also checks the simple-seed reduction by testing exponent 15. The final assertion requires both the solution set and the unresolved set to be empty. An alternative traversal can be run with the direct option, which starts the valuation search from the 9,000-stage frontier. [Replay program](check_binary_sixteen.py)

~~~sh
c++ -O3 -std=c++17 -Wall -Wextra residual_prime_sieve.cpp -lgmpxx -lgmp -o /tmp/erdos1052-debt
python3 check_binary_sixteen.py --debt-checker /tmp/erdos1052-debt
~~~

This is a computer-assisted exclusion at one exponent. Finiteness of unitary perfect numbers still requires a bound that applies to every exponent. [Event board](https://lefttosolve.com/p/Erdos1052.erdos_1052)
