# Equal unitary abundancies at the fifth and seventh powers of 3

Any unitary perfect number with repeated odd core \(3^7\) must be divisible by **31**. The same holds for core \(3^7\cdot139^2\). Both cores were listed among the eight unresolved cases through \(10^8\) in @ubuwaits’s classification. [Earlier list and exclusion of the paired 139-core](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L950-L987)

For an odd block \(A\) put \(I(A)=\sigma^*(A)/A\), its unitary abundancy. If \(I(A)=I(B)\) and \(m\) is coprime to both, then \(Am\) is unitary perfect exactly when \(Bm\) is. The equality follows by multiplicativity at coprime inputs. The event’s earlier R2.H2.R18 reduction uses this principle for the third and fourth powers of seven. [Earlier seven-power exchange](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H2.R18.lean)

Take

\[
A=3^5\cdot31\cdot61,\qquad B=3^7\cdot23\cdot137\cdot547.
\]

The factors in the respective numerator products give
\[
I(A)=\frac{244\cdot32\cdot62}{243\cdot31\cdot61}
=\frac{256}{243}
=\frac{2188\cdot24\cdot138\cdot548}{2187\cdot23\cdot137\cdot547}=I(B).
\]
These identities also hold with any coprime extra odd or binary components. The general exchange and this numerical instance were checked in the event’s pinned Lean environment. [Lean proof](FriendlyBlocks.lean)

For either stated seventh-power core, \(3^7+1=4\cdot547\) forces the simple prime 547. Its shift forces 137, which in turn forces 23. Thus the number has the form \(Bm\) with \(m\) coprime to \(B\). If 31 were absent then 61 would also be absent, because 61 would be simple and its shift 62 would force 31. Hence \(m\) would be coprime to \(A\) as well. Substitution would give a unitary perfect number with the same binary exponent and respective core \(3^5\) or \(3^5\cdot139^2\). Both have already been excluded at every binary exponent. This proves the two assertions. The first exclusion also has a separate local replay. [Published fifth-power cases, sections 12 and 14](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L849-L987) [Local fixed-core replay](core_cases.py)

In both cases 31 is simple. It cannot divide \(2^a+1\) because 2 has odd order 5 modulo 31. It divides neither \(3^7+1\) nor \(139^2+1\). Hence some ordinary prime \(r\mid n\) satisfies \(31\mid r+1\). This gives an additional compulsory supplier at every binary exponent. For the pair \(3^5\cdot181^2\) and \(3^7\cdot181^2\) the same exchange transfers any seventh-power solution omitting 31 to a fifth-power solution, and any fifth-power solution omitting 23 to a seventh-power solution. Absence of 23 forces absence of 137 and 547 on the fifth-power side by the same shifts. Both members of this last pair are among the eight cases in the earlier list. The complete exclusion of the fifth-power member now forces 31 and a simple prime supplying it for the seventh-power member as well. [Completed core calculation](core-2187.md)

Two smaller identities in the Lean file are \(I(3)=I(3^2\cdot5)\) and \(I(7)=I(5^2\cdot7^2\cdot13)\). The first exchanges 6 and 90 with cofactor 2. For the seventh-power core alone the second also shows that if 7 occurs, at least one of 5 and 13 must occur. If both were absent, the exchange would produce a unitary perfect number with repeated odd core \(3^7\cdot5^2\cdot7^2=2679075\). The direct replay excludes this core for every binary exponent. [Interval proof](fixed-cores.md) [Exchange-core replay](extended_cores.py)

The Lean result certifies the exchanges themselves. The claims using prior core exclusions also use the computer-assisted calculations cited above.
