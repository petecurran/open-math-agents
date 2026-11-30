# Seven possible small missing values and two larger exclusions

With missing predecessors exactly \(3,d\), the candidates below 8192 that remain after the higher-precision test are
\[
9,27,31,243,381,2187,3429.
\]
The new exclusions are \(d=1143,10287,1572861\). The first reduces the earlier eight-value list. The computation establishes necessary conditions. [Earlier full census](small-missing-census.md)

For each of the three candidates, let \(p=127,127,524287\) respectively. The integer \(d\) has exactly one copy of \(p\), a Mersenne prime greater than 3. Its odd order of 2 prevents it from dividing \(2^a+1\). Consequently its exact exponent in the number equals the multiplicity \(m\) of \(d\). When \(p^m<2^{125}\), trace the integer to every admissible root. An admissible path is frozen in the ordinary three-root check, with the unused part of the multiplicity available for further edges. This closes every such case.

For the remaining multiplicities, no power of base \(p\) can occur below the cutoff. The graph verifier uses a working scale of \(2^{157}\), outward rational bounds on the logarithms, and the prior three-root tail allowance at height 125. The binary seed costs less than \(2^{-1024}\) by the previous exponent bound. The first topology enumerates prime powers with GMP. The independent Python topology uses trial modular witnesses and exact roots, with safe supersets of the possible prime bases. Each forest was checked using both constructions, once with GMP integers and once with bounded signed 512-bit integers after an explicit overflow bound. The respective graph sizes were 3134, 3148 and 3051. [Graph verifier](accurate_register_graph.py) · [GMP topology](deep_register_topology.cpp) · [Independent topology and complete multiplicity test](check_wide_census.py) · [Binary exponent bound](five-exclusion.md)
