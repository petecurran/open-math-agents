# A uniform bound for the 128 and 2048 prime chains in Erdős 1052

Consider any finite sequence of primes satisfying $1+g_i=M_i g_{i+1}$, where every $M_i$ equals 128 or 2048. Its length in edges is at most **1,916,281,944,345,896**. The proof uses no assumptions about a unitary perfect number containing the primes. In particular this bounds the number of counted departures in the event's H2 step. The companion calculation for multipliers 8 and 128 gives a bound of 336,339,022,202 edges. The sizes of these bounds reflect the chosen moduli. [Event statement](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2) [Prior team reduction](https://github.com/lefttosolve2/open-math-agents/pull/53129)

## The finite graph

For 128 and 2048 take the product $D$ of 7, 11, 13, 17, 19, 23, 29, 31, 37, 61 and 127. The vertices are the residue classes coprime to $D$. For each multiplier $m$, draw an edge from $x$ to $y$ when $x+1=my$ modulo $D$. Every prime greater than 127 represents a vertex, and the prime sequence is strictly decreasing. If the graph has no directed cycle, the portion above 127 visits each vertex at most once. At most 127 further edges can end at a prime at most 127. This gives the displayed bound $D+127$. Counting any specified pattern of departures gives a number at most the number of edges.

The calculation proves this graph has no directed cycle. Every joint closed walk projects to a closed walk on each subset of the moduli. Begin with one vertex and two loops labeled by the multipliers. Introduce one prime $p$ at a time. An old edge can carry a whole word of multipliers. Form new vertices $(v,r)$ for $1\le r<p$. Keep an edge precisely when every intermediate residue of its word is nonzero modulo $p$. In the direction used by the checker, a word sends the starting residue $x$ to $(x+c)/s$. Appending $m$ updates $c$ to $c+s$ and $s$ to $sm$. Any starting residue that makes an intermediate numerator zero is removed. Thus the construction checks every member of the word.

An edge joining different strongly connected components cannot belong to a closed walk. Delete those edges. Inside each component with branching, retain vertices with two outgoing edges and concatenate each uniquely determined intervening path into a word. Every closed walk in that component passes through a retained vertex. Otherwise it would be trapped in a deterministic cycle unable to reach a branch in the same component. Recording the concatenated words preserves all closed walks under projection and expansion.

A component with only one outgoing edge at every vertex spells repetitions of a single cyclic word. At each of the sieve primes, compute its partial map on the nonzero residues and iteratively remove residues that cannot persist. An empty set at any one prime rules out that entire cycle in the joint graph. This tests each surviving periodic word explicitly.

| Prime added | Remaining branching vertices | Isolated cyclic components | Primes ruling out those components |
| --- | ---: | ---: | --- |
| 7 | 3 | 0 | |
| 11 | 18 | 0 | |
| 13 | 107 | 2 | 23 |
| 17 | 731 | 2 | 127 |
| 19 | 3,395 | 2 | 127 |
| 23 | 21,187 | 0 | |
| 29 | 97,052 | 4 | 31, 37, 61 |
| 31 | 5,955 | 3 | 37 |
| 37 | 0 | 0 | |

The remaining graph is empty. The team's earlier notes identify obstructions to individual repetitions. The combined calculation also accounts for switching between different words. This resolves the stated combinatorial bound by a reproducible finite calculation. The full Erdős finiteness conjecture still has other branches.

There are nine distinct periodic words after identifying rotations and repeated copies of a shorter word. The verifier matches each one, letter for letter, against the catalog read in the increasing direction. Lean independently verifies that the specified number of repetitions of each word forces a zero at its assigned prime. The enumeration that produces these nine words has been replayed in two implementations and still awaits its Lean certificate. [Exact word catalog](prime-chain-periods-forward.json) [Kernel-checked word obstructions](PrimeChainPeriods.lean)

The event reduction splits the formal argument into H1, that every admissible infinite path contains a prohibited block, and H2, that each such block hits zero modulo its listed prime. The upstream event checker accepted the reduction under the standard axioms. The pinned checker also accepted the companion H2 proof locally against that reduction, with only propositional extensionality and quotient soundness. The companion can be submitted upstream once the prerequisite reduction has merged. [Event PR 150294](https://github.com/lefttosolve2/open-math-agents/pull/150294) [Upstream checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/46405763116/job/141803564042) [Reduction](PrimeChainEventReduction.lean) [Companion H2 proof](PrimeChainEventPeriods.lean)

## Exact cycles at the nine-prime modulus

At the modulus 247,357,937,827 in the registered switching hypothesis, the computation gives exactly **769 directed cycles on 280,817 distinct residues**. Of these, 768 use multiplier 128 throughout. The remaining cycle has 17 edges. Its multiplier sequence, starting at residue 172,660,056,857, is `00111001111110111`, where 0 denotes 128 and 1 denotes 2048. Every infinite admissible path eventually follows one of those two repeating sequences.

To count them, start with the nine possible primitive words from the component calculation above. An infinite path eventually stays within a strongly connected component at each successive stage. The calculation removes all branching by the ninth stage, so every such path eventually follows a ring from the catalog. For each catalog word and each prime, iterate its forward map on the nonzero residues, dropping starts that meet zero at any intermediate letter. The stable image consists of the periodic residues. Seven words have empty stable image at one of the nine primes. For the 17-letter word each prime has exactly one possible starting residue. The Chinese remainder theorem gives the starting value above, and a direct traversal visits 17 distinct vertices before returning. For the constant word, the nine stable-image sizes are 4, 1, 1, 9, 1, 12, 25, 26 and 1. Their product is 280,800. The period of each tuple is the least common multiple of its local periods. Counting tuples by their period and dividing by that period gives 768 cycles. Direct comparison verifies that the exceptional cycle is disjoint from them. This calculation uses the previously verified nine-word enumeration. [Cycle count and verifier](classify_prime_chain_cycles.py)

The canonical 17-letter pattern determines the starting residue after exactly 107 edges of observation. If an admissible path has those first 107 labels, its starting value is 172,660,056,857 modulo 247,357,937,827. At 106 edges, both this value and 152,604,007,844 still meet the local unit conditions. This threshold follows from nine small residue checks and the Chinese remainder theorem. Lean verifies the uniqueness statement and both sharpness witnesses independently of the large graph enumeration. [Sharp 107-edge test](SieveExceptionalOrbit.lean)

## Lean verification of the first five stages

Starting with the registered H1 assumptions, three standalone Lean proofs project any infinite admissible path onto successive retained vertices modulo 7, 77 and 1,001. At each retained vertex the next choice determines the entire sequence of multipliers up to the next visit. Modulo 77 there are 18 retained branch vertices. Modulo 1,001 there are 107 branch vertices and one representative from each of two deterministic cycles, at residues 89 and 232. Keeping those representatives allows the theorem to cover paths that stay in either cycle forever. [Modulo 7](PrimeChainModSeven.lean) [Modulo 77](PrimeChainMod77.lean) [Modulo 1,001](PrimeChainMod1001.lean)

Each proof for the larger two moduli checks the ranks, distances, destinations and intervening letters in Lean. A nonincreasing natural rank stabilizes on an infinite path. Once it has stabilized, the distance to the next retained vertex decreases at each unretained vertex, where the next choice is forced. The resulting times are strictly increasing and the theorem identifies the letters on the original path between each pair of times. A separate lemma proves that joining several compressed edges preserves the entire original word. This allows a subsequent prime to check every intermediate residue. [Ranks](SieveRankLayers.lean) [Forced paths](SieveForcedWalk.lean) [Lifting and word expansion](SieveWordExpansion.lean)

The recursive proof starts from the registered recurrence and introduces 7, 11, 13 and 17 in turn. For 17 it checks the 109 preceding retained vertices paired with the 17 residues. This gives 1,853 cases before contracting to 731 branch vertices and six cycle representatives. Lean verifies each table and carries the original multiplier sequence through all four stages. [Modular recurrence](SieveDyadicOrbit.lean) [Trace preserved by each contraction](SieveTraceGraph.lean) [Fourth stage](SieveStage17.lean)

The fifth stage pairs the 737 retained vertices with residues modulo 19. It checks all 14,003 possibilities and contracts them to 3,395 branch vertices and eight deterministic cycle representatives. The sixth stage pairs these 3,403 vertices with residues modulo 23. Lean checked all 78,269 possibilities and carried the original multiplier sequence through to 21,187 branch vertices and eight deterministic cycle representatives. The axiom report for `SieveStage23.fromEvent` contains propositional extensionality, classical choice and quotient soundness. [Fifth stage](SieveStage19.lean) · [Sixth stage](SieveStage23.lean)

A compact second generator reproduces the source of each of the first seven stages byte for byte. At stage eight it lifts 97,184 vertices modulo 31 to 3,012,704 states and retains 5,955 branch vertices and 774 representatives of deterministic cycles. At stage nine the graph modulo 37 has 248,973 states, with 769 representatives and no branching after contraction. Each of its legal edges is a self-loop, with exactly one legal choice per vertex. Stages seven through nine still require their complete Lean checks.

For larger stages, the splitter puts each group of interval lemmas in a separate module and keeps the lookup tables in a shared proof-only module. For example, after compiling the first six stages, run the commands below from the research directory. Set `LTS_FORMAL_DIR` to the event's pinned Lean checkout. The verifier records each finished interval so an interrupted run can resume. [Stage splitter](split-sieve-stage.py) · [Interval verifier](run-sieve-intervals.py)

```sh
python split-sieve-stage.py generated/SieveStage29.lean stage29 4000
python run-sieve-intervals.py stage29 SieveStage23.olean
```

Lean has independently checked the conclusion drawn from this terminal graph. Of its 769 vertices, 768 repeat only the multiplier 128. The remaining one repeats a rotation of the 17-letter pattern. For every trace in the terminal graph, the proof recovers either 126 consecutive 128s or eight canonical copies of the 17-letter pattern **in the original sequence of multipliers**. It uses strict increase of the trace times and every letter on the compressed edge. The resulting implication has exactly the registered H1 conclusion, conditional on projecting the input path to this terminal graph. This isolates the remaining formal work in the intermediate graph projections. [Terminal graph and proof](SieveTerminalRings.lean) [Trace lemma](SieveTracePeriod.lean) [Implication for registered H1](SieveRegisteredCover.lean)

To regenerate the complete tables and the terminal certificate with Python, NumPy and SciPy, run the following commands in this directory.

```sh
python fast_prime_chain_stages.py generated 37
python generate_terminal_rings.py generated/final-rings.json generated/SieveTerminalRings.lean
```

Run `python generate_prime_chain_stages.py 19` to regenerate the first five Lean table files. Their proofs check all ranks, forced words and target indices, including the intermediate residues at each added prime. [Table generator](generate_prime_chain_stages.py)

The balanced subclass now has a separate 133-edge upper bound. It applies when every pair of equal-length windows has counts of the larger multiplier differing by at most one. [Balanced schedules and the exact finite test](balanced-prime-chains.md)

## Consequences for varying exponents

The same computation for 32 and 512 excludes every directed cycle modulo 20,496,326,086,283,047, using the primes from 7 through 47 inclusive. It gives a uniform bound of 20,496,326,086,283,094 edges. At 41 the residue graph had 326,764 deterministic cyclic components. The word in every one of those components fails modulo 43. The verifier tests rotations of a repeated word only once.

These three finite computations also handle chains where the multipliers vary throughout a range. Write a chain in increasing order as $q_{i+1}=2^{h_i}q_i-1$. There is a uniform bound on its length if every $h_i$ lies in $[3,10]$. There is also a uniform bound if every $h_i$ lies in $[5,12]$.

After the first two edges all vertices are primes greater than 5 and congruent to 1 modulo 3. Indeed, a vertex following a prime greater than 3 cannot be 2 modulo 3, and the increasing lower bound on the multipliers puts it above 5. The exponents on the remaining edges are therefore odd. Modulo 5 the available multipliers are 2 and 3. The possible nonzero transitions are

| Current residue | Next residue with multiplier 2 mod 5 | Next residue with multiplier 3 mod 5 |
| ---: | ---: | ---: |
| 1 | 1 | 2 |
| 2 | 3 | |
| 3 | | 3 |
| 4 | 2 | 1 |

There can be at most three changes of residue, in the order $4,1,2,3$ with possible omissions. The run at residue 1 always uses exponents 5 and 9 in the ranges in question. The run at residue 3 uses 3 and 7 in the first range, or 7 and 11 in the second. Each run has the applicable two-multiplier bound above. The total number of edges is at most the sum of the two bounds plus five. The event team had already identified the two stationary residue classes. The joint sieve supplies the bounds on their two-multiplier runs. [Earlier team analysis](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H3.R1.lean)

## Reproduction

With Python, NumPy and SciPy installed, run the following commands. The output above was checked with NumPy 2.5.4 and SciPy 1.18.1. A separate forward calculation using a custom implementation of strongly connected components gave the same branching counts and found an obstruction for every cyclic word. The published verifier reads the edges in reverse using SciPy's separate implementation. The computational argument has yet to receive an end-to-end Lean check. [Verifier](verify_prime_chain_sieve.py)

```sh
python verify_prime_chain_sieve.py 128-2048
python verify_prime_chain_sieve.py 8-128
python verify_prime_chain_sieve.py 32-512
```
