# A uniform bound on actual prime-power births at missing predecessors

For every exact odd component \(q=p^{v_p(n)}\) whose predecessor \(e=\operatorname{oddpart}(q+1)>1\) is missing, assign weight \(1/(q+1)\). Write \(W_e\) for the sum of the weights assigned to \(e\). For any unitary perfect \(n\) beyond 6, 60, 90 and 87360,

\[
\sum_{e\ne3}W_e>2^{-75}.
\]

In particular, writing \(r\) for the number of distinct missing predecessors other than 3, **some actual birth from one of these registers satisfies \(q+1<2^{76}r\)**. It also satisfies the alternative bound \(q+1<2^{75}(a+1)\) for at least one such birth, where \(a=v_2(n)\). The bounds permit arbitrary multiplicities. In the two-register case \(D=\{3,d\}\), there is an actual prime-power component \(2^j d-1\) with \(2^j d<2^{76}\).

More generally, choose any missing \(d\) and define \(W_{\ne d}=\sum_{e\ne d} W_e\). If 3 is absent as a full component or is terminal, then \(W_{\ne d}>2^{-75}\). If instead \(W_{\ne d}\le2^{-207}\), the three necessary ordinary paths and all the small-birth bounds proved for them hold under this hypothesis too. Thus the profiles apply when most missing-predecessor paths start at large components, even when several of their missing predecessors are small. [Three paths](third-child-reduction.md) · [Small-birth bounds](small-missing-birth.md)

## Why the graph bounds transfer

The finite-path estimate gives a reciprocal product loss at most \(2/(q+1)\) for the whole path beginning at \(q\). Applying the product inequality to the individual paths before summing their dyadic shifts gives \(1-1/M\le2\sum W_e\) for any removed family of whole missing-register paths. The Lean theorem `actual_birth_loss` proves this for an arbitrary finite collection of valid paths. Each register has at most one birth per dyadic exponent, so \(W_e\le1/e\), and if \(q_e\) is its smallest birth then \(W_e\le2/(q_e+1)\). [Lean path inequalities](MissingPredecessorMass.lean)

Here are the structural steps needed in addition to substituting the new loss bound in the graph rows.

1. If 3 is not missing, use the lead's absolute ordinary-forest gap and small-exponent denominator. Both bound \(1-1/M\) directly, giving \(\sum_eW_e>1/[4(2^{35}+1)]\). For a new number with no full 3 the lead's sharper bound gives \(\sum_e W_e>1/8\) by the same argument. [Ordinary-forest proof](https://github.com/Baseball6438/open-math-agents/blob/d9aca3ba0167a73103ae043d5226a07a97c4ff76/research/erdos1052/two-branches/DistinctParents.md)
2. When 3 is missing and \(B=v_3(n)\ge48\), the large-\(B\) graph and exact small-\(a\) ranges use the removed abundance bound directly. For the 43 intermediate exponents whose chain meets an obstruction, the first missing predecessor on the backwards trace has an actual full child \(q\le3^B\). This child gives weight at least \(1/(3^{47}+1)>2^{-75}\). For \(B=2,3,5\), the short required path cannot contain a missing value other than 3 under the graph hypothesis, since its actual child would be at most \(3^B\) and have weight exceeding \(2^{-k}\). The remaining finite enumeration and positive denominator use just the path loss. [Checks over every exponent](all-three-mass.md)
3. In the no-full-3 cases \(d\ge9\), subtract \(W_d\le1/d\) from the sharper absolute estimate. Likewise when the original full-3 proof removes the chosen \(d\) as well, its cost is at most the same \(1/d\) used there. The virtual deletion of a suffix adds the same \(1/(y+1)\). All other exact graph and small-\(a\) denominator tests are unchanged mathematical inequalities on the removed product. [Arbitrary chosen register](other-register-mass.md)
4. Each subsequent ordinary-only estimate bounds \(W_d+W_{\ne d}\), so its upper bound on \(d\) follows from \(W_d\le1/d\). Restrictions on the other retained components use valuation balance or a specified fixed prefix. The two-register searches consume only an upper bound on the removed product. This proves the stated transfer to the three prefixes. Summing \(W_e\le2/(q_e+1)\) proves the bound involving \(r\); alternatively there are at most \(a+1\) actual birth edges by the dyadic budget.

The same argument from the absolute ordinary-forest bound gives an actual birth with \(q+1<8(2^{35}+1)|D|\) whenever \(D\) is nonempty. Without a full 3, a new number has an actual birth with \(q+1<16|D|\). These are bounds on whole prime powers that occur in the number.
