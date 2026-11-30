import BinaryExchangeDepth

/-! Reduction of the finiteness question to numbers admitting no binary exchange contraction. -/
namespace Erdos1052.BinaryBlockExchange

structure Expansion (x y : ℕ) : Prop where
  data : ∃ t k p j m : ℕ, 0 < t ∧ 0 < k ∧ p.Prime ∧ p ≠ 2 ∧ 0 < j ∧ 0 < m ∧
    Nat.Coprime 2 m ∧ p.Coprime m ∧ 2^(t+k)+1=(2^k-1)*p^j ∧
    x=2^t*m ∧ y=(2^(t+k)*p^j)*m

def primitive (n : ℕ) : Prop := ¬ ∃ x, Expansion x n

theorem binary_valuation {t m : ℕ} (hm : 0 < m) (hmOdd : Nat.Coprime 2 m) :
    (2^t*m).factorization 2=t := by
  have missing := Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hmOdd)
  simp [Nat.factorization_mul (by positivity : (2:ℕ)^t≠0) hm.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, missing]

theorem expansion_properties {x y : ℕ} (e : Expansion x y) :
    (IsUnitaryPerfect y ↔ IsUnitaryPerfect x) ∧
    level (y.factorization 2) < level (x.factorization 2) ∧
    y ≤ 4*x*(2^(x+2)+1) := by
  obtain ⟨t,k,p,j,m,ht,hk,hp,hp2,hj,hm,hodd,hcop,seed,rfl,rfl⟩ := e.data
  refine ⟨binary_exchange ht hj hp hp2 hodd hcop seed, ?_, ?_⟩
  · have hpPos := hp.pos
    have pair := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
    rw [Nat.mul_assoc, binary_valuation (by positivity) ((pair.pow_right j).mul_right hodd),
      binary_valuation hm hodd]
    exact level_falls ht hk hp seed
  · have k2 := drop_le_two (a:=t+k) (k:=k) ⟨p^j,seed⟩
    have tm : t ≤ 2^t*m := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans
      (Nat.le_mul_of_pos_right _ hm)
    have z : 2^k ≤ 4 := Nat.pow_le_pow_right (by decide : 0<2) k2
    have one : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k)
    have part : p^j ≤ 2^(t+k)+1 := by
      rw [seed]; exact Nat.le_mul_of_pos_left _ (by omega)
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show t+k≤2^t*m+2 by omega)
    calc
      _ = (2^k*(2^t*m))*p^j := by rw [pow_add]; ring
      _ ≤ (4*(2^t*m))*(2^(2^t*m+2)+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ z) (by omega)

theorem finite_iff_primitive :
    {n : ℕ | IsUnitaryPerfect n}.Finite ↔ {n : ℕ | IsUnitaryPerfect n ∧ primitive n}.Finite := by
  constructor
  · intro h; exact h.subset (fun _ hn => hn.1)
  intro roots
  let S (i : ℕ) : Set ℕ := {n | IsUnitaryPerfect n ∧ 7 ≤ level (n.factorization 2)+i}
  have stage (i : ℕ) : (S i).Finite := by
    induction i with
    | zero =>
      apply Set.finite_empty.subset
      intro n hn
      have hi := hn.2
      unfold level at hi
      split_ifs at hi <;> omega
    | succ i ih =>
      have succFinite (x : ℕ) : {y | Expansion x y}.Finite :=
        (Set.finite_le_nat (4*x*(2^(x+2)+1))).subset (fun _ e => (expansion_properties e).2.2)
      apply (roots.union (ih.biUnion (fun x _ => succFinite x))).subset
      intro n hn
      by_cases h : primitive n
      · exact Or.inl ⟨hn.1,h⟩
      · obtain ⟨x,e⟩ := Classical.not_not.mp h
        obtain ⟨same,rank,_⟩ := expansion_properties e
        have lower := hn.2
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨x,⟨same.mp hn.1,by omega⟩,e⟩)
  exact (stage 7).subset (fun _ hn => ⟨hn,by omega⟩)

#print axioms expansion_properties
#print axioms finite_iff_primitive
end Erdos1052.BinaryBlockExchange
