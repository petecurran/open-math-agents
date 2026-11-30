import SeedFactorIntervals

/-! For each fixed bound on the increase of the binary exponent, arbitrarily
many successive unitary-abundancy splits cannot give unbounded binary growth. -/
namespace Erdos1052.PrimePowerSplit
open BinaryBlockExchange FriendlyBlocks
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)

private theorem source_count {t k u : ℕ} (ht : 0 < t) (hk : 0 < k) (ou : Odd u)
    (bal : JumpBalance t k u) : (2^(t+k)+1).primeFactors.card ≤ 2*k := by
  obtain ⟨count,dvd⟩ := jump_arithmetic ht ou bal
  let d := 2^k-1
  have high : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have dpos : 0 < d := by dsimp [d]; omega
  have up : u≠0 := by rintro rfl; simp at ou
  have two : 2^d.primeFactors.card ≤ ∏ p ∈ d.primeFactors,p := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun p h => (Nat.prime_of_mem_primeFactors h).two_le)
  have bound := two.trans (Nat.le_of_dvd dpos d.prod_primeFactors_dvd)
  have dc : d.primeFactors.card ≤ k := by
    by_contra! bad
    have large := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
    dsimp [d] at bound large; omega
  have sub : (2^(t+k)+1).primeFactors ⊆ (d*u).primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,(Nat.dvd_of_mem_primeFactors h).trans dvd,
      Nat.mul_ne_zero dpos.ne' up⟩
  have sizes := Finset.card_le_card sub
  rw [Nat.primeFactors_mul dpos.ne' up] at sizes
  have both := Finset.card_union_le d.primeFactors u.primeFactors
  omega

def BinaryJump (K x y : ℕ) : Prop :=
  ∃ t k u m : ℕ, 0 < t ∧ 0 < k ∧ k ≤ K ∧ 0 < m ∧ Odd u ∧ Nat.Coprime 2 m ∧
    u.Coprime m ∧ JumpBalance t k u ∧ x=2^t*m ∧ y=(2^(t+k)*u)*m

def Move (K x y : ℕ) := BinaryJump K x y ∨ OddSplit x y

def Root (K n : ℕ) : Prop := ¬ ∃ x, Move K x n

private theorem binary_properties {K x y : ℕ} (e : BinaryJump K x y) :
    x < y ∧ x∣y ∧ (IsUnitaryPerfect y ↔ IsUnitaryPerfect x) ∧
    y.factorization 2 ≤ x.factorization 2+K ∧ (2^(y.factorization 2)+1).primeFactors.card ≤ 2*K := by
  obtain ⟨t,k,u,m,ht,hk,kK,hm,ou,pm,um,bal,X,Y⟩ := e
  have up : 0 < u := by obtain ⟨h,v⟩ := ou; omega
  have cop : Nat.Coprime 2 u := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp ou; omega)
  have v1 : x.factorization 2=t := X ▸ binary_valuation hm pm
  have v2 : y.factorization 2=t+k := by
    rw [Y,Nat.mul_assoc]; exact binary_valuation (Nat.mul_pos up hm) (cop.mul_right pm)
  have grow : x < y := by
    rw [X,Y]
    apply Nat.mul_lt_mul_of_pos_right _ hm
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : t < t+k)).trans_le (Nat.le_mul_of_pos_right _ up)
  have divides : x∣y := ⟨2^k*u,by rw [X,Y,pow_add]; ring⟩
  have ppower {b : ℕ} (hb : 0 < b) : U (2^b)=1+2^b := by
    simp [U,Nat.primeFactors_pow 2 hb.ne',Nat.prime_two.primeFactors,Nat.prime_two.factorization_pow]
  have equal : U (2^(t+k)*u)*2^t=U (2^t)*(2^(t+k)*u) := by
    rw [U_mul (by positivity) up.ne' (cop.pow_left _),ppower (by omega),ppower ht]
    unfold JumpBalance at bal
    calc (1+2^(t+k))*U u*2^t = ((2^(t+k)+1)*U u)*2^t := by ring
         _ = (2^k*((2^t+1)*u))*2^t := by rw [bal]
         _ = _ := by rw [pow_add]; ring
  have same := exchange (by positivity : 0 < 2^(t+k)*u) (by positivity : 0 < 2^t)
    ((pm.pow_left _).mul_left um) (pm.pow_left t) equal
  have card := source_count ht hk ou bal
  exact ⟨grow,divides,X ▸ Y ▸ same,by omega,by rw [v2]; omega⟩

private theorem odd_same_two {x y : ℕ} (o : OddSplit x y) : y.factorization 2=x.factorization 2 := by
  obtain ⟨p,t,u,m,hp,p2,_,hm,ou,_,_,_,_,_,X,Y⟩ := o
  have up : u≠0 := by rintro rfl; simp at ou
  have nod {z : ℕ} (oz : Odd z) : z.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp oz; omega)
  rw [X,Y,Nat.factorization_mul up hm.ne',Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
    Finsupp.add_apply,Finsupp.add_apply,nod ou,nod (hp.odd_of_ne_two p2).pow]

private theorem period_for_moves (K : ℕ) :
    ∃ b P : ℕ, 0 < P ∧ ∀ {x y : ℕ}, Move K x y →
      x < y ∧ x∣y ∧ (IsUnitaryPerfect y ↔ IsUnitaryPerfect x) ∧
      ∀ j, x.factorization 2 ≤ b+P*j → y.factorization 2 ≤ b+P*j := by
  obtain ⟨b,P,pp,walls⟩ := intervals K (2*K+1)
  refine ⟨b,P,pp,?_⟩
  intro x y move
  rcases move with bin|odd
  · obtain ⟨lt,dvd,perf,step,count⟩ := binary_properties bin
    refine ⟨lt,dvd,perf,?_⟩
    intro j start
    by_contra! cross
    let i := y.factorization 2-(b+P*j)
    have ip : 1 ≤ i := by dsimp [i]; omega
    have ik : i ≤ K := by dsimp [i]; omega
    have many := walls j i ip ik
    rw [show b+P*j+i=y.factorization 2 by dsimp [i]; omega] at many
    omega
  · have e : AnyOddOrBinary x y := Or.inr odd
    obtain ⟨lt,same,_⟩ := cap_properties e
    exact ⟨lt,split_divides e,same,fun _ lo => (odd_same_two odd) ▸ lo⟩

private theorem distance_to_wall {a b z P : ℕ} (pp : 0 < P)
    (walls : ∀ j, a ≤ b+P*j → z ≤ b+P*j) : z ≤ a+(b+P) := by
  have id := Nat.div_add_mod a P
  have rem := Nat.mod_lt a pp
  have upper := walls (a/P+1) (by rw [Nat.mul_add]; omega)
  rw [Nat.mul_add] at upper
  omega

/-- The bound is uniform over every chain and every starting integer. -/
theorem uniform_chain_growth (K : ℕ) :
    ∃ C, ∀ {x y : ℕ}, Relation.ReflTransGen (Move K) x y →
      y.factorization 2 ≤ x.factorization 2+C := by
  obtain ⟨b,P,pp,localStep⟩ := period_for_moves K
  refine ⟨b+P,?_⟩
  intro x y chain
  apply distance_to_wall pp
  intro j start
  induction chain with
  | refl => exact start
  | tail _ step old => exact (localStep step).2.2.2 j old

/-- Every solution has a root divisor with its binary exponent at most C below
the original exponent. C depends only on the maximum single binary jump K. -/
theorem bounded_jump_roots (K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, IsUnitaryPerfect n →
      ∃ r, IsUnitaryPerfect r ∧ Root K r ∧ r∣n ∧ n.factorization 2 ≤ r.factorization 2+C := by
  obtain ⟨b,P,pp,localStep⟩ := period_for_moves K
  have descend (n : ℕ) (un : IsUnitaryPerfect n) :
      ∃ r, IsUnitaryPerfect r ∧ Root K r ∧ r∣n ∧
        ∀ j, r.factorization 2 ≤ b+P*j → n.factorization 2 ≤ b+P*j := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases root : Root K n
      · exact ⟨n,un,root,dvd_rfl,fun _ h => h⟩
      obtain ⟨x,e⟩ := Classical.not_not.mp root
      obtain ⟨lt,dvd,same,step⟩ := localStep e
      obtain ⟨r,perf,irr,div,reach⟩ := ih x lt (same.mp un)
      exact ⟨r,perf,irr,div.trans dvd,fun j lo => step j (reach j lo)⟩
  refine ⟨b+P,?_⟩
  intro n un
  obtain ⟨r,perf,irr,dvd,reach⟩ := descend n un
  exact ⟨r,perf,irr,dvd,distance_to_wall pp reach⟩

theorem finite_iff_bounded_jump_roots (K : ℕ) :
    {n : ℕ | IsUnitaryPerfect n}.Finite ↔ {n : ℕ | IsUnitaryPerfect n ∧ Root K n}.Finite := by
  constructor
  · intro h; exact h.subset (fun _ z => z.1)
  intro roots
  obtain ⟨C,descent⟩ := bounded_jump_roots K
  have finite_at (r : ℕ) : {n : ℕ | IsUnitaryPerfect n ∧ n.factorization 2 ≤ r.factorization 2+C}.Finite := by
    apply ((Set.finite_Iic (r.factorization 2+C+2)).biUnion (fun k _ => finite_card_primeFactors k)).subset
    intro n ⟨un,b⟩
    have c := card_primeFactors_le un
    rw [←Nat.factorization_def n Nat.prime_two] at c
    exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨un,rfl⟩
  apply (roots.biUnion (fun r _ => finite_at r)).subset
  intro n un
  obtain ⟨r,perf,root,_,b⟩ := descent n un
  exact Set.mem_iUnion₂.mpr ⟨r,⟨perf,root⟩,un,b⟩

theorem precise_two_chain {x y : ℕ} (chain : Relation.ReflTransGen (Move 2) x y) :
    y.factorization 2 ≤ x.factorization 2+57 := by
  have step {a b : ℕ} (e : Move 2 a b) : reach (b.factorization 2) ≤ reach (a.factorization 2) := by
    rcases e with bin|odd
    · obtain ⟨t,k,u,m,ht,hk,k2,hm,ou,om,_,bal,X,Y⟩ := bin
      have up : 0 < u := by obtain ⟨v,h⟩ := ou; omega
      have op := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣u by have := Nat.odd_iff.mp ou; omega)
      rw [X,Y,Nat.mul_assoc,binary_valuation (Nat.mul_pos up hm) (op.mul_right om),binary_valuation hm om]
      exact reach_step ht hk k2 ou bal
    · rw [odd_same_two odd]
  have total : reach (y.factorization 2) ≤ reach (x.factorization 2) := by
    induction chain with
    | refl => exact le_rfl
    | tail _ s old => exact (step s).trans old
  exact (reach_bounds _).1.trans (total.trans (reach_bounds _).2)

/-- The raw block ratio gives exactly the balance used in a binary move. -/
theorem balance_iff_ratio {t k u : ℕ} (ht : 0 < t) (ou : Odd u) :
    JumpBalance t k u ↔ (1+2^t)*(2^(t+k)*u)=U (2^(t+k)*u)*2^t := by
  have up : 0 < u := by obtain ⟨v,h⟩ := ou; omega
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣u by have := Nat.odd_iff.mp ou; omega)
  have pq : U (2^(t+k))=1+2^(t+k) := by
    simp [U,Nat.primeFactors_pow 2 (show t+k≠0 by omega),Nat.prime_two.primeFactors,
      Nat.prime_two.factorization_pow]
  rw [U_mul (by positivity) up.ne' (cop.pow_left _),pq]
  have id : (1+2^t)*(2^(t+k)*u)=(2^k*((2^t+1)*u))*2^t := by rw [pow_add]; ring
  rw [id,Nat.add_comm 1 (2^(t+k))]
  unfold JumpBalance
  constructor
  · intro h; rw [h]
  · intro h; exact (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2:ℕ)^t) h).symm

#print axioms uniform_chain_growth
#print axioms precise_two_chain
#print axioms balance_iff_ratio
#print axioms bounded_jump_roots
#print axioms finite_iff_bounded_jump_roots
end Erdos1052.PrimePowerSplit
