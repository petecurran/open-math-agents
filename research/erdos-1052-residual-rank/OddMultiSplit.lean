import SplitPrimitives

/-! Odd prime-power splits of unrestricted arity, interleaved with binary
splits into two components. Every descendant has bounded binary valuation. -/
namespace Erdos1052.PrimePowerSplit
open BinaryBlockExchange FriendlyBlocks
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)

def OddSplit (x y : ℕ) : Prop :=
  ∃ p t u m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < t ∧ 0 < m ∧ Odd u ∧
    2 ≤ u.primeFactors.card ∧ p^t < u ∧ p.Coprime m ∧ u.Coprime m ∧
    (1+p^t)*u=U u*p^t ∧ x=p^t*m ∧ y=u*m

theorem odd_component_budget {s u : ℕ} (ou : Odd u)
    (eq : (1+s)*u=U u*s) :
    s ∣ u ∧ 2^u.primeFactors.card ∣ 1+s := by
  have dvd : s ∣ (1+s)*u := eq ▸ dvd_mul_left _ _
  have cop : s.Coprime (1+s) := by simp
  have first := cop.dvd_of_dvd_mul_left dvd
  have divisors (q : ℕ) (hq : q∈u.primeFactors) : 2 ∣ 1+q^u.factorization q := by
    have oq : Odd q := ou.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.add_comm,←even_iff_two_dvd]; exact oq.pow.add_one
  have d : 2^u.primeFactors.card ∣ U u := by
    unfold U; rw [←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ divisors
  have both : 2^u.primeFactors.card ∣ (1+s)*u := eq ▸ d.trans (dvd_mul_right _ _)
  have hc : (2^u.primeFactors.card).Coprime u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp ou; omega)).pow_left _
  exact ⟨first,hc.dvd_of_dvd_mul_right both⟩

def headroom (a : ℕ) := if a=0 then 0 else if a=1 then 7 else if a=2 then 6 else 2*level a-1

theorem headroom_bound (a : ℕ) : headroom a ≤ 7 := by
  unfold headroom level; split_ifs <;> omega

theorem headroom_step {t k : ℕ} (ht : 0 < t) (hk : 0 < k) (k2 : k≤2)
    (falls : level (t+k)<level t) : t+k+headroom (t+k) ≤ t+headroom t := by
  by_cases small : t≤2
  · interval_cases t <;> interval_cases k <;> decide
  have hi : 3≤t+k := by omega
  have H (z : ℕ) (hz : 3≤z) : headroom z=2*level z-1 := by
    simp [headroom,show z≠0 by omega,show z≠1 by omega,show z≠2 by omega]
  rw [H _ hi,H _ (by omega)]
  by_cases bad : level t=1 ∧ level (t+k)=0 ∧ k=2
  · obtain ⟨a,b,rfl⟩ := bad
    unfold level at a b; split_ifs at a b <;> omega
  · omega

def cap (n : ℕ) := n.factorization 2 + headroom (n.factorization 2)

def AnyOddOrBinary (x y : ℕ) := Expansion x y ∨ OddSplit x y

theorem cap_properties {x y : ℕ} (e : AnyOddOrBinary x y) :
    x<y ∧ (IsUnitaryPerfect y ↔ IsUnitaryPerfect x) ∧ cap y ≤ cap x := by
  rcases e with b|o
  · obtain ⟨same,less,_⟩ := expansion_properties b
    obtain ⟨t,k,p,j,m,ht,hk,hp,dist,hj,hm,om,pm,seed,X,Y⟩ := b.data
    have hpPos := hp.pos
    have t0 : x.factorization 2=t := X ▸ binary_valuation hm om
    have y0 : y.factorization 2=t+k := by
      rw [Y,Nat.mul_assoc]
      have c := (Nat.coprime_primes Nat.prime_two hp).mpr dist.symm
      exact binary_valuation (by positivity) ((c.pow_right j).mul_right om)
    have k2 := drop_le_two (a:=t+k) (k:=k) ⟨p^j,seed⟩
    have grow : x < y := by
      have scale : 2^t<2^(t+k) := Nat.pow_lt_pow_right (by decide) (by omega)
      have more := Nat.le_mul_of_pos_right (2^(t+k)) (Nat.pow_pos hpPos (n:=j))
      rw [X,Y]; exact Nat.mul_lt_mul_of_pos_right (scale.trans_le more) hm
    refine ⟨grow,same,?_⟩
    unfold cap; rw [y0,t0] at less ⊢; exact headroom_step ht hk k2 less
  · obtain ⟨p,t,u,m,hp,p2,ht,hm,ou,_,lt,pm,um,eq,X,Y⟩ := o
    have pp := hp.pos
    have up : 0<u := by omega
    have powU : U (p^t)=1+p^t := by
      simp [U,Nat.primeFactors_pow p ht.ne',hp.primeFactors,hp.factorization_pow]
    have per := exchange (by positivity : 0<p^t) up (pm.pow_left t) um
      (by simpa only [powU] using eq)
    have nod {b : ℕ} (ob : Odd b) : b.factorization 2=0 :=
      Nat.factorization_eq_zero_of_not_dvd (by have := Nat.odd_iff.mp ob; omega)
    have same : y.factorization 2=x.factorization 2 := by
      rw [X,Y,Nat.factorization_mul up.ne' hm.ne',Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',
        Finsupp.add_apply,Finsupp.add_apply,nod ou,nod (hp.odd_of_ne_two p2).pow]
    refine ⟨X ▸ Y ▸ Nat.mul_lt_mul_of_pos_right lt hm,X ▸ Y ▸ per.symm,?_⟩
    simp [cap,same]

theorem split_divides {x y : ℕ} (e : AnyOddOrBinary x y) : x∣y := by
  rcases e with b|o
  · obtain ⟨t,k,p,j,m,_,_,_,_,_,_,_,_,_,X,Y⟩ := b.data
    exact ⟨2^k*p^j,by rw [X,Y,pow_add]; ring⟩
  · obtain ⟨p,t,u,m,_,_,_,_,ou,_,_,_,_,eq,X,Y⟩ := o
    obtain ⟨v,form⟩ := (odd_component_budget ou eq).1
    exact ⟨v,by rw [X,Y,form]; ring⟩

def no_split (n : ℕ) : Prop := ¬∃ x, AnyOddOrBinary x n

theorem below_root_cap {n : ℕ} (un : IsUnitaryPerfect n) :
    ∃ r, IsUnitaryPerfect r ∧ no_split r ∧ r∣n ∧ cap n≤cap r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : no_split n
    · exact ⟨n,un,h,dvd_rfl,le_rfl⟩
    obtain ⟨x,e⟩ := Classical.not_not.mp h
    obtain ⟨lt,same,capLe⟩ := cap_properties e
    obtain ⟨r,perf,irr,old,b⟩ := ih x lt (same.mp un)
    exact ⟨r,perf,irr,old.trans (split_divides e),capLe.trans b⟩

theorem root_divisor_within_seven {n : ℕ} (un : IsUnitaryPerfect n) :
    ∃ r, IsUnitaryPerfect r ∧ no_split r ∧ r∣n ∧ n.factorization 2 ≤ r.factorization 2+7 := by
  obtain ⟨r,perf,root,dvd,b⟩ := below_root_cap un
  have seven := headroom_bound (r.factorization 2)
  unfold cap at b
  exact ⟨r,perf,root,dvd,by omega⟩

/-- Arbitrarily many new odd components are allowed in each odd split. -/
theorem finite_iff_no_split :
    {n : ℕ | IsUnitaryPerfect n}.Finite ↔ {n : ℕ | IsUnitaryPerfect n ∧ no_split n}.Finite := by
  constructor
  · intro h; exact h.subset (fun _ z => z.1)
  intro roots
  have finite_at (r : ℕ) : {n : ℕ | IsUnitaryPerfect n ∧ n.factorization 2≤cap r}.Finite := by
    apply ((Set.finite_Iic (cap r+2)).biUnion (fun k _ => finite_card_primeFactors k)).subset
    intro n ⟨un,b⟩
    have c := card_primeFactors_le un
    rw [←Nat.factorization_def n Nat.prime_two] at c
    exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨un,rfl⟩
  apply (roots.biUnion (fun r _ => finite_at r)).subset
  intro n un
  obtain ⟨r,perf,root,_,b⟩ := below_root_cap un
  exact Set.mem_iUnion₂.mpr ⟨r,⟨perf,root⟩,un,(Nat.le_add_right _ _).trans b⟩

#print axioms odd_component_budget
#print axioms root_divisor_within_seven
#print axioms below_root_cap
#print axioms finite_iff_no_split
end Erdos1052.PrimePowerSplit
