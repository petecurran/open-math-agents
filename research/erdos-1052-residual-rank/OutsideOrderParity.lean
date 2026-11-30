import EvenPeriodWeight

/-! An unconditional tradeoff between the sums of the even and odd
multiplicative orders of the primes outside the binary seed. -/
namespace Erdos1052.OutsideOrderParity
open Finset

noncomputable def ord (p : ℕ) := orderOf (2 : ZMod p)
def outside (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2^n.factorization 2+1)
noncomputable def evenBases (n : ℕ) := (outside n).filter (fun p => ord p % 2 = 0)
noncomputable def oddBases (n : ℕ) := (outside n).filter (fun p => ¬ ord p % 2 = 0)
noncomputable def degree (S : Finset ℕ) := ∑ d ∈ S.image ord,d

private theorem ord_pos {p : ℕ} (pp : p.Prime) (odd : p≠2) : 0<ord p := by
  let _ : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p)≠0 := by
    intro h
    exact odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  exact Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one nz) (by have := pp.two_le; omega)

private theorem test (m p : ℕ) : ord p ∣ m ↔ p ∣ 2^m-1 := by
  rw [ord,orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1≤2^m)]
  exact sub_eq_zero.symm

private theorem sum_weights (S : Finset ℕ) (e : ℕ → ℕ)
    (props : ∀ p∈S, p.Prime ∧ p≠2) :
    (∑ p∈S,(p^e p+1).factorization 2) ≤ degree S := by
  classical
  rw [←sum_fiberwise_of_maps_to (fun p (hp : p∈S) => mem_image_of_mem ord hp)]
  apply sum_le_sum
  intro d member
  obtain ⟨q,hq,rfl⟩ := mem_image.mp member
  apply OrderBinaryBudget.orders_dividing _ (ord_pos (props q hq).1 (props q hq).2)
  intro p hp
  obtain ⟨mem,eq⟩ := mem_filter.mp hp
  exact ⟨(props p mem).1,(props p mem).2,eq.dvd⟩

private theorem cardinal_price (k : ℕ) (S : Finset ℕ)
    (props : ∀ p∈S,p.Prime ∧ p≠2) : k*S.card ≤ k*2^k+degree S := by
  classical
  let D := S.image ord
  let X := ∏ d∈D,(2^d-1)
  have dp (d : ℕ) (hd : d∈D) : 0<d := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact ord_pos (props p hp).1 (props p hp).2
  have xp : 0<X := prod_pos (fun d hd => by have := Nat.one_lt_two_pow (dp d hd).ne'; omega)
  have sub : S ⊆ X.primeFactors := by
    intro p hp
    have dv := (test (ord p) p).mp (dvd_refl _)
    exact Nat.mem_primeFactors.mpr ⟨(props p hp).1,
      dvd_trans dv (dvd_prod_of_mem (fun d : ℕ => 2^d-1) (mem_image_of_mem ord hp)),xp.ne'⟩
  let T := S.filter (fun p => 2^k≤p)
  let U := S.filter (fun p => ¬ 2^k≤p)
  have large : k*T.card ≤ degree S := by
    have dvd := (prod_dvd_prod_of_subset T X.primeFactors id ((filter_subset ..).trans sub)).trans
      (Nat.prod_primeFactors_dvd X)
    have lower := pow_card_le_prod T id (2^k) (fun p hp => (mem_filter.mp hp).2)
    have upper : X ≤ 2^(degree S) := by
      dsimp [X,degree,D]
      rw [←prod_pow_eq_pow_sum]
      exact prod_le_prod' (fun d _ => Nat.sub_le ..)
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact lower.trans ((Nat.le_of_dvd xp dvd).trans upper)
  have small : U.card ≤ 2^k := by
    have ss : U ⊆ range (2^k) := fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
    simpa using card_le_card ss
  have split : T.card+U.card=S.card := card_filter_add_card_filter_not ..
  rw [←split,Nat.mul_add]
  exact (Nat.add_le_add large (Nat.mul_le_mul_left k small)).trans_eq (Nat.add_comm ..)

private theorem light_even {p e : ℕ} (pp : p.Prime) (odd : p≠2) (even : ord p%2=0) :
    (p^e+1).factorization 2 ≤ 2 := by
  let h := ord p/2
  have full : ord p=2*h := by dsimp [h]; omega
  have smaller : h<ord p := by have := ord_pos pp odd; dsimp [h]; omega
  have hp : 0<h := by have := ord_pos pp odd; omega
  have root := (test (2*h) p).mp (full ▸ dvd_refl _)
  rw [EvenPeriodWeight.split_square] at root
  rcases pp.dvd_mul.mp root with early | seed
  · have bound := Nat.le_of_dvd hp ((test h p).mpr early)
    omega
  · exact OutsideOrderBudget.seed_weight pp odd seed

theorem tradeoff {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (apos : 0<n.factorization 2) (k : ℕ) :
    k*(n.factorization 2+1) ≤ k*(2*(2^n.factorization 2+1:ℕ).primeFactors.card+
      degree (oddBases n))+2*(k*2^k+degree (evenBases n)) := by
  classical
  let S := n.primeFactors.erase 2
  let A := S.filter (fun p => p∣2^n.factorization 2+1)
  let B := outside n
  let E := evenBases n
  let O := oddBases n
  let w := fun p => (p^n.factorization p+1).factorization 2
  have props (p : ℕ) (hp : p∈S) : p.Prime ∧ p≠2 := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors mem,odd⟩
  have outsideProps (p : ℕ) (hp : p∈B) := props p (mem_filter.mp hp).1
  have evenProps (p : ℕ) (hp : p∈E) := outsideProps p (mem_filter.mp hp).1
  have seed := EvenPeriodWeight.seed_group (n.factorization 2) A (fun p => n.factorization p) (by
    intro p hp
    obtain ⟨mem,dv⟩ := mem_filter.mp hp
    exact ⟨(props p mem).1,(props p mem).2,dv⟩)
  have two : EvenPeriodWeight.weightFactor (n.factorization 2) ≤ 2 := by
    unfold EvenPeriodWeight.weightFactor; split <;> omega
  have first : ∑ p∈A,w p ≤ 2*(2^n.factorization 2+1:ℕ).primeFactors.card :=
    seed.trans (Nat.mul_le_mul_right _ two)
  have second : ∑ p∈O,w p ≤ degree O :=
    sum_weights O (fun p => n.factorization p) (fun p hp => outsideProps p (mem_filter.mp hp).1)
  have third : ∑ p∈E,w p ≤ 2*E.card := calc
    _ ≤ ∑ _p∈E,2 := sum_le_sum (fun p hp => light_even (evenProps p hp).1 (evenProps p hp).2 (mem_filter.mp hp).2)
    _ = _ := by simp [mul_comm]
  have split : (∑ p∈A,w p)+(∑ p∈B,w p)=n.factorization 2+1 :=
    (sum_filter_add_sum_filter_not S (fun p => p∣2^n.factorization 2+1) w).trans
      (OutsideOrderBudget.total_weight up apos)
  have both : (∑ p∈E,w p)+(∑ p∈O,w p)=∑ p∈B,w p :=
    sum_filter_add_sum_filter_not B (fun p => ord p%2=0) w
  have charge : n.factorization 2+1 ≤ 2*(2^n.factorization 2+1:ℕ).primeFactors.card+degree O+2*E.card := by omega
  have scaled := Nat.mul_le_mul_left k charge
  have price := cardinal_price k E evenProps
  change _ ≤ k*(2*(2^n.factorization 2+1:ℕ).primeFactors.card+degree O)+2*(k*2^k+degree E)
  nlinarith only [scaled,price]

#print axioms tradeoff
end Erdos1052.OutsideOrderParity
