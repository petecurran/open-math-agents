import SmallJumpGrowth

/-! Periodic runs of consecutive binary exponents for which 2^a+1 has
arbitrarily many distinct prime factors. -/
namespace Erdos1052.PrimePowerSplit
open Finset

private theorem lift_growth {x l : ℕ} (hx : 2 ≤ x) (hl : 2 ≤ l) : x+1 < x^l+1 := by
  have lt : x^1 < x^l := Nat.pow_lt_pow_right (by omega) (by omega)
  simpa using lt

/-- From a positive exponent e one can reach an odd multiple congruent to e
modulo P, retaining all previous seed primes and adding a genuinely new one. -/
theorem lift_new_seed {e P : ℕ} (ep : 0 < e) (pp : 0 < P) :
    ∃ f k, f=e+P*k ∧ e ≤ f ∧
      (2^e+1).primeFactors.card < (2^f+1).primeFactors.card := by
  let x := (2:ℕ)^e
  let B := x+1
  let l := 2*P*B+1
  have xp : 2 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) ep
  have bp : 0 < B := Nat.succ_pos _
  have pos : 0 < 2*P*B := by positivity
  have lp : 2 ≤ l := by dsimp [l]; omega
  have odd : Odd l := ⟨P*B,by dsimp [l]; ring⟩
  have divisor : B ∣ x^l+1 := by simpa only [B,one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨G,GF⟩ := divisor
  have greater : 1 < G := by
    have lo := lift_growth xp lp
    change B < x^l+1 at lo
    rw [GF] at lo
    by_contra! h; have low := Nat.mul_le_mul_left B h; omega
  obtain ⟨q,hq,qG⟩ := Nat.exists_prime_and_dvd greater.ne'
  have gp : 0 < G := by omega
  have qnot : ¬q ∣ B := by
    intro qB
    have q2 : q≠2 := by rintro rfl; have even := dvd_pow_self 2 ep.ne'; dsimp [B,x] at qB; omega
    have ql : ¬q ∣ l := by
      intro dz
      have db : q∣2*P*B := qB.trans (dvd_mul_left _ _)
      exact hq.not_dvd_one ((Nat.dvd_add_right db).mp dz)
    have qx : ¬q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp qB)
    letI : Fact q.Prime := ⟨hq⟩
    have lift : padicValNat q (x^l+1)=padicValNat q B+padicValNat q l := by
      simpa only [B,one_pow] using padicValNat.pow_add_pow (hq.odd_of_ne_two q2) qB qx odd
    rw [GF,padicValNat.mul bp.ne' gp.ne',padicValNat.eq_zero_of_not_dvd ql] at lift
    have posq := hq.factorization_pos_of_dvd gp.ne' qG
    rw [Nat.factorization_def G hq] at posq
    omega
  have newp : q ∈ (x^l+1).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq,GF ▸ qG.trans (dvd_mul_left _ _),by positivity⟩
  have sub : B.primeFactors ⊆ (x^l+1).primeFactors := fun p m =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors m,
      (Nat.dvd_of_mem_primeFactors m).trans ⟨G,GF⟩,by positivity⟩
  have strict := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same =>
    qnot (Nat.dvd_of_mem_primeFactors (same ▸ newp))⟩
  refine ⟨e*l,2*e*B,by dsimp [l]; ring,?_,?_⟩
  · exact Nat.le_mul_of_pos_right _ (by omega)
  · rw [pow_mul]; exact Finset.card_lt_card strict

theorem many_in_progression {c P : ℕ} (cp : 0 < c) (pp : 0 < P) (h : ℕ) :
    ∃ k, h ≤ (2^(c+P*k)+1).primeFactors.card := by
  induction h with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ h ih =>
    obtain ⟨k,old⟩ := ih
    obtain ⟨f,s,form,_,growth⟩ := lift_new_seed (by omega : 0 < c+P*k) pp
    refine ⟨k+s,?_⟩
    have eq : c+P*(k+s)=f := by rw [form]; ring
    rw [eq]; omega

/-- For every length L and target count H there is a recurring interval
of L consecutive exponents all having at least H distinct primes in the seed. -/
theorem intervals (L H : ℕ) :
    ∃ b P : ℕ, 0 < P ∧ ∀ n i : ℕ, 1 ≤ i → i ≤ L →
      H ≤ (2^(b+P*n+i)+1).primeFactors.card := by
  induction L with
  | zero => exact ⟨0,1,by decide,by omega⟩
  | succ L ih =>
    obtain ⟨b,P,pp,old⟩ := ih
    obtain ⟨k,big⟩ := many_in_progression (by omega : 0 < b+(L+1)) pp H
    let e := b+(L+1)+P*k
    have ep : 0 < e := by dsimp [e]; omega
    refine ⟨b+P*k,P*(2*e),by positivity,?_⟩
    intro n i lo hi
    by_cases prior : i ≤ L
    · have eq : b+P*k+P*(2*e)*n+i=b+P*(k+2*e*n)+i := by ring
      rw [eq]; exact old _ _ lo prior
    have last : i=L+1 := by omega
    have eq : b+P*k+P*(2*e)*n+i=e*(2*(P*n)+1) := by rw [last]; dsimp [e]; ring
    have odd : Odd (2*(P*n)+1) := ⟨P*n,rfl⟩
    have d : 2^e+1∣2^(b+P*k+P*(2*e)*n+i)+1 := by
      rw [eq,pow_mul]; simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^e) 1
    apply big.trans (Finset.card_le_card ?_)
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,(Nat.dvd_of_mem_primeFactors hq).trans d,by positivity⟩

#print axioms many_in_progression
#print axioms intervals
end Erdos1052.PrimePowerSplit
