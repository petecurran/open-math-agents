import PrimitiveSeedMass

/-! Reciprocal prime mass in a single new layer of a period twice a
prime power, and a summable bound for infinitely many layers. -/
namespace Erdos1052.PrimePowerPeriodLayer
open Finset

theorem order_test (m p : ℕ) : orderOf (2 : ZMod p) ∣ m ↔ p ∣ 2^m-1 := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_zero_iff]
  push_cast [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2^m)]
  exact sub_eq_zero.symm

theorem modulus {b p j : ℕ} (bp : b.Prime) (pp : p.Prime) (odd : p ≠ 2)
    (current : orderOf (2 : ZMod p) ∣ 2*b^(j+1))
    (first : ¬ orderOf (2 : ZMod p) ∣ 2*b^j) : 2*b^(j+1) ∣ p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h
    exact odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  have card := ZMod.orderOf_dvd_card_sub_one nz
  obtain ⟨x,y,dx,dy,eq⟩ := exists_dvd_and_dvd_of_dvd_mul current
  obtain ⟨i,small,rfl⟩ := (Nat.dvd_prime_pow bp).mp dy
  have top : i = j+1 := by
    by_contra different
    apply first
    rw [eq]
    exact mul_dvd_mul dx (pow_dvd_pow b (by omega))
  subst i
  rw [eq] at card
  by_cases two : b=2
  · have xtwo : x=2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp dx with one | yes
      · exfalso
        apply first
        rw [eq,one,one_mul,two,pow_succ, Nat.mul_comm]
      · exact yes
    rwa [xtwo] at card
  · have parity := pp.odd_of_ne_two odd
    obtain ⟨z,hz⟩ := parity
    have even : 2 ∣ p-1 := by omega
    have cop := ((Nat.coprime_primes Nat.prime_two bp).mpr (Ne.symm two)).pow_right (j+1)
    exact cop.mul_dvd_of_dvd_of_dvd even ((dvd_mul_left (b^(j+1)) x).trans card)

private theorem harmonic_mono : Monotone harmonic := monotone_nat_of_le_succ (fun i => by
  rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))

private theorem average {m u : ℕ} (h : 2^u ≤ m) : harmonic m / m ≤ (u+1:ℚ)/2^u := by
  have anti : Antitone (fun i : ℕ => harmonic (i+1)/(i+1:ℚ)) := by
    apply antitone_nat_of_succ_le
    intro i
    have one : (1:ℚ) ≤ harmonic (i+1) := by
      simpa [harmonic_succ, harmonic_zero] using harmonic_mono (show 0+1 ≤ i+1 by omega)
    simp only [Nat.cast_succ]
    rw [harmonic_succ (i+1)]
    push_cast
    have lesser : (i+1:ℚ)/(i+1+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = harmonic (i+1)*(i+1)+(i+1:ℚ)/(i+1+1) := by ring
      _ ≤ harmonic (i+1)*(i+1)+harmonic (i+1) := by linarith
      _ = _ := by ring
  have mp : 0 < m := (by positivity : 0 < 2^u).trans_le h
  have pos : 0 < (2:ℕ)^u := by positivity
  have reduce := anti (show 2^u-1 ≤ m-1 by omega)
  have casted (t : ℕ) (tp : 0 < t) : ((t-1:ℕ):ℚ)+1 = t := by
    exact_mod_cast Nat.sub_add_cancel (show 1 ≤ t by omega)
  simp only [Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.sub_add_cancel (show 1 ≤ 2^u by omega),
    casted m mp, casted (2^u) pos, Nat.cast_pow, Nat.cast_ofNat] at reduce
  apply reduce.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have harm := harmonic_le_one_add_log (2^u)
  have log := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  push_cast at harm
  rw [Real.log_pow] at harm
  exact_mod_cast (show ((harmonic (2^u):ℚ):ℝ) ≤ u+1 by
    nlinarith only [harm,mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (α := ℝ) u)])

theorem layer {m u : ℕ} (scale : 2^u ≤ m) (S : Finset ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ p ∣ 2^m-1 ∧ m ∣ p-1) :
    (∑ p ∈ S, (p : ℚ)⁻¹) ≤ (u+1:ℚ)/2^u := by
  have mp : 0 < m := (by positivity : 0 < 2^u).trans_le scale
  have pos : 0 < (2^m-1 : ℕ) := by have := Nat.one_lt_two_pow mp.ne'; omega
  have sub : S ⊆ (2^m-1:ℕ).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(primes p hp).1,(primes p hp).2.1,pos.ne'⟩
  have lower := pow_card_le_prod S id 2 (fun p hp => (primes p hp).1.two_le)
  have dvd := (prod_dvd_prod_of_subset S _ id sub).trans (Nat.prod_primeFactors_dvd (2^m-1))
  have card : S.card ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (lower.trans ((Nat.le_of_dvd pos dvd).trans (Nat.sub_le ..)))
  have price := PrimitiveSeedMass.progression S m mp (fun p => (p-1)/m) (by
    intro p hp
    have data := primes p hp
    have exactMul := Nat.mul_div_cancel' data.2.2
    have atLeast := data.1.two_le
    refine ⟨Nat.pos_of_ne_zero (fun z => ?_),by omega⟩
    rw [z,mul_zero] at exactMul
    omega)
  calc
    _ ≤ harmonic m / m := by
      apply (le_div_iff₀ (by exact_mod_cast mp : 0 < (m:ℚ))).mpr
      simpa [mul_comm] using price.trans (harmonic_mono card)
    _ ≤ _ := average scale

theorem weighted_geometric {A B r : ℚ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 1 < r) (N : ℕ) :
    (∑ i ∈ range N, (A+B*i)/r^i) ≤ A*r/(r-1)+B*r/(r-1)^2 := by
  let f := fun i : ℕ => ((A+B*i)*r/(r-1)+B*r/(r-1)^2)/r^i
  have rp := lt_trans (by norm_num : (0:ℚ)<1) hr
  have step (i : ℕ) : (A+B*i)/r^i + f (i+1) = f i := by
    dsimp [f]; push_cast; rw [pow_succ]
    field_simp [ne_of_gt (sub_pos.mpr hr),rp.ne']
    ring
  have eq (n : ℕ) : (∑ i ∈ range n, (A+B*i)/r^i)+f n = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rwa [sum_range_succ,add_assoc,step]
  have delta : 0 < r-1 := sub_pos.mpr hr
  have nn : 0 ≤ f N := by dsimp [f]; positivity
  have exactSum := eq N
  simp only [f,Nat.cast_zero,mul_zero,add_zero,pow_zero,div_one] at exactSum
  linarith

#print axioms layer
#print axioms modulus
#print axioms weighted_geometric
end Erdos1052.PrimePowerPeriodLayer
