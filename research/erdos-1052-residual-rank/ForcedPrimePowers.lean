import SeedFactorIntervals

/-! For any prescribed exponent, periodic blocks force arbitrarily many large
prime powers in every unitary perfect number at those binary exponents. -/
namespace Erdos1052.PrimePowerSplit
open FriendlyBlocks

private theorem large_part (s : Finset ℕ) (H T : ℕ) (big : H+T+1 ≤ s.card) :
    H ≤ (s.filter (T < ·)).card := by
  have small : s.filter (fun q => ¬ T < q) ⊆ Finset.range (T+1) := by
    intro q h
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp h).2; omega)
  have bound := Finset.card_le_card small
  rw [Finset.card_range] at bound
  have split := Finset.card_filter_add_card_filter_not (s:=s) (p:=fun q => T < q)
  omega

private theorem nearby {b i j L q : ℕ} (ij : i < j) (jl : j ≤ L)
    (qi : q ∣ 2^(b+i)+1) (qj : q ∣ 2^(b+j)+1) : q ≤ 2^L := by
  let d := j-i
  have pos : 0 < d := by dsimp [d]; omega
  have high : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) pos
  have sums : b+j = (b+i)+d := by dsimp [d]; omega
  have eq : 2^(b+j)+1+(2^d-1)=(2^(b+i)+1)*2^d := by
    rw [sums,pow_add,add_mul,one_mul]; omega
  have hit : q ∣ 2^(b+j)+1+(2^d-1) := eq ▸ qi.trans (dvd_mul_right _ _)
  have low := Nat.le_of_dvd (by omega : 0 < 2^d-1) ((Nat.dvd_add_right qj).mp hit)
  have top : 2^d ≤ 2^L := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
  omega

/-- Inside every positive progression of exponents, find one whose seed has
at least H distinct prime divisors above M, each to exponent at least E. -/
theorem seed_powers_in_progression (H M E : ℕ) {c P : ℕ} (cp : 0 < c) (pp : 0 < P) :
    ∃ k : ℕ, ∃ S : Finset ℕ, H ≤ S.card ∧ ∀ q ∈ S, q.Prime ∧ M < q ∧ q^E ∣ 2^(c+P*k)+1 := by
  let T := M+2*P+2
  obtain ⟨k,many⟩ := many_in_progression cp pp (H+T+1)
  let e := c+P*k
  let S := (2^e+1).primeFactors.filter (T < ·)
  have count : H ≤ S.card := large_part _ H T many
  let Q := ∏ q ∈ S, q^E
  have specs {q : ℕ} (h : q ∈ S) : q.Prime ∧ T < q ∧ q ∣ 2^e+1 := by
    obtain ⟨m,g⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors m,g,Nat.dvd_of_mem_primeFactors m⟩
  have cop : Nat.Coprime Q (2*P) := Nat.coprime_prod_left_iff.mpr (by
    intro q h
    obtain ⟨prime,gt,_⟩ := specs h
    apply Nat.Coprime.pow_left
    apply prime.coprime_iff_not_dvd.mpr
    intro d
    have low := Nat.le_of_dvd (by positivity : 0 < 2*P) d
    dsimp [T] at gt; omega)
  let l := Q^(2*P).totient
  have qp : 0 < Q := Finset.prod_pos (fun q h => pow_pos (specs h).1.pos E)
  have lp : 0 < l := pow_pos qp _
  have modl : l ≡ 1 [MOD 2*P] := Nat.ModEq.pow_totient cop
  obtain ⟨s,ls⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ l)).mp modl.symm
  have odd : Odd l := ⟨P*s,by rw [ls]; ring⟩
  have ep : 0 < e := by dsimp [e]; omega
  have location : c+P*(k+2*e*s)=e*l := by rw [ls]; dsimp [e]; ring
  refine ⟨k+2*e*s,S,count,?_⟩
  intro q h
  obtain ⟨prime,gt,div⟩ := specs h
  have q2 : q ≠ 2 := (lt_of_le_of_lt (Nat.le_add_left 2 (M+2*P)) gt).ne'
  have mq : M < q := lt_of_le_of_lt ((Nat.le_add_right M (2*P)).trans (Nat.le_add_right _ 2)) gt
  refine ⟨prime,mq,?_⟩
  have dl : q^E ∣ l := (Finset.dvd_prod_of_mem (fun q : ℕ => q^E) h).trans
    (dvd_pow_self Q (Nat.totient_pos.mpr (by positivity : 0 < 2*P)).ne')
  let : Fact q.Prime := ⟨prime⟩
  have v := (prime.pow_dvd_iff_le_factorization lp.ne').mp dl
  rw [Nat.factorization_def l prime] at v
  have notdiv : ¬ q ∣ 2^e := fun h => prime.not_dvd_one ((Nat.dvd_add_right h).mp div)
  have lift : padicValNat q ((2^e)^l+1)=padicValNat q (2^e+1)+padicValNat q l := by
    simpa only [one_pow] using padicValNat.pow_add_pow (prime.odd_of_ne_two q2) div notdiv odd
  rw [location,pow_mul,prime.pow_dvd_iff_le_factorization (by positivity),Nat.factorization_def _ prime,lift]
  omega

private theorem seed_power_intervals (L H M E : ℕ) :
    ∃ b P : ℕ, 0 < P ∧ ∃ S : ℕ → Finset ℕ, ∀ i, 1 ≤ i → i ≤ L →
      H ≤ (S i).card ∧ ∀ q ∈ S i, q.Prime ∧ M < q ∧ ∀ j : ℕ, q^E ∣ 2^(b+P*j+i)+1 := by
  induction L with
  | zero => exact ⟨0,1,by decide,fun _ => ∅,by omega⟩
  | succ L ih =>
    obtain ⟨b,P,pp,S,old⟩ := ih
    obtain ⟨k,V,big,hit⟩ := seed_powers_in_progression H M E (by omega : 0 < b+(L+1)) pp
    let e := b+(L+1)+P*k
    have ep : 0 < e := by dsimp [e]; omega
    refine ⟨b+P*k,P*(2*e),by positivity,fun i => if i ≤ L then S i else V,?_⟩
    intro i ip il
    by_cases h : i ≤ L
    · simp only [if_pos h]
      obtain ⟨prior,primes⟩ := old i ip h
      refine ⟨prior,?_⟩
      intro q member
      obtain ⟨prime,large,allj⟩ := primes q member
      refine ⟨prime,large,fun j => ?_⟩
      rw [show b+P*k+P*(2*e)*j+i=b+P*(k+2*e*j)+i by ring]
      exact allj _
    · simp only [if_neg h]
      refine ⟨big,?_⟩
      intro q member
      obtain ⟨prime,large,seed⟩ := hit q member
      refine ⟨prime,large,fun j => seed.trans ?_⟩
      have eq : b+P*k+P*(2*e)*j+i=e*(2*(P*j)+1) := by
        rw [show i=L+1 by omega]; dsimp [e]; ring
      have odd : Odd (2*(P*j)+1) := ⟨P*j,rfl⟩
      rw [eq,pow_mul]; simpa only [e,one_pow] using odd.nat_add_dvd_pow_add_pow (2^e) 1

/-- Within each recurring block there are H fixed, distinct primes above M
per offset. Their E-th powers divide every unitary perfect number at that
offset. No prime occurs at two different offsets. -/
theorem forced_prime_power_blocks (L H M E : ℕ) :
    ∃ b P : ℕ, 0 < P ∧ ∃ S : ℕ → Finset ℕ,
      (∀ i, 1 ≤ i → i ≤ L → H ≤ (S i).card ∧
        ∀ q ∈ S i, q.Prime ∧ M < q ∧
          ∀ j n, IsUnitaryPerfect n → n.factorization 2=b+P*j+i → q^E ∣ n) ∧
      (∀ i j, 1 ≤ i → i < j → j ≤ L → Disjoint (S i) (S j)) := by
  let T := M+2^L+2
  obtain ⟨b,P,pp,S,hit⟩ := seed_power_intervals L H T (E+1)
  have single {q i : ℕ} (ip : 1 ≤ i) (il : i ≤ L) (mem : q ∈ S i) : q ∣ 2^(b+i)+1 := by
    have d := ((hit i ip il).2 q mem).2.2 0
    simpa using (dvd_pow_self q (Nat.succ_ne_zero E)).trans d
  refine ⟨b,P,pp,S,?_,?_⟩
  · intro i ip il
    obtain ⟨big,allq⟩ := hit i ip il
    refine ⟨big,?_⟩
    intro q mem
    obtain ⟨prime,gt,div⟩ := allq q mem
    have two : q ≠ 2 := (lt_of_le_of_lt (Nat.le_add_left 2 (M+2^L)) gt).ne'
    have mq : M < q := lt_of_le_of_lt ((Nat.le_add_right M (2^L)).trans (Nat.le_add_right _ 2)) gt
    refine ⟨prime,mq,?_⟩
    intro j n perf ha
    have base : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),perf.2.ne'⟩
    have seed : 2^(b+P*j+i)+1 ∣ 2*n := by
      rw [←(perfect_iff perf.2).mp perf]
      simpa [U,ha,Nat.add_comm] using
        (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) base)
    have c : q.Coprime 2 := prime.coprime_iff_not_dvd.mpr
      (fun d => two ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d))
    exact (c.pow_left E).dvd_of_dvd_mul_left
      ((pow_dvd_pow q (Nat.le_succ E)).trans ((div j).trans seed))
  · intro i j ip ij jl
    apply Finset.disjoint_left.mpr
    intro q mi mj
    have gt := ((hit i ip (by omega)).2 q mi).2.1
    have bound := nearby ij jl (single ip (by omega) mi) (single (by omega) jl mj)
    dsimp [T] at gt; omega

/-- Families with at most H repeated odd primes above M miss periodically
recurring runs of L consecutive binary exponents. -/
theorem repeated_prime_gaps (L H M : ℕ) :
    ∃ b P : ℕ, 0 < P ∧ ∀ j i n : ℕ, 1 ≤ i → i ≤ L →
      IsUnitaryPerfect n → (n.primeFactors.filter (fun q => 2 < q ∧ M < q ∧ q^2 ∣ n)).card ≤ H →
      n.factorization 2 ≠ b+P*j+i := by
  obtain ⟨b,P,pp,S,hit,_⟩ := forced_prime_power_blocks L (H+1) (M+2) 2
  refine ⟨b,P,pp,?_⟩
  intro j i n ip il perf cap ha
  obtain ⟨big,forced⟩ := hit i ip il
  have sub : S i ⊆ n.primeFactors.filter (fun q => 2 < q ∧ M < q ∧ q^2 ∣ n) := by
    intro q member
    obtain ⟨prime,gt,d⟩ := forced q member
    have square := d j n perf ha
    have base := (dvd_pow_self q (by decide : 2 ≠ 0)).trans square
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,base,perf.2.ne'⟩,by omega,by omega,square⟩
  have le := Finset.card_le_card sub
  omega

/-- A small explicit adjacent pair for the sole repeated odd prime 3. -/
theorem sole_three_gap {n : ℕ} (perf : IsUnitaryPerfect n)
    (sole : ∀ q, q.Prime → q ≠ 2 → q^2 ∣ n → q=3) (j : ℕ) :
    n.factorization 2 ≠ 170+3420*j ∧ n.factorization 2 ≠ 171+3420*j := by
  have exclude {q h t : ℕ} (prime : q.Prime) (q2 : q ≠ 2) (q3 : q ≠ 3)
      (hp : 0 < h) (cert : q^2 ∣ 2^h+1) :
      n.factorization 2 ≠ h*(2*t+1) := by
    intro ha
    have odd : Odd (2*t+1) := ⟨t,rfl⟩
    have shift : 2^h+1 ∣ 2^(h*(2*t+1))+1 := by
      rw [pow_mul]; simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^h) 1
    have base : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by rw [ha]; positivity),perf.2.ne'⟩
    have seed : 2^(h*(2*t+1))+1 ∣ 2*n := by
      rw [←(perfect_iff perf.2).mp perf]
      simpa [U,ha,Nat.add_comm] using
        (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) base)
    have cop : q.Coprime 2 := prime.coprime_iff_not_dvd.mpr
      (fun d => q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp d))
    exact q3 (sole q prime q2 ((cop.pow_left 2).dvd_of_dvd_mul_left (cert.trans (shift.trans seed))))
  constructor
  · rw [show 170+3420*j=10*(2*(8+171*j)+1) by ring]
    exact exclude (q:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show 171+3420*j=171*(2*(10*j)+1) by ring]
    exact exclude (q:=19) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms seed_powers_in_progression
#print axioms forced_prime_power_blocks
#print axioms repeated_prime_gaps
#print axioms sole_three_gap
end Erdos1052.PrimePowerSplit
