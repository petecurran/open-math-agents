import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Prime obstructions to repeated dyadic words, independent of the starting prime.
For a span s and bit mask b, shifting the binary pattern by t positions
multiplies b modulo 2^s-1 by 2^t. -/
namespace Erdos1052.PrimeChainPrimitivePeriod

def Primitive (s b : ℕ) : Prop :=
  ∀ t, 0 < t → t < s → ¬ (2^s-1) ∣ b * (2^t-1)

/-- If the square factors of the Mersenne number have no excess beyond s,
every primitive pattern admits a prime at which its affine return map
is a nonzero translation. -/
theorem translation_prime {s b : ℕ} (hs : 1 < s) (hb : 0 < b) (small : b < 2^s-1)
    (primitive : Primitive s b)
    (cap : ∀ p : ℕ, p.Prime → p ∣ 2^s-1 →
      (2^s-1).factorization p ≤ s.factorization p + 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^s-1 ∧ ¬p ∣ b := by
  let m := 2^s-1
  let g := m.gcd b
  let d := m/g
  let c := b/g
  have mp : 0 < m := lt_trans hb small
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b mp
  have gm : g ∣ m := Nat.gcd_dvd_left _ _
  have gb : g ∣ b := Nat.gcd_dvd_right _ _
  have md : g*d=m := Nat.mul_div_cancel' gm
  have bc : g*c=b := Nat.mul_div_cancel' gb
  have dc : d.Coprime c := Nat.coprime_div_gcd_div_gcd gp
  have cpos : 0 < c := Nat.pos_of_ne_zero (fun z => hb.ne' (bc.symm.trans (by rw [z, Nat.mul_zero])))
  have dlarge : 1 < d := by
    by_contra! bound
    have := Nat.mul_le_mul_left g bound
    have := Nat.mul_le_mul_left g cpos
    change b < m at small
    omega
  by_contra! no
  have mul : m ∣ b*s := by
    apply (Nat.factorization_le_iff_dvd mp.ne' (Nat.mul_ne_zero hb.ne' (by omega))).mp
    intro p
    rw [Nat.factorization_mul hb.ne' (by omega), Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases div : p ∣ m
      · have present := hp.factorization_pos_of_dvd hb.ne' (no p hp div)
        exact (cap p hp div).trans (by omega)
      · simp [Nat.factorization_eq_zero_of_not_dvd div]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have ds : d ∣ s := by
    apply dc.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left gp).mp
    simpa only [md, ←Nat.mul_assoc, bc] using mul
  have modd : Odd m := by
    have ev := dvd_pow_self 2 (by omega : s ≠ 0)
    have positive : 0 < 2^s := by positivity
    obtain ⟨j,hj⟩ := ev
    refine ⟨j-1, ?_⟩
    dsimp [m]; omega
  have dodd : Odd d := modd.of_dvd_nat (md ▸ dvd_mul_left _ _)
  have euler := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr dodd)
  have dm : d ∣ 2^(Nat.totient d)-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^Nat.totient d)).mp euler.symm
  apply primitive (Nat.totient d) (Nat.totient_pos.mpr (by omega))
    ((Nat.totient_lt d dlarge).trans_le (Nat.le_of_dvd (by omega) ds))
  obtain ⟨k,hk⟩ := dm
  change m ∣ b * (2^(Nat.totient d)-1)
  refine ⟨c*k, ?_⟩
  rw [hk, ←bc, ←md]; ring

/-- An ordinary (non-Wieferich) divisor of a binary Mersenne number has
multiplicity at most one more than its multiplicity in the span. -/
theorem ordinary_cap {s p : ℕ} (hs : 0 < s) (hp : p.Prime) (pd : p ∣ 2^s-1)
    (ordinary : ¬ p^2 ∣ 2^(p-1)-1) :
    (2^s-1).factorization p ≤ s.factorization p + 1 := by
  have large (k : ℕ) (h : 0 < k) : 1 < 2^k :=
    one_lt_pow₀ (by decide) h.ne'
  have p2 : p ≠ 2 := by
    rintro rfl
    have even := dvd_pow_self 2 hs.ne'
    have pos := large s hs
    omega
  let : Fact p.Prime := ⟨hp⟩
  have pe : 0 < p-1 := by have := hp.one_lt; omega
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr p2.symm
  have fer : 2^(p-1) ≡ 1 [MOD p] := by simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient cop
  have fd : p ∣ 2^(p-1)-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp fer.symm
  have nf : 2^(p-1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (large _ pe)
  have atMost : (2^(p-1)-1).factorization p ≤ 1 := by
    by_contra! h
    exact ordinary ((hp.pow_dvd_iff_le_factorization nf).mpr h)
  have nt : ¬ p ∣ 2 := fun z => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp z)
  have fexp := padicValNat.pow_sub_pow (p:=p) (hp.odd_of_ne_two p2)
    (large _ pe) fd (fun dv => nt (hp.dvd_of_dvd_pow dv)) hs.ne'
  simp only [one_pow] at fexp
  have es : 2^s ≡ 1 [MOD 2^s-1] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)
      |>.symm
  have e2 := es.pow (p-1)
  rw [one_pow, ←pow_mul, Nat.mul_comm s (p-1), pow_mul] at e2
  have lifted : 2^s-1 ∣ (2^(p-1))^s-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by positivity))).mp e2.symm
  have fn := (Nat.factorization_le_iff_dvd (Nat.sub_ne_zero_of_lt (large _ hs))
    (Nat.sub_ne_zero_of_lt (one_lt_pow₀ (large _ pe) hs.ne'))).mpr lifted p
  simp only [Nat.factorization_def _ hp] at fn atMost ⊢
  omega

theorem translation_or_wieferich {s b : ℕ} (hs : 1 < s) (hb : 0 < b)
    (small : b < 2^s-1) (primitive : Primitive s b) :
    (∃ p : ℕ, p.Prime ∧ p ∣ 2^s-1 ∧ ¬p ∣ b) ∨
      ∃ p : ℕ, p.Prime ∧ p ∣ 2^s-1 ∧ p^2 ∣ 2^(p-1)-1 := by
  by_cases found : ∃ p : ℕ, p.Prime ∧ p ∣ 2^s-1 ∧ p^2 ∣ 2^(p-1)-1
  · exact Or.inr found
  · push Not at found
    exact Or.inl (translation_prime hs hb small primitive
      (fun p hp pd => ordinary_cap (by omega) hp pd (found p hp pd)))

/-- A nonzero translation repeated at most p-1 times reaches zero from
any starting point in the field of residues modulo p. -/
theorem reaches_zero {p : ℕ} (prime : p.Prime) (c : ZMod p) (nc : c ≠ 0)
    (x : ℕ → ZMod p) (step : ∀ i, i+1 < p → x (i+1) = x i - c) :
    ∃ i < p, x i = 0 := by
  let : Fact p.Prime := ⟨prime⟩
  have atTime (i : ℕ) (hi : i < p) : x i = x 0 - i*c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step i (by omega), ih (by omega), Nat.cast_succ]; ring
  let y := x 0 / c
  have bound := ZMod.val_lt y
  refine ⟨y.val, bound, ?_⟩
  rw [atTime _ bound, ZMod.natCast_zmod_val]
  dsimp [y]; field_simp; ring

/-- Two disjoint blocks of p period boundaries cannot both be prime.
Each block contains a multiple of p, and the boundary values increase. -/
theorem bounded_repetitions {s b p N : ℕ} (prime : p.Prime)
    (mdiv : p ∣ 2^s-1) (nonzero : ¬p ∣ b)
    (x : ℕ → ℕ) (px : ∀ i < N, (x i).Prime)
    (inc : StrictMono x) (step : ∀ i, i+1 < N → x (i+1) + b = 2^s*x i) :
    N < 2*p := by
  by_contra! many
  let : Fact p.Prime := ⟨prime⟩
  have nc : (b : ZMod p) ≠ 0 := fun zero => nonzero ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  have modone : 2^s ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr mdiv).symm
  have one : (2 : ZMod p)^s = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr modone
  have twice (a : ℕ) (fits : a+p ≤ N) : ∃ j < p, x (a+j) = p := by
    obtain ⟨i,lt,zero⟩ := reaches_zero prime (b : ZMod p) nc (fun t => x (a+t)) (by
      intro i hi
      have e := congrArg (fun t : ℕ => (t : ZMod p)) (step (a+i) (by omega))
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one, one_mul] at e
      exact eq_sub_of_add_eq (by simpa only [Nat.add_assoc] using e))
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
    exact ⟨i,lt,((Nat.prime_dvd_prime_iff_eq prime (px (a+i) (by omega))).mp dv).symm⟩
  obtain ⟨i,ilt,vi⟩ := twice 0 (by omega)
  obtain ⟨j,jlt,vj⟩ := twice p (by omega)
  have order := inc (show 0+i < p+j by omega)
  omega

#print axioms translation_prime
#print axioms ordinary_cap
#print axioms translation_or_wieferich
#print axioms reaches_zero
#print axioms bounded_repetitions
end Erdos1052.PrimeChainPrimitivePeriod
