import FriendlyBlocks

/-! Exchanges that change the exponent of two by adding one odd prime-power
component. The case of a threefold prime binary seed also appears in the
event's seven-charge prime_shift lemma. -/
namespace Erdos1052.BinaryBlockExchange
open FriendlyBlocks

private theorem pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    U (p^k) = 1+p^k := by
  simp [U, Nat.primeFactors_pow p hk, hp.primeFactors, hp.factorization_pow]

theorem binary_exchange {t k p j m : ℕ} (ht : 0<t) (hj : 0<j) (hp : p.Prime)
    (hodd : p ≠ 2) (hm : (2:ℕ).Coprime m) (hpm : p.Coprime m)
    (seed : 2^(t+k)+1=(2^k-1)*p^j) :
    IsUnitaryPerfect ((2^(t+k)*p^j)*m) ↔ IsUnitaryPerfect (2^t*m) := by
  have ppPos := hp.pos
  have tp := (Nat.coprime_primes Nat.prime_two hp).mpr hodd.symm
  have together := (tp.pow_left (t+k)).pow_right j
  apply exchange (by positivity) (by positivity) ((hm.pow_left (t+k)).mul_left (hpm.pow_left j))
    (hm.pow_left t)
  rw [U_mul (by positivity) (by positivity) together, pp Nat.prime_two (by omega),
    pp hp hj.ne', pp Nat.prime_two ht.ne']
  have pos : 0 < (2:ℕ)^k := by positivity
  have plus : 2^k-1+1=2^k := by omega
  have eqleft : 1+2^(t+k)=(2^k-1)*p^j := by omega
  rw [eqleft,pow_add] at ⊢
  have hs : (2^k-1)*(1+p^j)=(1+2^t)*2^k := by
    rw [mul_add,mul_one,←seed,pow_add]
    nlinarith only [plus]
  calc
    _ = ((2^k-1)*(1+p^j))*(2^t*p^j) := by ring
    _ = _ := by rw [hs]; ring

/-- For k ≥ 3, minus one never occurs among the powers of two modulo 2^k−1. -/
theorem drop_le_two {a k : ℕ} (hd : (2^k-1) ∣ 2^a+1) : k ≤ 2 := by
  by_contra! big
  let M := 2^k-1
  have pos : 0 < (2:ℕ)^k := by positivity
  have base : (2:ℕ)^k=M+1 := by dsimp [M]; omega
  have modbase : (2:ℕ)^k ≡ 1 [MOD M] := by
    rw [base]; simp [Nat.ModEq]
  have shifted : (2:ℕ)^a ≡ 2^(a%k) [MOD M] := by
    calc 2^a = 2^(k*(a/k)+a%k) := by rw [Nat.div_add_mod]
         _ = (2^k)^(a/k) * 2^(a%k) := by rw [pow_add,pow_mul]
         _ ≡ 1^(a/k) * 2^(a%k) [MOD M] := (modbase.pow _).mul_right _
         _ = 2^(a%k) := by simp
  have zero : M ∣ 2^(a%k)+1 :=
    (Nat.modEq_zero_iff_dvd.mp (((shifted.add_right 1).symm).trans (Nat.modEq_zero_iff_dvd.mpr hd)))
  have lt : a%k ≤ k-1 := by have := Nat.mod_lt a (by omega : 0<k); omega
  have half := Nat.pow_le_pow_right (by decide : 0 < 2) lt
  have four : 4 ≤ (2:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k-1)
  have twice : (2:ℕ)^k=2^(k-1)*2 := by rw [←pow_succ]; congr 1; omega
  have lower := Nat.le_of_dvd (by positivity) zero
  dsimp [M] at lower
  omega

#print axioms binary_exchange
#print axioms drop_le_two
end Erdos1052.BinaryBlockExchange
