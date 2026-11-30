import BinaryBlockExchange

/-! The binary exchanges obtained by adding one odd prime power have uniformly
bounded ascending chains. -/
namespace Erdos1052.BinaryBlockExchange

theorem power_three {a j : ℕ} (eq : 2^a+1=3^j) : a ≤ 3 := by
  by_contra! big
  have mod8 : (3^j : ℕ) % 8 = 1 := by
    rw [←eq,show a=3+(a-3) by omega,pow_add]
    omega
  have evenJ : Even j := by
    rcases Nat.even_or_odd j with he | ⟨r,hr⟩
    · exact he
    · have c : (3:ℕ)^2 ≡ 1 [MOD 8] := by decide
      have m : (3:ℕ)^j ≡ 3 [MOD 8] := by
        rw [hr,pow_succ,pow_mul]
        simpa using (c.pow r).mul_right 3
      change (3^j:ℕ)%8 = 3%8 at m
      omega
  obtain ⟨v,hv⟩ := evenJ
  let x := (3:ℕ)^v
  have xp : 1 ≤ x := Nat.one_le_pow _ _ (by decide)
  have square : 2^a+1=x*x := by simpa [x,hv,pow_add] using eq
  have fac : (x-1)*(x+1) = 2^a := by
    have h : x-1+1=x := by omega
    nlinarith only [square,congrArg (·*(x+1)) h]
  have small {u : ℕ} (du : u∣2^a) (h4 : ¬4∣u) : u ≤ 2 := by
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
    by_cases t : 2 ≤ i
    · exact False.elim (h4 (pow_dvd_pow 2 t))
    · interval_cases i <;> decide
  have low : x ≤ 3 := by
    by_cases h : 4∣x-1
    · have z : ¬4∣x+1 := by omega
      have b := small (fac ▸ dvd_mul_left (x+1) (x-1)) z
      omega
    · have b := small (fac ▸ dvd_mul_right (x-1) (x+1)) h
      omega
  have bnd := Nat.mul_le_mul low low
  have scale : 16 ≤ (2:ℕ)^a :=
    Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤a)
  omega

def level (a : ℕ) : ℕ :=
  if a ≤ 2 then 6-a else if a%2=0 then 0 else if a%3=0 then 3 else if a%3=2 then 2 else 1

theorem level_falls {t k p j : ℕ} (ht : 0<t) (hk : 0<k) (hp : p.Prime)
    (seed : 2^(t+k)+1=(2^k-1)*p^j) : level (t+k) < level t := by
  have bound := drop_le_two (a := t+k) (k := k) ⟨p^j,seed⟩
  have landingOne (h : k=1) (large : 4 ≤ t+k) : (t+k)%2=0 := by
    by_contra ne
    have od := Nat.odd_iff.mpr (show (t+k)%2=1 by omega)
    have divides : 3∣p^j := by
      have h3 : 3 ∣ (2:ℕ)^(t+k)+1 := by
        simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (2:ℕ) 1
      rw [seed] at h3
      simpa [h] using h3
    have three := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow divides)
    have small := power_three (a:=t+k) (j:=j) (by simpa [h,three] using seed)
    omega
  have landingTwo (h : k=2) (large : 4 ≤ t+k) : (t+k)%2=1 ∧ (t+k)%3≠0 := by
    have factor : 2^(t+k)+1=3*p^j := by simpa [h] using seed
    have od : (t+k)%2=1 := by
      by_contra ne
      obtain ⟨s,hs⟩ := Nat.even_iff.mpr (show (t+k)%2=0 by omega)
      have c : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
      have m : (2:ℕ)^(t+k) ≡ 1 [MOD 3] := by
        rw [hs,←two_mul,pow_mul]; simpa using c.pow s
      change (2^(t+k):ℕ)%3 = 1%3 at m
      omega
    refine ⟨od,?_⟩
    intro dv
    obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero dv
    have ou : Odd u := (Nat.odd_iff.mpr od).of_dvd_nat ⟨3,hu.trans (Nat.mul_comm _ _)⟩
    have nine : 9 ∣ (2:ℕ)^(t+k)+1 := by
      have h9 : (8:ℕ)+1 ∣ 8^u+1 := by
        simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow (8:ℕ) 1
      rw [hu,pow_mul,show (2:ℕ)^(3:ℕ)=8 by decide]
      exact h9
    rw [factor] at nine
    have d3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (show 3*3∣3*p^j from nine)
    have pe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow d3)
    have small := power_three (a:=t+k) (j:=j+1) (by rw [factor,←pe,pow_succ,mul_comm])
    omega
  rcases (show k=1 ∨ k=2 by omega) with h|h
  · by_cases large : 4 ≤ t+k
    · have := landingOne h large
      unfold level; split_ifs <;> omega
    · unfold level; split_ifs <;> omega
  · by_cases large : 4 ≤ t+k
    · obtain ⟨a,b⟩ := landingTwo h large
      unfold level; split_ifs <;> omega
    · unfold level; split_ifs <;> omega

#print axioms power_three
#print axioms level_falls
end Erdos1052.BinaryBlockExchange
