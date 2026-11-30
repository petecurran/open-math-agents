import PrimePowerSplit

/-! Dyadic ternary landing exponents and preservation under exact splits. -/
namespace Erdos1052.PrimePowerSplit
open FriendlyBlocks

private theorem exponential_lower {x d : ℕ} (hx : 3≤x) (hd : 2≤d) : (x+1)*d < x^d+1 := by
  induction d, hd using Nat.le_induction with
  | base => rw [pow_two]; nlinarith only [hx,Nat.zero_le ((x-3)*x),Nat.sub_add_cancel (show 3≤x from hx),congrArg (·*x) (Nat.sub_add_cancel hx)]
  | succ d h ih =>
    rw [pow_succ]
    have exp : x ≤ x^d := by simpa using Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1≤d)
    have step : x^d*2 ≤ x^d*(x-1) := Nat.mul_le_mul_left _ (by omega)
    have sub := congrArg (x^d*·) (Nat.sub_add_cancel (show 1≤x by omega))
    nlinarith only [ih,exp,step,sub,hx]

/-- A base-three split adds an odd prime power only at an exponent that is a power of two. -/
theorem ternary_power_two {a q j : ℕ} (ha : 2≤a) (hq : q.Prime)
    (seed : 3^a+1=2*q^j) : ∃ b, a=2^b := by
  obtain ⟨k,d,odd,adef⟩ := Nat.exists_eq_two_pow_mul_odd (show a≠0 by omega)
  obtain ⟨q2,_,_,_⟩ := ternary_landing ha hq seed
  letI : Fact q.Prime := ⟨hq⟩
  let x := (3:ℕ)^(2^k)
  have xp : 3 ≤ x := Nat.pow_le_pow_right (by decide : 0<3) (Nat.one_le_pow k 2 (by decide))
  have xd : x^d+1=2*q^j := by simpa only [x,adef,pow_mul] using seed
  have adddiv : x+1 ∣ x^d+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  have ox : Odd x := (by decide : Odd 3).pow
  obtain ⟨v,hv⟩ := ox
  have xform : x+1=2*(v+1) := by omega
  rw [xform,xd] at adddiv
  obtain ⟨s,_,hvq⟩ := (Nat.dvd_prime_pow hq).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) adddiv)
  have hxform : x+1=2*q^s := by rw [xform,hvq]
  have sn : s≠0 := by rintro rfl; simp at hxform; omega
  have qdiv : q∣x+1 := hxform ▸ (dvd_pow_self q sn).trans (dvd_mul_left _ _)
  have qnod : ¬q∣x := by
    intro bad
    have one : q ∣ 1 := (Nat.dvd_add_right bad).mp qdiv
    exact hq.not_dvd_one one
  have hval : padicValNat q (x^d+1) = padicValNat q (x+1)+padicValNat q d := by
    simpa only [one_pow] using padicValNat.pow_add_pow (hq.odd_of_ne_two q2) qdiv qnod odd
  have qdoesnt : ¬q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have val (e : ℕ) : padicValNat q (2*q^e)=e := by
    have pos := hq.pos
    rw [padicValNat.mul (by decide) (by positivity),padicValNat.eq_zero_of_not_dvd qdoesnt,
      padicValNat.prime_pow,Nat.zero_add]
  rw [xd,hxform,val,val] at hval
  have dpos : 0 < d := by obtain ⟨m,hm⟩ := odd; omega
  have divisor : q^(padicValNat q d) ≤ d := Nat.le_of_dvd dpos pow_padicValNat_dvd
  have upper : x^d+1 ≤ (x+1)*d := by
    calc x^d+1 = 2*q^j := xd
         _ = (x+1)*q^(padicValNat q d) := by rw [hval,pow_add,hxform]; ring
         _ ≤ _ := Nat.mul_le_mul_left _ divisor
  have d1 : d=1 := by by_contra ne; exact (Nat.not_lt_of_ge upper) (exponential_lower xp (by omega))
  exact ⟨k,by simpa [d1] using adef⟩

private theorem U_power {p i : ℕ} (hp : p.Prime) (hi : 0 < i) : U (p^i) = 1+p^i := by
  simp [U, Nat.primeFactors_pow p hi.ne', hp.primeFactors, hp.factorization_pow]

theorem preserve {p t k q j m : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (ht : 0 < t) (hj : 0 < j) (pm : p.Coprime m) (qm : q.Coprime m)
    (seed : p^(t+k)+1=(p^k-1)*q^j) :
    IsUnitaryPerfect (p^(t+k)*q^j*m) ↔ IsUnitaryPerfect (p^t*m) := by
  have pos := hp.pos
  have qpos := hq.pos
  have cop := ((Nat.coprime_primes hp hq).mpr distinct).pow_left (t+k) |>.pow_right j
  apply exchange (by positivity) (by positivity) ((pm.pow_left _).mul_left (qm.pow_left _)) (pm.pow_left _)
  rw [U_mul (by positivity) (by positivity) cop,U_power hp (by omega), U_power hq hj,U_power hp ht]
  have h := (seed_iff pos).mpr seed
  unfold EqualGain at h
  calc (1+p^(t+k))*(1+q^j)*p^t = p^t*(p^(t+k)+1)*(q^j+1) := by ring
       _ = (p^t+1)*p^(t+k)*q^j := h.symm
       _ = _ := by ring

#print axioms ternary_landing
#print axioms ternary_power_two
#print axioms preserve
end Erdos1052.PrimePowerSplit
