import OddMultiSplit

/-! A jump of two in the binary exponent with at most two new prime-power
components cannot land on a multiple of fifteen. -/
namespace Erdos1052.PrimePowerSplit

private def six (v : ℕ) := v^2+v+1
private def ten (v : ℕ) := v^4+3*v^3+4*v^2+2*v+1
private def thirty (v : ℕ) := v^8+9*v^7+35*v^6+76*v^5+99*v^4+76*v^3+30*v^2+4*v+1

private theorem distinct_sources {v : ℕ} (hv : 1≤v) (h3 : ¬3∣(v+1)^15+1) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      p∣(v+1)^15+1 ∧ q∣(v+1)^15+1 ∧ r∣(v+1)^15+1 := by
  have identity : (v+1)^15+1=((v+2)*six v)*(ten v*thirty v) := by
    unfold six ten thirty; ring
  have divA : v+2 ∣ (v+1)^15+1 := identity ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have divB : six v ∣ (v+1)^15+1 := identity ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have divC : thirty v ∣ (v+1)^15+1 := identity ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show v+2≠1 by omega)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show six v≠1 by unfold six; omega)
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd (show thirty v≠1 by unfold thirty; omega)
  refine ⟨p,q,r,hp,hq,hr,?_,?_,?_,dp.trans divA,dq.trans divB,dr.trans divC⟩
  · rintro rfl
    have id : six v+(v+2)=(v+2)*v+3 := by unfold six; ring
    have dz := dvd_add dq dp
    rw [id] at dz
    have d3 : p∣3 := (Nat.dvd_add_right (dp.trans (dvd_mul_right _ _))).mp dz
    have pe := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp d3
    exact h3 (pe ▸ dp.trans divA)
  · rintro rfl
    let c := v^7+7*v^6+21*v^5+34*v^4+31*v^3+14*v^2+2*v
    have id : thirty v=(v+2)*c+1 := by unfold thirty c; ring
    rw [id] at dr
    exact hp.not_dvd_one ((Nat.dvd_add_right (dp.trans (dvd_mul_right _ _))).mp dr)
  · rintro rfl
    let c := v^6+8*v^5+26*v^4+42*v^3+31*v^2+3*v
    have id : thirty v+4*six v=six v*c+5*(v+1) := by unfold thirty six c; ring
    have dz := dvd_add dr (dq.trans (dvd_mul_left _ 4))
    rw [id] at dz
    have z := (Nat.dvd_add_right (dq.trans (dvd_mul_right _ _))).mp dz
    rcases hq.dvd_mul.mp z with five|linear
    · have qe := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp five
      rw [qe] at dq
      have dz := Nat.mod_eq_zero_of_dvd dq
      unfold six at dz
      rw [Nat.add_mod,Nat.add_mod (v^2) v,Nat.pow_mod] at dz
      have bound : v%5 ≤ 4 := by omega
      interval_cases val : v%5 <;> simp [val] at dz
    · have id : six v=v*(v+1)+1 := by unfold six; ring
      rw [id] at dq
      exact hq.not_dvd_one ((Nat.dvd_add_right (linear.trans (dvd_mul_left _ _))).mp dq)

private theorem no_three {F p q r z w i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hz : z.Prime) (hw : w.Prime) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (dp : p∣F) (dq : q∣F) (dr : r∣F) : ¬ F∣z^i*w^j := by
  intro dd
  have either {s : ℕ} (hs : s.Prime) (d : s∣F) : s=z ∨ s=w := by
    rcases hs.dvd_mul.mp (d.trans dd) with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hs hz).mp (hs.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hs hw).mp (hs.dvd_of_dvd_pow h))
  have := either hp dp; have := either hq dq; have := either hr dr; omega

set_option maxRecDepth 4096 in
theorem multiple_fifteen_obstruction {a z w i j : ℕ} (ha : 0 < a) (mul : 15∣a)
    (hz : z.Prime) (hw : w.Prime) : ¬ (2^a+1)∣3*(z^i*w^j) := by
  intro divides
  obtain ⟨u,hu⟩ := mul
  rcases Nat.even_or_odd u with ev|od
  · let x := (2:ℕ)^u
    have up : 0 < u := by omega
    have xp : 2≤x := Nat.pow_le_pow_right (by decide : 0<2) up
    have rewrite : 2^a+1=(x-1+1)^15+1 := by
      rw [Nat.sub_add_cancel (by omega : 1≤x),hu,Nat.mul_comm 15 u,pow_mul]
    have no3 : ¬3∣2^a+1 := by
      obtain ⟨b,eq⟩ := ev
      have ae : a=2*(15*b) := by omega
      have c : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
      have e : 2^a%3=1 := by rw [ae,pow_mul]; simpa [Nat.ModEq] using c.pow (15*b)
      omega
    rw [rewrite] at divides no3
    obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,dp,dq,dr⟩ :=
      distinct_sources (show 1≤x-1 by omega) no3
    have cop : Nat.Coprime ((x-1+1)^15+1) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr no3).symm
    exact no_three hp hq hr hz hw pq pr qr dp dq dr (cop.dvd_of_dvd_mul_left divides)
  · have d : 2^15+1∣2^a+1 := by
      rw [hu,pow_mul]
      simpa only [one_pow] using od.nat_add_dvd_pow_add_pow ((2:ℕ)^15) 1
    have num : 3*(3*11*331) ∣ 3*(z^i*w^j) := d.trans divides
    have small := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) num
    exact no_three (F:=3*11*331) (p:=3) (q:=11) (r:=331) (by decide) (by decide) (by decide) hz hw
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) small

#print axioms multiple_fifteen_obstruction
end Erdos1052.PrimePowerSplit
