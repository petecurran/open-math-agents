import BinaryKnown
import Mathlib.NumberTheory.Multiplicity

/-! Classify all replacements of one prime-power component by two
coprime prime-power components of the same unitary abundancy. -/
namespace Erdos1052.PrimePowerSplit
open BinaryBlockExchange FriendlyBlocks

/-- The divisibility forced by a split permits only three base/jump pairs. -/
theorem base_jump {p a k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) (dv : p^k-1 ∣ p^a+1) :
    (p=2 ∧ (k=1 ∨ k=2)) ∨ (p=3 ∧ k=1) := by
  let M := p^k-1
  have pp : 0 < p := by omega
  have pos := Nat.pow_pos pp (n:=k)
  have base : p^k=M+1 := by dsimp [M]; omega
  have mb : p^k ≡ 1 [MOD M] := by rw [base]; simp [Nat.ModEq]
  have rem : p^a ≡ p^(a%k) [MOD M] := by
    calc p^a = p^(k*(a/k)+a%k) := by rw [Nat.div_add_mod]
         _ = (p^k)^(a/k)*p^(a%k) := by rw [pow_add,pow_mul]
         _ ≡ 1^(a/k)*p^(a%k) [MOD M] := (mb.pow _).mul_right _
         _ = _ := by simp
  have div : M ∣ p^(a%k)+1 :=
    Nat.modEq_zero_iff_dvd.mp ((rem.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have low := Nat.le_of_dvd (by positivity) div
  have power := Nat.pow_le_pow_right pp (show a%k≤k-1 by have := Nat.mod_lt a hk; omega)
  have form : p^k=p^(k-1)*p := by rw [←pow_succ]; congr 1; omega
  dsimp [M] at low
  have one : 1 ≤ p^(k-1) := Nat.one_le_pow _ _ pp
  have bound : p ≤ 3 := by nlinarith only [base,low,power,form,pos,one,Nat.mul_le_mul_right (p-1) one,Nat.sub_add_cancel (show 1≤p by omega),congrArg (p^(k-1)*·) (Nat.sub_add_cancel (show 1≤p by omega))]
  rcases (show p=2 ∨ p=3 by omega) with rfl|rfl
  · have lim := drop_le_two dv
    exact Or.inl ⟨rfl,by omega⟩
  · refine Or.inr ⟨rfl,?_⟩
    by_contra ne
    have big : 3 ≤ (3:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤k-1)
    omega

def EqualGain (x y z : ℕ) : Prop := (x+1)*y*z=x*(y+1)*(z+1)

theorem equal_gain_iff {x y z : ℕ} : EqualGain x y z ↔ y*z=x*(y+z+1) := by
  unfold EqualGain
  constructor <;> intro h <;> nlinarith only [h]

theorem split_grows {x y z : ℕ} (hx : 0 < x) (eq : EqualGain x y z) : x<y ∧ x<z := by
  have form := equal_gain_iff.mp eq
  constructor
  · by_contra! bad
    have b := Nat.mul_le_mul_right z bad
    nlinarith only [b,form,hx,Nat.zero_le (x*y)]
  · by_contra! bad
    have b := Nat.mul_le_mul_left y bad
    nlinarith only [b,form,hx,Nat.zero_le (x*z)]

theorem seed_iff {p t k z : ℕ} (hp : 0 < p) :
    EqualGain (p^t) (p^(t+k)) z ↔ p^(t+k)+1=(p^k-1)*z := by
  have pp := Nat.pow_pos hp (n:=t)
  have pos := Nat.pow_pos hp (n:=k)
  have sub := Nat.sub_add_cancel (show 1≤p^k by omega)
  have mult := congrArg (·*z) sub
  rw [equal_gain_iff,pow_add]
  constructor
  · intro h
    have h1 : p^k*z=p^t*p^k+z+1 := Nat.eq_of_mul_eq_mul_left pp (by simpa [Nat.mul_assoc] using h)
    nlinarith only [mult,h1]
  · intro h
    have h1 : p^k*z=p^t*p^k+z+1 := by nlinarith only [h,mult]
    rw [Nat.mul_assoc,h1]

theorem shape {p s q t i j : ℕ} (hp : p.Prime) (hs : s.Prime) (hq : q.Prime)
    (ht : 0 < t) (eq : EqualGain (p^t) (s^i) (q^j)) :
    (∃ k, 0<k ∧ s=p ∧ i=t+k ∧ p^i+1=(p^k-1)*q^j) ∨
    (∃ k, 0<k ∧ q=p ∧ j=t+k ∧ p^j+1=(p^k-1)*s^i) := by
  have form := equal_gain_iff.mp eq
  have hpos := hp.pos
  have grows := split_grows (by positivity) eq
  have divides : p∣s^i*q^j := form ▸ (dvd_pow_self p ht.ne').trans (dvd_mul_right _ _)
  rcases hp.dvd_mul.mp divides with h|h
  · have qeq := (Nat.prime_dvd_prime_iff_eq hp hs).mp (hp.dvd_of_dvd_pow h)
    subst s
    have hi : t < i := by by_contra! bad; exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right hpos bad)) grows.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    exact Or.inl ⟨k,by omega,rfl,rfl,(seed_iff hpos).mp eq⟩
  · have qeq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
    subst q
    have hi : t < j := by by_contra! bad; exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right hpos bad)) grows.2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    have swapped := equal_gain_iff.mpr (show p^(t+k)*s^i=p^t*(p^(t+k)+s^i+1) by
      simpa only [Nat.mul_comm (p^(t+k)) (s^i),Nat.add_comm (p^(t+k)) (s^i)] using form)
    exact Or.inr ⟨k,by omega,rfl,rfl,(seed_iff hpos).mp swapped⟩

theorem ternary_landing {a q j : ℕ} (ha : 2 ≤ a) (hq : q.Prime)
    (seed : 3^a+1=2*q^j) : q ≠ 2 ∧ Even a ∧ q%3=2 ∧ Odd j := by
  have m8 : 3^a %8=1 ∨ 3^a %8=3 := by
    have sq : (3:ℕ)^2 ≡ 1 [MOD 8] := by decide
    rcases Nat.even_or_odd a with ⟨u,h⟩|⟨u,h⟩
    · left; rw [h,←two_mul,pow_mul]; simpa [Nat.ModEq] using sq.pow u
    · right; rw [h,pow_succ,pow_mul]; simpa [Nat.ModEq] using (sq.pow u).mul_right 3
  have big : 9 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0<3) ha
  have q2 : q ≠ 2 := by
    rintro rfl
    by_cases h : 2≤j
    · have d : 4 ∣ 2^j := pow_dvd_pow 2 h
      omega
    · have low : 2^j ≤ 2 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤1)
      omega
  have oddq := hq.odd_of_ne_two q2
  have ev : Even a := by
    rcases Nat.even_or_odd a with ev|⟨u,h⟩
    · exact ev
    · have c : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
      have cur : 3^a %4=3 := by
        rw [h,pow_succ,pow_mul]; simpa [Nat.ModEq] using (c.pow u).mul_right 3
      have m := Nat.odd_iff.mp (oddq.pow (n:=j))
      omega
  have div : 3 ∣ 3^a := dvd_pow_self _ (by omega)
  have r : q^j%3=2 := by omega
  have qmod : q%3=2 := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with z|z|z
    · by_cases hj : j=0
      · simp [hj] at r
      · have d := (Nat.dvd_of_mod_eq_zero z).trans (dvd_pow_self q hj); omega
    · have c : q ≡ 1 [MOD 3] := z
      have e : q^j %3=1 := by simpa [Nat.ModEq] using c.pow j
      omega
    · exact z
  have jo : Odd j := by
    rcases Nat.even_or_odd j with ⟨v,h⟩|o
    · have c : q ≡ 2 [MOD 3] := qmod
      have c2 : q^2 ≡ 1 [MOD 3] := (c.pow 2).trans (by decide)
      have z : q^j %3=1 := by
        rw [h,←two_mul,pow_mul]; simpa [Nat.ModEq] using c2.pow v
      omega
    · exact o
  exact ⟨q2,ev,qmod,jo⟩

#print axioms base_jump
#print axioms shape
end Erdos1052.PrimePowerSplit
