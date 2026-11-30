import BinarySplitBarrier

/-! An arbitrary binary split which increases the exponent by one or two
has uniformly bounded growth, even across a chain of such splits. -/
namespace Erdos1052.PrimePowerSplit
open BinaryBlockExchange FriendlyBlocks
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)

private theorem one_source {u : ℕ} (hu : u≠0) (cnt : u.primeFactors.card≤1) :
    ∃ p j, p.Prime ∧ u=p^j := by
  have eq := prod_primeFactors_pow_self hu
  by_cases empty : u.primeFactors=∅
  · exact ⟨2,0,Nat.prime_two,by simpa [empty] using eq.symm⟩
  obtain ⟨p,h⟩ := Finset.card_eq_one.mp (show u.primeFactors.card=1 by
    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty); omega)
  exact ⟨p,u.factorization p,Nat.prime_of_mem_primeFactors (h ▸ Finset.mem_singleton_self _),
    by simpa [h] using eq.symm⟩

private theorem two_sources {u : ℕ} (hu : u≠0) (cnt : u.primeFactors.card≤2) :
    ∃ p j q i, p.Prime ∧ q.Prime ∧ u=p^j*q^i := by
  by_cases low : u.primeFactors.card≤1
  · obtain ⟨p,j,hp,f⟩ := one_source hu low
    exact ⟨p,j,2,0,hp,Nat.prime_two,by simpa using f⟩
  obtain ⟨p,q,ne,h⟩ := Finset.card_eq_two.mp (by omega : u.primeFactors.card=2)
  have eq := prod_primeFactors_pow_self hu
  exact ⟨p,_,q,_,Nat.prime_of_mem_primeFactors (show p∈u.primeFactors by simp [h]),
    Nat.prime_of_mem_primeFactors (show q∈u.primeFactors by simp [h]),by simpa [h,ne] using eq.symm⟩

def JumpBalance (t k u : ℕ) := (2^(t+k)+1)*U u=2^k*((2^t+1)*u)

private theorem two_budget (u : ℕ) (ou : Odd u) : 2^u.primeFactors.card ∣ U u := by
  unfold U; rw [←Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p h
  have op := ou.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.add_comm,←even_iff_two_dvd]; exact op.pow.add_one

theorem jump_arithmetic {t k u : ℕ} (ht : 0 < t) (ou : Odd u) (bal : JumpBalance t k u) :
    u.primeFactors.card ≤ k ∧ 2^(t+k)+1∣(2^k-1)*u := by
  unfold JumpBalance at bal
  have seedOdd : Odd (2^t+1) := by
    rw [Nat.odd_iff]; have even := dvd_pow_self 2 ht.ne'; omega
  have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣(2^t+1)*u by
    have := Nat.odd_iff.mp (seedOdd.mul ou); omega)
  have card : 2^u.primeFactors.card∣2^k*((2^t+1)*u) := bal ▸
    (two_budget u ou).trans (dvd_mul_left _ _)
  have le := Nat.le_of_dvd (by positivity : 0 < 2^k) ((cop.pow_left _).dvd_of_dvd_mul_right card)
  have count : u.primeFactors.card ≤ k := by
    by_contra! gt; exact (Nat.not_lt_of_ge le) (Nat.pow_lt_pow_right (by decide) gt)
  have dz : 2^(t+k)+1∣2^k*((2^t+1)*u) := bal ▸ dvd_mul_right _ _
  have kp : 0 < (2:ℕ)^k := by positivity
  have add := Nat.sub_add_cancel (show 1≤2^k by omega)
  have id : 2^k*((2^t+1)*u)=(2^(t+k)+1)*u+(2^k-1)*u := by
    rw [pow_add]
    have h := congrArg (·*u) add
    nlinarith only [h]
  rw [id] at dz
  exact ⟨count,(Nat.dvd_add_right (dvd_mul_right _ _)).mp dz⟩

/-- Number of jumps of two available before the next multiple of fifteen. -/
def twos (t : ℕ) := 14-(8*t)%15

def reach (t : ℕ) := if t≤2 then 42 else t+2*twos t+(if t%2=1 then 29 else 0)

theorem reach_bounds (t : ℕ) : t ≤ reach t ∧ reach t ≤ t+57 := by
  unfold reach twos; split_ifs <;> omega

private theorem twos_step {t : ℕ} (clean : ¬15∣t+2) : twos (t+2)+1=twos t := by
  have reduced (a : ℕ) : (8*a)%15=(8*(a%15))%15 := by
    simpa using Nat.mul_mod 8 a 15
  have forbidden : t%15≠13 := by omega
  unfold twos
  rw [reduced (t+2),reduced t,Nat.add_mod t 2 15]
  have bound : t%15≤14 := by omega
  interval_cases z : t%15 <;> first | decide | omega

theorem reach_step {t k u : ℕ} (ht : 0 < t) (hk : 0 < k) (k2 : k≤2)
    (ou : Odd u) (bal : JumpBalance t k u) : reach (t+k)≤reach t := by
  have nz : u≠0 := by rintro rfl; simp at ou
  have ⟨count,dvd⟩ := jump_arithmetic ht ou bal
  by_cases early : t≤2
  · interval_cases t <;> interval_cases k <;> decide
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · obtain ⟨p,j,hp,form⟩ := one_source nz count
    have jpos : j≠0 := by
      rintro rfl
      have val : u=1 := by simpa using form
      have b : 2^(t+1)+1∣1 := by simpa [val] using dvd
      have one := Nat.le_of_dvd (by decide : 0<1) b
      have pos : 0 < (2:ℕ)^(t+1) := by positivity
      omega
    have pu : U u=1+p^j := by
      simp [form,U,Nat.primeFactors_pow p jpos,hp.primeFactors,hp.factorization_pow]
    have seed : 2^(t+1)+1=p^j := by
      unfold JumpBalance at bal
      rw [pu,form,pow_succ] at bal
      rw [pow_succ]; nlinarith only [bal]
    have falls := level_falls ht (by decide : 0<1) hp (j:=j) (by simpa using seed)
    have odd : t%2=1 := by
      by_contra ne
      have zero : level t=0 := by simp [level,early,show t%2=0 by omega]
      omega
    unfold reach twos; split_ifs <;> omega
  · obtain ⟨p,j,q,i,hp,hq,form⟩ := two_sources nz count
    have clean : ¬15∣t+2 := fun h =>
      multiple_fifteen_obstruction (by omega) h hp hq (i:=j) (j:=i) (by simpa [form] using dvd)
    have change := twos_step clean
    unfold reach; split_ifs <;> omega

#print axioms jump_arithmetic
#print axioms reach_step
end Erdos1052.PrimePowerSplit
