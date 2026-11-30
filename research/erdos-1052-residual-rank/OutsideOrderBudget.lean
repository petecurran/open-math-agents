import OrderBinaryBudget
import OMAReductions.R_Erdos1052_erdos_1052_R4

/-! Lower bounds for multiplicative orders away from the prime factors of
the binary seed of a unitary perfect number. The seed valuation lemmas,
quotient identity and their proofs are due to @OortCloudd (Apache 2.0).
https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.H1.R2.H2.R3.lean#L2420 -/
namespace Erdos1052.OutsideOrderBudget
open Finset

private abbrev seedQuotient (n : ℕ) := n/(2^n.factorization 2*(2^n.factorization 2+1))
private abbrev oddBases (n : ℕ) := n.primeFactors.erase 2
private abbrev component (n p : ℕ) := p^n.factorization p
private abbrev shifted (n p : ℕ) := component n p+1

private lemma quotient_data {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2) :
    let a := n.factorization 2
    let u := seedQuotient n
    n=2^a*(2^a+1)*u ∧ 0<u ∧ ¬2∣u ∧
      (∏p∈oddBases n,shifted n p)=2^(a+1)*u := by
  let a := n.factorization 2
  let u := seedQuotient n
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr ha,h.2.ne'⟩
  have bal : (∏p∈n.primeFactors,shifted n p)=2*n := by
    simpa only [shifted,component,add_comm] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  rw [←Finset.mul_prod_erase _ _ two] at bal
  change (2^a+1)*(∏p∈oddBases n,shifted n p)=2*n at bal
  have even : 2∣2^a := dvd_pow_self _ (by omega)
  have co : (2^a+1).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have sd : 2^a+1∣n := co.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right _ _)
  have both : 2^a*(2^a+1)∣n := (co.pow_right a).symm.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd ..) sd
  have form : n=2^a*(2^a+1)*u := (Nat.mul_div_cancel' both).symm
  have up : 0<u := by
    by_contra! z
    have zu : u=0 := by omega
    exact h.2.ne' (form.trans (by rw [zu,mul_zero]))
  have odd : ¬2∣u := by
    intro d
    have big : 2^(a+1)∣n := by
      rw [form,pow_succ]; exact Nat.mul_dvd_mul_left _ (d.trans (dvd_mul_left _ _)) |> fun z => by simpa [mul_assoc] using z
    have j := (Nat.prime_two.pow_dvd_iff_le_factorization h.2.ne').mp big
    change a+1 ≤ a at j; omega
  refine ⟨form,up,odd,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2^a))
  calc
    _ = 2*n := bal
    _ = 2*(2^a*(2^a+1)*u) := congrArg (2*·) form
    _ = (2^a+1)*(2^(a+1)*u) := by rw [pow_succ]; ring

private lemma seed_not_seven {p a : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) : p%8≠7 := by
  intro residue
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨x,eq⟩ := (ZMod.exists_sq_eq_two_iff p2).mpr (Or.inr residue)
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have sq : (x^a)^2=(-1:ZMod p) := by
    rw [eq,mul_pow] at z
    linear_combination z
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one sq (by omega)

private lemma seed_weight_le_two {p a e : ℕ} (pp : p.Prime) (p2 : p≠2) (dv : p∣2^a+1) :
    (p^e+1).factorization 2 ≤ 2 := by
  apply (OrderBinaryBudget.shifted_weight_le (pp.odd_of_ne_two p2)).trans
  by_contra! high
  have d := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr
    (show 3 ≤ (p+1).factorization 2 by omega)
  have x := seed_not_seven pp p2 dv
  norm_num at d; omega

private lemma odd_weight_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 0<n.factorization 2) :
    (∑p∈oddBases n,(shifted n p).factorization 2)=n.factorization 2+1 := by
  obtain ⟨_,up,no2,eq⟩ := quotient_data h ha
  have weight := congrArg (fun m : ℕ => m.factorization 2) eq
  rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero (component n p)),Finsupp.finsetSum_apply,
    Nat.factorization_mul (pow_ne_zero _ (by decide)) up.ne',Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd no2,add_zero] at weight
  exact weight

/-- The entries of M can cover arbitrary divisors of the listed orders. -/
theorem cover_sum {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (aPos : 0<n.factorization 2)
    (M : Finset ℕ) (positive : ∀ m ∈ M, 0 < m)
    (cover : ∀ p ∈ n.primeFactors.erase 2, ¬p ∣ 2^n.factorization 2+1 →
      ∃ m ∈ M, orderOf (2 : ZMod p) ∣ m) :
    n.factorization 2 + 1 ≤ 2*(2^n.factorization 2+1:ℕ).primeFactors.card + ∑ m ∈ M, m := by
  classical
  let a := n.factorization 2
  let seed (p : ℕ) := p ∣ 2^a+1
  let I := (oddBases n).filter seed
  let J := (oddBases n).filter (fun p => ¬ seed p)
  let b (p : ℕ) := (shifted n p).factorization 2
  have split : (∑ p ∈ I, b p)+(∑ p ∈ J,b p)=a+1 :=
    (sum_filter_add_sum_filter_not (oddBases n) seed b).trans (odd_weight_identity up aPos)
  have data (p : ℕ) (hp : p ∈ oddBases n) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors mem,odd⟩
  have sub : I ⊆ (2^a+1:ℕ).primeFactors := by
    intro p hp
    obtain ⟨mem,div⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(data p mem).1,div,Nat.succ_ne_zero _⟩
  have left : ∑ p ∈ I, b p ≤ 2*(2^a+1:ℕ).primeFactors.card := calc
    _ ≤ ∑ _p ∈ I, 2 := sum_le_sum (fun p hp => by
      obtain ⟨mem,div⟩ := mem_filter.mp hp
      exact seed_weight_le_two (data p mem).1 (data p mem).2 div)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right 2 (card_le_card sub)
  let row (m : ℕ) := J.filter (fun p => orderOf (2 : ZMod p) ∣ m)
  have bound (m : ℕ) (hm : m∈M) : (∑ p ∈ row m, b p) ≤ m := by
    apply OrderBinaryBudget.orders_dividing m (positive m hm) _ (fun p => n.factorization p)
    intro p hp
    obtain ⟨pm,div⟩ := mem_filter.mp hp
    have ⟨pp,odd⟩ := data p (mem_filter.mp pm).1
    exact ⟨pp,odd,div⟩
  have right : ∑ p ∈ J, b p ≤ ∑ m ∈ M,m := calc
    _ ≤ ∑ p ∈ J, ∑ m ∈ M, if orderOf (2 : ZMod p) ∣ m then b p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pm,ns⟩ := mem_filter.mp hp
      obtain ⟨m,hm,div⟩ := cover p pm ns
      simpa only [if_pos div] using (single_le_sum (f:=fun m => if orderOf (2 : ZMod p) ∣ m then b p else 0)
        (fun _ _ => Nat.zero_le _) hm)
    _ = ∑ m ∈ M, ∑ p ∈ row m,b p := by
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      exact (sum_filter ..).symm
    _ ≤ _ := sum_le_sum bound
  exact split ▸ Nat.add_le_add left right

theorem seed_weight {p a e : ℕ} (pp : p.Prime) (odd : p≠2) (h : p∣2^a+1) :
    (p^e+1).factorization 2 ≤ 2 := seed_weight_le_two pp odd h

theorem total_weight {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (hp : 0<n.factorization 2) :
    (∑ p ∈ n.primeFactors.erase 2, (p^(n.factorization p)+1).factorization 2)=n.factorization 2+1 :=
  odd_weight_identity up hp

#print axioms cover_sum
end Erdos1052.OutsideOrderBudget
