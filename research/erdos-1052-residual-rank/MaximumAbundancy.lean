import OMAReductions.R_Erdos1052_erdos_1052_R4

/-! When the upper bound for unitary abundancy on a specified prime set
is attained, every allowable base occurs at its smallest permitted power. -/
namespace Erdos1052.MaximumAbundancy
open Finset

private def ratio (x : ℕ) : ℚ := 1+1/(x:ℚ)

theorem saturated {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (P : Finset ℕ) (v : ℕ → ℕ) (pos : ∀ p∈P, 0<v p)
    (sub : n.primeFactors ⊆ P)
    (minimum : ∀ p∈n.primeFactors, v p ≤ p^n.factorization p)
    (top : ∏ p∈P,(1+1/(v p:ℚ)) ≤ 2) :
    n=∏ p∈P,v p ∧ ∏ p∈P,(1+1/(v p:ℚ))=2 := by
  classical
  let T := n.primeFactors
  let c := fun p => p^n.factorization p
  let f := fun p => if p∈T then ratio (c p) else 1
  let g := fun p => ratio (v p)
  have exactProd : (∏ p∈T,ratio (c p))=2 := by
    have bal := (OMA.R_Erdos1052_erdos_1052_R4.mem_good up (le_refl _)).1.2.2
    rw [prod_image (OMA.R_Erdos1052_erdos_1052_R4.injOn_ppow n)] at bal
    exact bal
  have actual : (∏ p∈P,f p)=2 := calc
    _ = ∏ p∈T,f p := (prod_subset (show T ⊆ P from sub) (fun p _ h => by simp [f,h])).symm
    _ = ∏ p∈T,ratio (c p) := prod_congr rfl (fun p hp => by simp [f,hp])
    _ = 2 := exactProd
  have positive (p : ℕ) : 0 < f p := by
    dsimp [f,ratio]
    split_ifs <;> positivity
  have gt (p : ℕ) (hp : p∈P) : 1 < g p := by
    have vp : (0:ℚ)<v p := by exact_mod_cast pos p hp
    dsimp [g,ratio]
    linarith [one_div_pos.mpr vp]
  have smaller (p : ℕ) (hp : p∈P) : f p ≤ g p := by
    by_cases mem : p∈T
    · have vp : (0:ℚ)<v p := by exact_mod_cast pos p hp
      have bound : (v p : ℚ) ≤ c p := by exact_mod_cast minimum p mem
      simpa [f,mem,g,ratio] using add_le_add_right (one_div_le_one_div_of_le vp bound) 1
    · simpa [f,mem] using (gt p hp).le
  have same (p : ℕ) (hp : p∈P) : f p=g p := by
    by_contra different
    have strict := prod_lt_prod (fun q _ => positive q) smaller ⟨p,hp,lt_of_le_of_ne (smaller p hp) different⟩
    rw [actual] at strict
    exact (not_lt_of_ge top) strict
  have full : T=P := subset_antisymm sub (by
    intro p hp
    by_contra miss
    have eq := same p hp
    simp only [f,if_neg miss] at eq
    exact (ne_of_lt (gt p hp)) eq)
  constructor
  · calc
      n = ∏ p∈T,c p := (OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq up.2.ne').symm
      _ = ∏ p∈P,v p := by
        apply prod_congr full
        intro p hp
        have mem : p∈T := by rwa [full]
        have eq := same p hp
        simp only [f,if_pos mem,g,ratio,add_right_inj,one_div,inv_inj] at eq
        exact_mod_cast eq
  · change (∏ p∈P,g p)=2
    exact (prod_congr rfl same).symm.trans actual

def allowed (a : ℕ) := insert 2 (2^(2*a)-1:ℕ).primeFactors
def leastPower (a p : ℕ) := if p=2 then 2^a else p

theorem for_period {n a : ℕ} (up : Erdos1052.IsUnitaryPerfect n) (aPos : 0<a)
    (exp : n.factorization 2=a) (period : ∀ p ∈ n.primeFactors.erase 2, p∣2^(2*a)-1)
    (cap : (∏ p∈allowed a,(1+1/(leastPower a p:ℚ))) ≤ 2) :
    n=∏ p∈allowed a,leastPower a p ∧ (∏ p∈allowed a,(1+1/(leastPower a p:ℚ)))=2 := by
  classical
  have pos : 0<2^(2*a)-1 := by have := Nat.one_lt_two_pow (show 2*a≠0 by omega); omega
  apply saturated up _ _ ?_ ?_ ?_ cap
  · intro p hp
    rcases mem_insert.mp hp with rfl|mem
    · simp [leastPower]
    · have pp := Nat.prime_of_mem_primeFactors mem
      by_cases two : p=2 <;> simp [leastPower,two,pp.pos]
  · intro p hp
    by_cases eq : p=2
    · exact mem_insert.mpr (Or.inl eq)
    · exact mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        period p (mem_erase.mpr ⟨eq,hp⟩),pos.ne'⟩))
  · intro p hp
    by_cases eq : p=2
    · simp [leastPower,eq,exp]
    · have epos : n.factorization p ≠ 0 := by
        apply Finsupp.mem_support_iff.mp
        rwa [Nat.support_factorization]
      have dv : p ∣ p^(n.factorization p) := dvd_pow_self _ epos
      simpa [leastPower,eq] using Nat.le_of_dvd (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) dv

#print axioms for_period
end Erdos1052.MaximumAbundancy
