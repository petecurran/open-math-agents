import SieveRankLayers
import Mathlib.Data.Nat.ModEq

/-! Any infinite dyadic prime path avoiding 3 and 5 eventually uses
one single residue class of jump exponents modulo four. -/
namespace Erdos1052.PrimeChainPhase

private def rank (x : Fin 15) : ℕ :=
  if x=2 ∨ x=4 ∨ x=8 then 3 else if x=1 then 2 else if x=13 then 0 else 1

private def Good (x y : Fin 15) (h : Fin 4) : Prop :=
  x.val.Coprime 15 ∧ y.val.Coprime 15 ∧ (y.val+1)%15 = (2^h.val*x.val)%15
private instance (x y : Fin 15) (h : Fin 4) : Decidable (Good x y h) := by unfold Good; infer_instance

set_option maxRecDepth 16000 in
private theorem table : ∀ (x y : Fin 15) (h : Fin 4), Good x y h →
    rank y ≤ rank x ∧ (rank y = rank x →
      y=x ∧ ((x=1 ∧ h=1) ∨ (x=13 ∧ h=3))) := by decide

private theorem pow_four (h : ℕ) : 2^h ≡ 2^(h%4) [MOD 15] := by
  have term := (show 2^4 ≡ 1 [MOD 15] by decide).pow (h/4)
  rw [one_pow,←pow_mul] at term
  have both := (Nat.ModEq.refl (2^(h%4))).mul term
  simpa only [←pow_add, Nat.mod_add_div, mul_one] using both

theorem tail (x h : ℕ → ℕ) (unit : ∀ i, (x i).Coprime 15)
    (step : ∀ i, x (i+1)+1 ≡ 2^(h i)*x i [MOD 15]) :
    ∃ T, (∀ j, h (T+j)%4=1) ∨ (∀ j, h (T+j)%4=3) := by
  let v (i : ℕ) : Fin 15 := ⟨x i%15,Nat.mod_lt _ (by decide)⟩
  let k (i : ℕ) : Fin 4 := ⟨h i%4,Nat.mod_lt _ (by decide)⟩
  have cop (i : ℕ) : (v i).val.Coprime 15 := by
    change (x i%15).gcd 15=1
    rw [←Nat.gcd_rec]; exact (unit i).symm
  have good (i : ℕ) : Good (v i) (v (i+1)) (k i) := by
    refine ⟨cop _,cop _,?_⟩
    change (x (i+1)%15+1)%15 = (2^(h i%4)*(x i%15))%15
    rw [Nat.mod_add_mod,Nat.mul_mod_mod]
    exact (step i).trans ((pow_four _).mul_right _)
  have row (i : ℕ) := table _ _ _ (good i)
  obtain ⟨T,eq⟩ := SieveRankLayers.stable_tail v rank (fun i => (row i).1)
  have steady (j : ℕ) : v (T+j+1)=v (T+j) ∧
      ((v (T+j)=1 ∧ k (T+j)=1) ∨ (v (T+j)=13 ∧ k (T+j)=3)) :=
    (row (T+j)).2 ((eq (j+1)).trans (eq j).symm)
  have same (j : ℕ) : v (T+j)=v T := by
    induction j with
    | zero => rfl
    | succ j ih => exact (steady j).1.trans ih
  refine ⟨T,?_⟩
  rcases (steady 0).2 with a|a
  · left; intro j
    rcases (steady j).2 with b|b
    · exact congrArg Fin.val b.2
    · have bad : (1 : Fin 15)=13 := a.1.symm.trans ((same j).symm.trans b.1)
      exact False.elim ((by decide : (1 : Fin 15)≠13) bad)
  · right; intro j
    rcases (steady j).2 with b|b
    · have bad : (13 : Fin 15)=1 := a.1.symm.trans ((same j).symm.trans b.1)
      exact False.elim ((by decide : (13 : Fin 15)≠1) bad)
    · exact congrArg Fin.val b.2

#print axioms tail
end Erdos1052.PrimeChainPhase
