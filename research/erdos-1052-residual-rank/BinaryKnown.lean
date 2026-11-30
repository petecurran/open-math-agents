import BinaryPrimitive

/-! Every expansion starting at one of the five known unitary perfect numbers
lands back in the known list. Thus any further solution forces a further
solution that admits no contraction. -/
namespace Erdos1052.BinaryBlockExchange

def known : Finset ℕ := {6,60,90,87360,146361946186458562560000}

theorem known_successor {x y : ℕ} (hx : x ∈ known) (e : Expansion x y) : x=6 ∧ y=60 := by
  have last6 : (87360:ℕ).factorization 2=6 := binary_valuation (t:=6) (m:=1365) (by decide) (by decide)
  have last18 : (146361946186458562560000:ℕ).factorization 2=18 :=
    binary_valuation (t:=18) (m:=558326515909036875) (by decide) (by decide)
  have rank := (expansion_properties e).2.1
  obtain ⟨t,k,p,j,m,ht,hk,hp,_,hj,hm,ho,hcop,seed,xform,yform⟩ := e.data
  have val : x.factorization 2 = t := xform ▸ binary_valuation hm ho
  have small := drop_le_two (a:=t+k) (k:=k) ⟨p^j,seed⟩
  have cop := hcop.pow_left j
  have cases : x=6 ∨ x=60 ∨ x=90 ∨ x=87360 ∨ x=146361946186458562560000 := by
    simpa only [known, Finset.mem_insert, Finset.mem_singleton] using hx
  have trySmall {s M : ℕ} (v : t = s) (cof : m = M) :
      2^(s+k)+1=(2^k-1)*p^j ∧ y=(2^(s+k)*p^j)*M ∧ (p^j).Coprime M := by
    subst s M; exact ⟨seed,yform,cop⟩
  rcases cases with h|h|h|h|h
  · have vx : (6:ℕ).factorization 2=1 := binary_valuation (t:=1) (m:=3) (by decide) (by decide)
    have t1 : t=1 := by rw [h,vx] at val; omega
    have m3 : m=3 := by rw [h,t1] at xform; omega
    obtain ⟨s,Y,c⟩ := trySmall t1 m3
    refine ⟨h,?_⟩
    rcases (show k=1 ∨ k=2 by omega) with z|z <;> rw [z] at s Y <;> norm_num at s Y
    · omega
    · have eq : p^j=3 := by omega
      rw [eq] at c; exact False.elim (by revert c; decide)
  · have vx : (60:ℕ).factorization 2=2 := binary_valuation (t:=2) (m:=15) (by decide) (by decide)
    have t2 : t=2 := by rw [h,vx] at val; omega
    have m15 : m=15 := by rw [h,t2] at xform; omega
    obtain ⟨s,_,c⟩ := trySmall t2 m15
    rcases (show k=1 ∨ k=2 by omega) with z|z <;> rw [z] at s <;> norm_num at s
    · have eq : p^j=9 := by omega
      rw [eq] at c; exact False.elim (by revert c; decide)
    · omega
  · have vx : (90:ℕ).factorization 2=1 := binary_valuation (t:=1) (m:=45) (by decide) (by decide)
    have t1 : t=1 := by rw [h,vx] at val; omega
    have m45 : m=45 := by rw [h,t1] at xform; omega
    obtain ⟨s,_,c⟩ := trySmall t1 m45
    rcases (show k=1 ∨ k=2 by omega) with z|z <;> rw [z] at s <;> norm_num at s
    · have eq : p^j=5 := by omega
      rw [eq] at c; exact False.elim (by revert c; decide)
    · have eq : p^j=3 := by omega
      rw [eq] at c; exact False.elim (by revert c; decide)
  · rw [h,last6] at rank; exact False.elim (Nat.not_lt_zero _ rank)
  · rw [h,last18] at rank; exact False.elim (Nat.not_lt_zero _ rank)

theorem new_primitive_of_new {n : ℕ} (hn : IsUnitaryPerfect n) (fresh : n ∉ known) :
    ∃ m, IsUnitaryPerfect m ∧ m ∉ known ∧ primitive m := by
  let height (m : ℕ) := 7-level (m.factorization 2)
  have levelBound (m : ℕ) : level (m.factorization 2) ≤ 6 := by unfold level; split_ifs <;> omega
  suffices aux : ∀ h m, height m=h → IsUnitaryPerfect m → m ∉ known →
      ∃ q, IsUnitaryPerfect q ∧ q ∉ known ∧ primitive q from aux _ n rfl hn fresh
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro m eq perf new
    by_cases root : primitive m
    · exact ⟨m,perf,new,root⟩
    obtain ⟨q,e⟩ := Classical.not_not.mp root
    obtain ⟨same,rank,_⟩ := expansion_properties e
    have small : height q < h := by have := levelBound q; dsimp [height] at eq ⊢; omega
    apply ih _ small q rfl (same.mp perf)
    intro old
    have next := (known_successor old e).2
    exact new (next ▸ (by decide : 60 ∈ known))

#print axioms known_successor
#print axioms new_primitive_of_new
end Erdos1052.BinaryBlockExchange
