import TernarySplit

/-! Finiteness reduction for all equal-abundancy splits of one prime power
into two distinct prime powers, with a coprime unchanged cofactor. -/
namespace Erdos1052.PrimePowerSplit
open BinaryBlockExchange

def Split (x y : ℕ) : Prop :=
  ∃ p t s i q j m : ℕ, p.Prime ∧ s.Prime ∧ q.Prime ∧ s≠q ∧
    0 < t ∧ 0 < i ∧ 0 < j ∧ 0 < m ∧ p.Coprime m ∧ s.Coprime m ∧ q.Coprime m ∧
    EqualGain (p^t) (s^i) (q^j) ∧ x=p^t*m ∧ y=(s^i*q^j)*m

def Ternary (x y : ℕ) : Prop := ∃ t q j m : ℕ, 0 < t ∧ q.Prime ∧ q≠3 ∧
    0 < j ∧ 0 < m ∧ Nat.Coprime 3 m ∧ q.Coprime m ∧ 3^(t+1)+1=2*q^j ∧
    x=3^t*m ∧ y=(3^(t+1)*q^j)*m

private theorem orient {p t k q j m x y : ℕ} (hp : p.Prime) (hq : q.Prime) (dist : p≠q)
    (ht : 0 < t) (hk : 0 < k) (hj : 0 < j) (hm : 0 < m) (pm : p.Coprime m) (qm : q.Coprime m)
    (seed : p^(t+k)+1=(p^k-1)*q^j) (X : x=p^t*m) (Y : y=(p^(t+k)*q^j)*m) :
    Expansion x y ∨ Ternary x y := by
  rcases base_jump hp.two_le hk ⟨q^j,seed⟩ with ⟨rfl,_⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨t,k,q,j,m,ht,hk,hq,dist.symm,hj,hm,pm,qm,seed,X,Y⟩
  · exact Or.inr ⟨t,q,j,m,ht,hq,dist.symm,hj,hm,pm,qm,by simpa using seed,X,Y⟩

theorem split_iff {x y : ℕ} : Split x y ↔ Expansion x y ∨ Ternary x y := by
  constructor
  · rintro ⟨p,t,s,i,q,j,m,hp,hs,hq,dist,ht,hi,hj,hm,pm,sm,qm,eq,X,Y⟩
    rcases shape hp hs hq ht eq with ⟨k,hk,rfl,rfl,seed⟩|⟨k,hk,rfl,rfl,seed⟩
    · exact orient hp hq dist ht hk hj hm pm qm seed X Y
    · exact orient hp hs dist.symm ht hk hi hm pm sm seed X (by simpa [Nat.mul_comm (q^(t+k)) (s^i)] using Y)
  · rintro (e|e)
    · obtain ⟨t,k,q,j,m,ht,hk,hq,dist,hj,hm,pm,qm,seed,X,Y⟩ := e.data
      exact ⟨2,t,2,t+k,q,j,m,Nat.prime_two,Nat.prime_two,hq,dist.symm,ht,by omega,hj,hm,pm,pm,qm,
        (seed_iff (by decide)).mpr seed,X,Y⟩
    · obtain ⟨t,q,j,m,ht,hq,dist,hj,hm,pm,qm,seed,X,Y⟩ := e
      exact ⟨3,t,3,t+1,q,j,m,Nat.prime_three,Nat.prime_three,hq,dist.symm,ht,by omega,hj,hm,pm,pm,qm,
        (seed_iff (by decide)).mpr (by simpa using seed),X,Y⟩

def rank (n : ℕ) := 2*level (n.factorization 2) + (if n.factorization 3 % 2=1 then 1 else 0)

private theorem prime_valuation {p t m : ℕ} (hp : p.Prime) (hm : 0 < m) (cop : p.Coprime m) :
    (p^t*m).factorization p=t := by
  have missing := Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp cop)
  simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne', Finsupp.add_apply,
    hp.factorization_pow,missing]

theorem ternary_properties {x y : ℕ} (e : Ternary x y) :
    (IsUnitaryPerfect y ↔ IsUnitaryPerfect x) ∧ rank y < rank x ∧ y≤3*x*(3*x+1) := by
  obtain ⟨t,q,j,m,ht,hq,dist,hj,hm,pm,qm,seed,X,Y⟩ := e
  have ppos := hq.pos
  obtain ⟨q2,ev,_,_⟩ := ternary_landing (by omega : 2≤t+1) hq seed
  have oddp := (Nat.coprime_primes Nat.prime_two hq).mpr q2.symm
  have ternCop := (Nat.coprime_primes Nat.prime_three hq).mpr dist.symm
  have factor : y=(3*q^j)*x := by rw [X,Y,pow_succ]; ring
  have twonot : ¬2 ∣ 3*q^j := Nat.prime_two.coprime_iff_not_dvd.mp
    ((by decide : Nat.Coprime 2 3).mul_right (oddp.pow_right j))
  have xp : 0 < x := by rw [X]; positivity
  have sameTwo : y.factorization 2=x.factorization 2 := by
    rw [factor,Nat.factorization_mul (by positivity) xp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd twonot,Nat.zero_add]
  have v1 : x.factorization 3=t := X ▸ prime_valuation Nat.prime_three hm pm
  have v2 : y.factorization 3=t+1 := by
    rw [Y,Nat.mul_assoc]
    exact prime_valuation Nat.prime_three (by positivity) ((ternCop.pow_right j).mul_right pm)
  have scale : 3^t≤x := X ▸ Nat.le_mul_of_pos_right _ hm
  have part : q^j ≤ 3*x+1 := by rw [pow_succ] at seed; omega
  refine ⟨?_,?_,?_⟩
  · rw [X,Y]
    exact preserve Nat.prime_three hq dist.symm ht hj pm qm (by simpa using seed)
  · have := Nat.even_iff.mp ev
    unfold rank
    rw [sameTwo,v1,v2]
    split_ifs <;> omega
  · calc y = (3*x)*q^j := by rw [factor]; ring
         _ ≤ _ := Nat.mul_le_mul_left _ part

theorem split_properties {x y : ℕ} (e : Split x y) :
    (IsUnitaryPerfect y ↔ IsUnitaryPerfect x) ∧ rank y < rank x ∧
    y ≤ 4*x*(2^(x+2)+1)+3*x*(3*x+1) := by
  rcases split_iff.mp e with binary|tern
  · obtain ⟨same,low,bound⟩ := expansion_properties binary
    refine ⟨same,?_,by omega⟩
    unfold rank; split_ifs <;> omega
  · obtain ⟨same,low,bound⟩ := ternary_properties tern
    exact ⟨same,low,by omega⟩

def irreducible (n : ℕ) : Prop := ¬∃ x, Split x n

private theorem rank_bound (n : ℕ) : rank n ≤ 13 := by
  unfold rank level; split_ifs <;> omega

theorem finite_iff_irreducible :
    {n : ℕ | IsUnitaryPerfect n}.Finite ↔ {n : ℕ | IsUnitaryPerfect n ∧ irreducible n}.Finite := by
  constructor
  · intro h; exact h.subset (fun _ hn => hn.1)
  intro roots
  let S (i : ℕ) : Set ℕ := {n | IsUnitaryPerfect n ∧ 14 ≤ rank n+i}
  have stage (i : ℕ) : (S i).Finite := by
    induction i with
    | zero =>
      apply Set.finite_empty.subset
      intro n h
      have := rank_bound n; have lo := h.2; omega
    | succ i ih =>
      have fin (x : ℕ) : {y | Split x y}.Finite :=
        (Set.finite_le_nat (4*x*(2^(x+2)+1)+3*x*(3*x+1))).subset (fun _ e => (split_properties e).2.2)
      apply (roots.union (ih.biUnion (fun x _ => fin x))).subset
      intro n hn
      by_cases h : irreducible n
      · exact Or.inl ⟨hn.1,h⟩
      obtain ⟨x,e⟩ := Classical.not_not.mp h
      obtain ⟨same,lt,_⟩ := split_properties e
      have lo := hn.2
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨x,⟨same.mp hn.1,by omega⟩,e⟩)
  exact (stage 14).subset (fun _ hn => ⟨hn,by omega⟩)

theorem known_split {x y : ℕ} (hx : x∈known) (e : Split x y) :
    x=6 ∧ (y=60 ∨ y=90) := by
  rcases split_iff.mp e with bin|ter
  · obtain ⟨X,Y⟩ := known_successor hx bin
    exact ⟨X,Or.inl Y⟩
  obtain ⟨t,q,j,m,ht,hq,dist,hj,hm,pm,qm,seed,X,Y⟩ := ter
  have v : x.factorization 3=t := X ▸ prime_valuation Nat.prime_three hm pm
  have cases : x=6 ∨ x=60 ∨ x=90 ∨ x=87360 ∨ x=146361946186458562560000 := by
    simpa only [known,Finset.mem_insert,Finset.mem_singleton] using hx
  have value : t=1 ∨ t=2 := by
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (v.symm.trans (prime_valuation (t:=1) (m:=2) Nat.prime_three (by decide) (by decide)))
    · exact Or.inl (v.symm.trans (prime_valuation (t:=1) (m:=20) Nat.prime_three (by decide) (by decide)))
    · exact Or.inr (v.symm.trans (prime_valuation (t:=2) (m:=10) Nat.prime_three (by decide) (by decide)))
    · exact Or.inl (v.symm.trans (prime_valuation (t:=1) (m:=29120) Nat.prime_three (by decide) (by decide)))
    · exact Or.inl (v.symm.trans (prime_valuation (t:=1) (m:=48787315395486187520000) Nat.prime_three (by decide) (by decide)))
  have evenLand := (ternary_landing (by omega : 2≤t+1) hq seed).2.1
  have ht1 : t=1 := by have := Nat.even_iff.mp evenLand; omega
  rw [ht1] at X Y seed
  norm_num at seed X Y
  have five : q^j=5 := by omega
  have cop := qm.pow_left j
  rw [five] at cop
  have no : ¬5 ∣ x := by
    rw [X]
    intro dvd
    exact (Nat.prime_five.coprime_iff_not_dvd.mp cop)
      ((Nat.prime_five.dvd_mul.mp dvd).resolve_left (by decide))
  have six : x=6 := by rcases cases with h|h|h|h|h <;> omega
  exact ⟨six,Or.inr (by rw [five] at Y; omega)⟩

theorem unknown_irreducible {n : ℕ} (perf : IsUnitaryPerfect n) (fresh : n∉known) :
    ∃ m, IsUnitaryPerfect m ∧ m∉known ∧ irreducible m := by
  suffices aux : ∀ d m, 14-rank m=d → IsUnitaryPerfect m → m∉known →
      ∃ z, IsUnitaryPerfect z ∧ z∉known ∧ irreducible z from aux _ n rfl perf fresh
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m eq up new
    by_cases h : irreducible m
    · exact ⟨m,up,new,h⟩
    obtain ⟨x,e⟩ := Classical.not_not.mp h
    obtain ⟨same,lt,_⟩ := split_properties e
    have small : 14-rank x < d := by have := rank_bound x; omega
    apply ih _ small x rfl (same.mp up)
    intro old
    rcases (known_split old e).2 with eq|eq
    · exact new (eq ▸ (by decide : 60∈known))
    · exact new (eq ▸ (by decide : 90∈known))

#print axioms known_split
#print axioms unknown_irreducible
#print axioms split_iff
#print axioms finite_iff_irreducible
end Erdos1052.PrimePowerSplit
