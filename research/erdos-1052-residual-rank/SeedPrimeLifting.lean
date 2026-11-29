import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! A joint bound for the multiplicities of all selected prime divisors of
the exponent that also divide the binary increment. The single-layer and
largest-prime descent lemmas are @bennybuoy's event reduction. -/

namespace Erdos1052.SeedPrimeLifting
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3
  (new_prime residue_subset strip_largest)

def residues (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun r => r % 3 = 2)

private theorem growth {x p : ℕ} (he : Even x) (hx : x % 3 = 1)
    (hp : p.Prime) (ho : Odd p) (hm : p % 3 = 2) (hd : p ∣ x+1) (j : ℕ) :
    (residues (x+1)).card + j ≤ (residues (x^(p^j)+1)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    let y := x^(p^j)
    have ye : Even y := he.pow_of_ne_zero (pow_ne_zero _ hp.ne_zero)
    have ym : y%3=1 := by
      change x^(p^j) ≡ 1 [MOD 3]
      simpa using (show x ≡ 1 [MOD 3] from hx).pow (p^j)
    have yd : p ∣ y+1 := hd.trans (by simpa [y] using (ho.pow (n:=j)).nat_add_dvd_pow_add_pow x 1)
    obtain ⟨r,hr,_,rm,rd,miss⟩ := new_prime hp ho hm ye ym yd
    have sub : residues (y+1) ⊆ residues (y^p+1) :=
      residue_subset (by simpa using ho.nat_add_dvd_pow_add_pow y 1) (by positivity)
    have mem : r ∈ residues (y^p+1) := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hr,rd,by positivity⟩,rm⟩
    have more : (residues (y+1)).card < (residues (y^p+1)).card := by
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
      intro eqn
      rw [←eqn] at mem
      exact miss (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp mem).1)
    rw [pow_succ p,pow_mul]
    change (residues (x+1)).card + (j+1) ≤ (residues (y^p+1)).card
    change (residues (x+1)).card + j ≤ (residues (y+1)).card at ih
    omega

/-- Stripping the largest selected prime first makes the gains from every
prime-power lift additive, while preserving every residue prime at the base. -/
theorem joint_growth {x : ℕ} (he : Even x) (hx : x % 3 = 1)
    (T : Finset ℕ) (v : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ Odd p ∧ p % 3 = 2)
    (hd : ∀ p ∈ T, p ∣ x^(∏ q ∈ T, q^(v q))+1) :
    (residues (x+1)).card + (∑ q ∈ T, v q) ≤
       (residues (x^(∏ q ∈ T, q^(v q))+1)).card := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert p T larger ih =>
    have miss : p ∉ T := fun h => (Nat.lt_irrefl p) (larger p h)
    obtain ⟨pp,po,pm⟩ := hp p (Finset.mem_insert_self ..)
    let e := ∏ q ∈ T, q^(v q)
    let y := x^e
    have split : x^(∏ q ∈ insert p T, q^(v q)) = y^(p^(v p)) := by
      rw [Finset.prod_insert miss, mul_comm, pow_mul]
    have old (r : ℕ) (hr : r ∈ insert p T) : r ∣ y+1 := by
      have le : r ≤ p := by
        rcases Finset.mem_insert.mp hr with rfl | h
        · rfl
        · exact (larger r h).le
      have h := hd r hr
      rw [split] at h
      exact strip_largest pp (hp r hr).1 po le h
    have hpos : 0 < e := Finset.prod_pos fun q hq =>
      pow_pos (hp q (Finset.mem_insert_of_mem hq)).1.pos _
    have ye : Even y := he.pow_of_ne_zero hpos.ne'
    have ym : y%3=1 := by simpa [y,Nat.ModEq] using (show x ≡ 1 [MOD 3] from hx).pow e
    have prev := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
      (fun q hq => old q (Finset.mem_insert_of_mem hq))
    have extra := growth ye ym pp po pm (old p (Finset.mem_insert_self ..)) (v p)
    change (residues (x+1)).card + (∑ q ∈ T, v q) ≤ (residues (y+1)).card at prev
    rw [split,Finset.sum_insert miss]
    omega

def repeatedResidues (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)

/-- A simple seed prime congruent to two modulo three spends a separate
copy of three in the product of the component increments. -/
theorem binary_budget {n : ℕ} (hn : IsUnitaryPerfect n) (ht : 2 ∣ n) :
    (residues (2^(n.factorization 2)+1)).card ≤ n.factorization 3 + (repeatedResidues n).card := by
  let a := n.factorization 2
  let B := 2^a+1
  let R := residues B
  let S := R.filter (fun q => n.factorization q = 1)
  have pos := hn.2
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ht,pos.ne'⟩
  have a0 : a ≠ 0 := by
    have := (Nat.prime_two.dvd_iff_one_le_factorization pos.ne').mp ht
    dsimp [a]; omega
  have nod : ¬2 ∣ B := by
    have := dvd_pow_self 2 a0
    dsimp [B]; omega
  have eqn := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod pos.ne'] at eqn
  have bd : B ∣ 2*n := by
    rw [←eqn]
    simpa [B,a,add_comm] using
      Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) two
  have info {q : ℕ} (hm : q ∈ R) : q ∈ n.primeFactors ∧ q ≠ 2 ∧ q % 3 = 2 := by
    obtain ⟨hq,rem⟩ := Finset.mem_filter.mp hm
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hq
    have ne2 : q ≠ 2 := fun h => nod (h ▸ d)
    have qn := (pr.dvd_mul.mp (d.trans bd)).resolve_left
      (fun h => ne2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,qn,pos.ne'⟩,ne2,rem⟩
  have small : S.card ≤ n.factorization 3 := by
    have hd : 3^S.card ∣ 2*n := by
      rw [←eqn]
      calc 3^S.card = ∏ _q ∈ S, (3 : ℕ) := by simp
           _ ∣ ∏ q ∈ S, (1+q^n.factorization q) := by
             apply Finset.prod_dvd_prod_of_dvd
             intro q hq
             obtain ⟨hm,h1⟩ := Finset.mem_filter.mp hq
             have rem := (info hm).2.2
             rw [h1,pow_one]
             omega
           _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ fun q hq =>
             (info (Finset.mem_filter.mp hq).1).1
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp hd
    simpa [Nat.factorization_mul (by decide : 2 ≠ 0) pos.ne',
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)] using v
  have others : (R.filter (fun q => ¬n.factorization q = 1)) ⊆ repeatedResidues n := by
    intro q hq
    obtain ⟨hm,high⟩ := Finset.mem_filter.mp hq
    obtain ⟨mem,ne2,rem⟩ := info hm
    have v := ((Nat.prime_of_mem_primeFactors mem).dvd_iff_one_le_factorization pos.ne').mp
      (Nat.dvd_of_mem_primeFactors mem)
    exact Finset.mem_filter.mpr ⟨mem,ne2,rem,by omega⟩
  have split := Finset.card_filter_add_card_filter_not (s:=R) (p:=fun q => n.factorization q = 1)
  have bound := Finset.card_le_card others
  change (R.filter (fun q => n.factorization q = 1)).card ≤ n.factorization 3 at small
  change R.card ≤ _
  omega

/-- The remaining exponent b retains all of its own seed primes when the
selected factors are restored. This applies to every unitary perfect n. -/
theorem joint_unitary {n b : ℕ} (hn : IsUnitaryPerfect n) (ht : 2 ∣ n)
    (hb0 : b ≠ 0) (hb : Even b) (T : Finset ℕ) (v : ℕ → ℕ)
    (ha : n.factorization 2 = b*(∏ q ∈ T,q^(v q)))
    (hp : ∀ p ∈ T, p.Prime ∧ Odd p ∧ p % 3 = 2)
    (hd : ∀ p ∈ T, p ∣ 2^(n.factorization 2)+1) :
    (residues (2^b+1)).card + (∑ q ∈ T,v q) ≤
      n.factorization 3 + (repeatedResidues n).card := by
  have he : Even (2^b : ℕ) := (by decide : Even (2:ℕ)).pow_of_ne_zero hb0
  have hm : (2^b : ℕ)%3=1 := by
    obtain ⟨t,eqn⟩ := hb
    rw [eqn,←two_mul,pow_mul]
    simpa [Nat.ModEq] using (show (2^2:ℕ) ≡ 1 [MOD 3] by decide).pow t
  have lower := joint_growth he hm T v hp (fun q hq => by simpa only [ha,pow_mul] using hd q hq)
  apply lower.trans
  simpa only [ha,pow_mul] using binary_budget hn ht

/-- A residue-two prime common to the even exponent and its seed has a
strictly larger residue-two prime above it in that same seed. -/
theorem larger_in_seed {a p : ℕ} (ha : Even a) (ha0 : a ≠ 0)
    (hp : p.Prime) (ho : Odd p) (hm : p % 3 = 2) (hpa : p ∣ a) (hd : p ∣ 2^a+1) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a+1 ∧ p < r := by
  obtain ⟨b,ab⟩ := hpa
  have eqn : 2^a = (2^b : ℕ)^p := by rw [ab,mul_comm,pow_mul]
  have b0 : b ≠ 0 := by rintro rfl; simp_all
  have be : Even b := by
    rw [ab,Nat.even_mul] at ha
    exact ha.resolve_left (by obtain ⟨t,ht⟩ := ho; rintro ⟨s,hs⟩; omega)
  have xe : Even (2^b : ℕ) := (by decide : Even (2:ℕ)).pow_of_ne_zero b0
  have xm : (2^b : ℕ)%3=1 := by
    obtain ⟨t,eq⟩ := be
    rw [eq,←two_mul,pow_mul]
    simpa [Nat.ModEq] using (show (2^2:ℕ) ≡ 1 [MOD 3] by decide).pow t
  rw [eqn] at hd ⊢
  have strip (q) (qr : q.Prime) (le : q ≤ p) (root : q ∣ (2^b)^p+1) : q ∣ 2^b+1 :=
    strip_largest (e:=1) hp qr ho le (by simpa using root)
  obtain ⟨r,rp,_,rm,rd,miss⟩ := new_prime hp ho hm xe xm (strip p hp le_rfl hd)
  exact ⟨r,rp,rm,rd,lt_of_not_ge (fun le => miss (strip r rp le rd))⟩

/-- Count prime factors congruent to two modulo three with multiplicity. -/
def multiplicityTwo (n : ℕ) : ℕ := (n.primeFactorsList.filter (fun p => p % 3 == 2)).length

private theorem multiplicityTwo_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicityTwo (a*b) = multiplicityTwo a + multiplicityTwo b := by
  have h := ((Nat.perm_primeFactorsList_mul ha hb).filter (fun p => p%3 == 2)).length_eq
  simpa [multiplicityTwo] using h

private theorem odd_list (L : List ℕ) (ho : Odd L.prod) :
    (L.filter (fun p => p%3 == 2)).length ≤ multiplicityTwo (2^L.prod+1) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp,ht⟩ := Nat.odd_mul.mp (show Odd (p*L.prod) from ho)
    obtain ⟨d,eqn,hmod⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=2^L.prod) hp
    have bal : 2^(p::L).prod+1 = (2^L.prod+1)*d := by
      rw [List.prod_cons,mul_comm p,pow_mul,add_comm _ 1]
      exact eqn
    have d0 : d ≠ 0 := by rintro rfl; simp at eqn
    have three := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.three_dvd_two_pow_add_one
      (Nat.odd_iff.mp ht)
    have dm : d%3 = p%3 := Nat.ModEq.of_dvd three hmod
    have lower := ih ht
    rw [bal,multiplicityTwo_mul (by positivity) d0]
    by_cases h : p%3=2
    · obtain ⟨r,hr,rd,rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3
        d (dm.trans h)
      have mem : r ∈ d.primeFactorsList.filter (fun q => q%3 == 2) :=
        List.mem_filter.mpr ⟨(Nat.mem_primeFactorsList d0).mpr ⟨hr,rd⟩,by simp [rm]⟩
      have pos : 0 < multiplicityTwo d := List.length_pos_of_mem mem
      simp [h]
      omega
    · simp [h]
      omega

/-- For odd binary exponents the corresponding count in the entire binary
increment dominates the count in the exponent, without a squarefreeness assumption. -/
theorem odd_multiplicities {a : ℕ} (ha : Odd a) :
    multiplicityTwo a ≤ multiplicityTwo (2^a+1) := by
  have prod := Nat.prod_primeFactorsList ha.pos.ne'
  simpa only [multiplicityTwo,prod] using odd_list a.primeFactorsList (by rw [prod]; exact ha)

end Erdos1052.SeedPrimeLifting
