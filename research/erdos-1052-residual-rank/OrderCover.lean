import OMAReductions.R_Erdos1052_erdos_1052_R4

/-! The low-mass-cover theorem is due to @OortCloudd, who proved it in
the Left to Solve reduction on prime intervals for Erdős 1052.
This file exposes the theorem for reuse and preserves its proof and dependencies.
Original version, distributed under the repository's Apache 2.0 license:
https://github.com/lefttosolve2/open-math-agents/blob/b8377676a30802137135d4b71565a6835a5dcc3d/reductions/Erdos1052.erdos_1052.R4.H1.R2.H2.R3.lean#L280
The fixed-prime-count theorem and balance identity are imported from the event R4 proof. -/
namespace Erdos1052.OrderCover

/-- A product with a bounded number of integer weights cannot approach 1/2
strictly from above. The weights and their underlying primes may vary. -/
private lemma gap_above_half (k : ℕ) : ∃ δ : ℚ, 0<δ ∧ ∀ (S : Finset ℕ) (w : ℕ → ℕ),
    S.card≤k → (∀ p∈S,0<w p) →
    1/2 < ∏ p∈S, (w p:ℚ)/((w p:ℚ)+1) →
    1/2+δ ≤ ∏ p∈S, (w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction k with
  | zero =>
    refine ⟨1/2,by norm_num,?_⟩
    intro S w small _ _
    rw [Finset.card_eq_zero.mp (by omega : S.card=0)]
    norm_num
  | succ k ih =>
    obtain ⟨δ,dp,ind⟩ := ih
    obtain ⟨R,rb⟩ := exists_nat_gt (2/δ)
    have rpos : (0:ℚ)<(R:ℚ) := lt_trans (by positivity : (0:ℚ)<2/δ) rb
    let M := (R+1)^(k+1)
    have mp : (0:ℚ)<M := by dsimp [M]; positivity
    refine ⟨min (δ/2) (1/(2*M)),lt_min (by positivity) (by positivity),?_⟩
    intro S w card pos low
    let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
    change 1/2<∏ p∈S,f p at low
    have le1 (p : ℕ) : f p≤1 := (div_le_one (by positivity)).mpr (by linarith)
    by_cases large : ∃ p∈S, R<w p
    · obtain ⟨p,hp,wp⟩ := large
      let T := S.erase p
      let V := ∏ q∈T,f q
      have split : (∏ q∈S,f q)=f p*V := (Finset.mul_prod_erase _ _ hp).symm
      have vpos : 0≤V := Finset.prod_nonneg (fun q _ => by dsimp [f]; positivity)
      have vmax : V≤1 := Finset.prod_le_one (fun q _ => by dsimp [f]; positivity) (fun q _ => le1 q)
      have fmax := mul_le_mul_of_nonneg_right (le1 p) vpos
      rw [one_mul] at fmax
      rw [split] at low
      have tc : T.card≤k := by have z := Finset.card_erase_add_one hp; change (S.erase p).card≤k; omega
      have vb := ind T w tc (fun q hq => pos q (Finset.mem_erase.mp hq).2) (low.trans_le fmax)
      change 1/2+δ≤V at vb
      have rwp : (R:ℚ) < w p := by exact_mod_cast wp
      have loss : 1/((w p:ℚ)+1) ≤ δ/2 := by
        apply (div_le_iff₀ (by positivity)).mpr
        have z := (div_lt_iff₀ dp).mp rb
        nlinarith [mul_le_mul_of_nonneg_right rwp.le dp.le]
      have fm : f p=1-1/((w p:ℚ)+1) := by dsimp [f]; field_simp; ring
      change 1/2+min (δ/2) (1/(2*M))≤∏ p∈S,f p
      rw [split,fm]
      have lossV := mul_le_mul_of_nonneg_left vmax (by positivity : 0≤1/((w p:ℚ)+1))
      nlinarith only [vb,loss,lossV,min_le_left (δ/2) (1/(2*(M:ℚ)))]
    · push Not at large
      let A := ∏p∈S,w p
      let B := ∏p∈S,(w p+1)
      have bp : 0<B := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
      have bound : B≤M := calc
        _ ≤ ∏ _p∈S,(R+1) := Finset.prod_le_prod' (fun p hp => Nat.succ_le_succ (large p hp))
        _ = (R+1)^S.card := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) card
      have rat : (∏p∈S,f p)=(A:ℚ)/B := by simp [f,A,B,Finset.prod_div_distrib]
      rw [rat] at low
      have bpq : (0:ℚ)<B := by exact_mod_cast bp
      have gt := (lt_div_iff₀ bpq).mp low
      have integer : B<2*A := by exact_mod_cast (show (B:ℚ)<2*A by linarith)
      have unit : (B:ℚ)+1≤2*A := by exact_mod_cast integer
      have scale : 1/(2*(M:ℚ))≤1/(2*(B:ℚ)) := one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.mul_le_mul_left 2 bound)
      change 1/2+min (δ/2) (1/(2*M))≤∏ p∈S,f p
      rw [rat]
      apply (add_le_add le_rfl ((min_le_right _ _).trans scale)).trans
      apply (le_div_iff₀ bpq).mpr
      have cancel : (1/(2*(B:ℚ)))*(B:ℚ)=1/2 := by field_simp
      nlinarith only [unit,cancel]

private lemma inverse_product_loss (S : Finset ℕ) (w : ℕ → ℕ) :
    1-(∑ p∈S,1/((w p:ℚ)+1)) ≤ ∏ p∈S,(w p:ℚ)/((w p:ℚ)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S np ih =>
    rw [Finset.sum_insert np,Finset.prod_insert np]
    let s := ∑q∈S,1/((w q:ℚ)+1)
    have nn : 0 ≤ s := Finset.sum_nonneg (fun _ _ => by positivity)
    have z := mul_le_mul_of_nonneg_left ih (by positivity : 0≤(w p:ℚ)/((w p:ℚ)+1))
    have r : (w p:ℚ)/((w p:ℚ)+1)=1-1/((w p:ℚ)+1) := by field_simp; ring
    apply le_trans _ z
    rw [r]
    change 1-(1/((w p:ℚ)+1)+s)≤_
    nlinarith [mul_nonneg nn (by positivity : 0≤1/((w p:ℚ)+1))]

private lemma reciprocal_mass_of_remaining (k : ℕ) :
    ∃ δ : ℚ, 0<δ ∧ ∀ (S T : Finset ℕ) (w : ℕ → ℕ), S.card≤k → T.Nonempty →
    (∀ p∈S∪T,0<w p) →
    (∏ p∈S,(w p:ℚ)/((w p:ℚ)+1))*(∏ p∈T,(w p:ℚ)/((w p:ℚ)+1))=1/2 →
    δ≤∑p∈T,1/((w p:ℚ)+1) := by
  classical
  obtain ⟨δ,dp,gap⟩ := gap_above_half k
  refine ⟨δ,dp,?_⟩
  intro S T w sc ne pos bal
  let f := fun p : ℕ => (w p:ℚ)/((w p:ℚ)+1)
  let V := ∏p∈S,f p
  let Y := ∏p∈T,f p
  change V*Y=1/2 at bal
  have fp (p : ℕ) (hp : p∈S∪T) : 0<f p := div_pos (by exact_mod_cast pos p hp) (by positivity)
  have fl (p : ℕ) : f p<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have vp : 0<V := Finset.prod_pos (fun p hp => fp p (Finset.mem_union_left _ hp))
  have vm : V≤1 := Finset.prod_le_one (fun p hp => (fp p (Finset.mem_union_left _ hp)).le) (fun p _ => (fl p).le)
  have y1 : Y<1 := by
    have z := Finset.prod_lt_prod_of_nonempty (s:=T) (f:=f) (g:=fun _ => (1:ℚ))
      (fun p hp => fp p (Finset.mem_union_right _ hp)) (fun p _ => fl p) ne
    simpa [Y] using z
  have vhalf : 1/2<V := by nlinarith only [bal,mul_pos vp (sub_pos.mpr y1)]
  have vb := gap S w sc (fun p hp => pos p (Finset.mem_union_left _ hp)) vhalf
  change 1/2+δ≤V at vb
  let m := ∑p∈T,1/((w p:ℚ)+1)
  have mn : 0 ≤ m := Finset.sum_nonneg (fun _ _ => by positivity)
  have loss : 1-m≤Y := inverse_product_loss T w
  nlinarith only [vb,bal,mul_le_mul_of_nonneg_left loss vp.le,mul_le_mul_of_nonneg_right vm mn]

private lemma bounded_when_prime_bases_small (L : ℕ) : ∃ U : ℕ, ∀ {n : ℕ},
    Erdos1052.IsUnitaryPerfect n → (∀ p∈n.primeFactors, p≤L) → n≤U := by
  classical
  have finite := OMA.R_Erdos1052_erdos_1052_R4.finite_of_primeFactors_card_le (L+1)
  obtain ⟨U,ub⟩ := finite.bddAbove
  refine ⟨U,?_⟩
  intro n h cap
  have sub : n.primeFactors ⊆ Finset.range (L+1) := fun p hp => Finset.mem_range.mpr (by have := cap p hp; omega)
  have card := Finset.card_le_card sub
  rw [Finset.card_range] at card
  exact ub ⟨h,card⟩

private lemma inverse_weight_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p∈n.primeFactors, ((p^(n.factorization p):ℕ):ℚ)/(((p^(n.factorization p):ℕ):ℚ)+1))=1/2 := by
  have num := Nat.prod_primeFactors_pow_factorization h.2.ne'
  have den := OMA.R_Erdos1052_erdos_1052_R4.balance_eq h
  have den' : (∏ p∈n.primeFactors,(p^(n.factorization p)+1))=2*n := by simpa only [Nat.add_comm] using den
  rw [Finset.prod_div_distrib]
  have eq1 := congrArg (Nat.cast : ℕ → ℚ) num
  have eq2 := congrArg (Nat.cast : ℕ → ℚ) den'
  push_cast at eq1 eq2
  push_cast
  rw [←eq1,eq2]
  have nz : (n:ℚ)≠0 := by exact_mod_cast h.2.ne'
  field_simp

theorem bounded_of_low_mass_cover (C : ℕ → Prop) (I : ℕ → ℕ → ℕ → Prop) (top : ℕ → ℕ)
    (nest : ∀ d e b p, 0<d → d≤e → I e b p → I d b p)
    (upper : ∀ d b p, 0<d → I d b p → p≤top b)
    (light : ∀ η : ℚ, 0<η → ∃ D : ℕ, 0<D ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ d b : ℕ, D≤d → D≤b → ∀ S ⊆ n.primeFactors, (∀ p∈S, I d b p) →
      (∑ p∈S,(1:ℚ)/p)≤η)
    (k L : ℕ) : ∃ d U : ℕ, 0<d ∧ ∀ {n : ℕ}, C n → Erdos1052.IsUnitaryPerfect n →
      ∀ A : Finset ℕ, A.card≤k → (∀ p∈n.primeFactors, p≤L ∨ ∃ b∈A,I d b p) → n≤U := by
  classical
  induction k generalizing L with
  | zero =>
    obtain ⟨U,cap⟩ := bounded_when_prime_bases_small L
    refine ⟨1,U,by decide,?_⟩
    intro n _ h A ac cov
    have empty := Finset.card_eq_zero.mp (by omega : A.card=0)
    apply cap h
    intro p hp
    simpa [empty] using cov p hp
  | succ k ih =>
    obtain ⟨δ,dp,gap⟩ := reciprocal_mass_of_remaining (L+1)
    let η : ℚ := δ/(k+2)
    have ηp : 0<η := div_pos dp (by positivity)
    obtain ⟨D,dpD,small⟩ := light η ηp
    let L' := max L ((Finset.range D).sup top)
    obtain ⟨d,V,pd,ind⟩ := ih L'
    obtain ⟨V₀,smallbases⟩ := bounded_when_prime_bases_small L
    let e := max d D
    refine ⟨e,max V V₀,pd.trans_le (le_max_left ..),?_⟩
    intro n hc h A ac cov
    by_cases base : ∃ b∈A,b<D
    · obtain ⟨b,hb,low⟩ := base
      apply le_trans _ (le_max_left ..)
      apply ind hc h (A.erase b)
      · have := Finset.card_erase_add_one hb
        omega
      · intro p hp
        rcases cov p hp with pl | ⟨c,cm,cp⟩
        · exact Or.inl (pl.trans (le_max_left ..))
        by_cases eq : c=b
        · subst c
          have ub := upper e b p (dpD.trans_le (le_max_right ..)) cp
          exact Or.inl (ub.trans ((Finset.le_sup (f:=top) (Finset.mem_range.mpr low)).trans (le_max_right ..)))
        · exact Or.inr ⟨c,Finset.mem_erase.mpr ⟨eq,cm⟩,nest d e c p pd (le_max_left ..) cp⟩
    · push Not at base
      by_cases allsmall : ∀ p∈n.primeFactors,p≤L
      · exact (smallbases h allsmall).trans (le_max_right ..)
      push Not at allsmall
      let S := n.primeFactors.filter (fun p => p≤L)
      let T := n.primeFactors.filter (fun p => ¬p≤L)
      let w := fun p : ℕ => p^(n.factorization p)
      have sc : S.card≤L+1 := by
        have sub : S⊆Finset.range (L+1) := fun _ hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
        simpa using Finset.card_le_card sub
      obtain ⟨p,pm,large⟩ := allsmall
      have ne : T.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨pm,by omega⟩⟩
      have pos (q : ℕ) (qm : q∈S∪T) : 0<w q := by
        have qn : q∈n.primeFactors := (Finset.mem_union.mp qm).elim (fun z => (Finset.mem_filter.mp z).1) (fun z => (Finset.mem_filter.mp z).1)
        exact pow_pos (Nat.prime_of_mem_primeFactors qn).pos _
      have balance := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p≤L) (fun p => (w p:ℚ)/((w p:ℚ)+1))
      have lower := gap S T w sc ne pos (balance.trans (inverse_weight_balance h))
      have assign (q : ℕ) (hq : q∈T) : ∃ b∈A, I e b q :=
        (cov q (Finset.mem_filter.mp hq).1).resolve_left (Finset.mem_filter.mp hq).2
      choose! B memB fits using assign
      have row (b : ℕ) (hb : b∈A) : (∑ q∈T.filter (fun q => B q=b),(1:ℚ)/q)≤η := by
        apply small hc h e b (le_max_right ..) (base b hb) _
          (fun _ hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨tm,eq⟩ := Finset.mem_filter.mp hq
        exact eq ▸ fits q tm
      have total := Finset.sum_le_sum row
      rw [Finset.sum_fiberwise_of_maps_to memB] at total
      have upperT : (∑q∈T,1/((w q:ℚ)+1))≤∑q∈T,(1:ℚ)/q := by
        apply Finset.sum_le_sum
        intro q hq
        have qm := (Finset.mem_filter.mp hq).1
        have pp := Nat.prime_of_mem_primeFactors qm
        have ep := pp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors qm)
        have qw : q≤w q := by simpa [w] using Nat.pow_le_pow_right pp.pos (show 1≤n.factorization q from ep)
        apply one_div_le_one_div_of_le (by exact_mod_cast pp.pos)
        exact_mod_cast (show q≤w q+1 by omega)
      have low := lower.trans (upperT.trans total)
      simp only [Finset.sum_const,nsmul_eq_mul] at low
      have cq : (A.card:ℚ)≤(k:ℚ)+1 := by exact_mod_cast ac
      have high := mul_le_mul_of_nonneg_right cq ηp.le
      have product : ((k:ℚ)+2)*η=δ := by dsimp [η]; field_simp
      exfalso
      nlinarith only [low,high,product,ηp]

#print axioms bounded_of_low_mass_cover
end Erdos1052.OrderCover
