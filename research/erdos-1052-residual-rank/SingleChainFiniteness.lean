import PrimePathBound

/-! Finite unitary-perfect families with a fixed odd cofactor and a single
chain of simple odd components linked by powers of two. -/
namespace Erdos1052.DyadicPrimePath
open FriendlyBlocks
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)

inductive Chain (b : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Chain b 0 b 1
  | double {h y u : ℕ} : Chain b h y u → Chain b (h+1) (2*y) u
  | emit {h y u q : ℕ} : Chain b h y u → q.Prime → 2 < q → ¬ q ∣ u →
      q+1=2*y → Chain b (h+1) q (u*q)

private theorem append_trace {h y z : ℕ} {V : ℕ → ℕ} (vy : V h=y) (old : Trace h V)
    (step : z=2*y ∨ z+1=2*y ∧ z.Prime) : ∃ W, W (h+1)=z ∧ Trace (h+1) W := by
  let W := fun i : ℕ => if i=h+1 then z else V i
  refine ⟨W,by simp [W],?_⟩
  intro i below
  by_cases prior : i < h
  · simpa [W,show i≠h by omega,show i≠h+1 by omega] using old i prior
  · have atEnd : i=h := by omega
    subst i
    simpa [W,vy] using step

private theorem chain_data {b h y u : ℕ} (path : Chain b h y u) :
    0 < u ∧ Odd u ∧ U u*y=2^h*b*u ∧ ∃ V, V h=y ∧ Trace h V := by
  induction path with
  | start =>
    refine ⟨by decide,by decide,by simp [U],fun _ => b,rfl,?_⟩
    intro i hi; omega
  | @double h y u _ ih =>
    obtain ⟨up,ou,tel,V,vy,tr⟩ := ih
    refine ⟨up,ou,?_,append_trace vy tr (Or.inl rfl)⟩
    rw [pow_succ]; linear_combination 2*tel
  | @emit h y u q _ prime gt fresh eq ih =>
    obtain ⟨up,ou,tel,V,vy,tr⟩ := ih
    have oq := prime.odd_of_ne_two (by omega)
    have uq : u.Coprime q := (prime.coprime_iff_not_dvd.mpr fresh).symm
    have val : U q=1+q := by simp [U,prime.primeFactors,prime.factorization_self]
    refine ⟨Nat.mul_pos up prime.pos,ou.mul oq,?_,append_trace vy tr (Or.inr ⟨eq,prime⟩)⟩
    rw [U_mul up.ne' prime.ne_zero uq,val,show 1+q=2*y by omega,pow_succ]
    linear_combination 2*q*tel

/-- All odd components outside the specified cofactor m occur simply and in
a single chain. The starting odd integer b is allowed to vary freely. -/
def WithSingleChain (m n : ℕ) : Prop :=
  ∃ a b H y u : ℕ, 0<a ∧ 0<b ∧ Odd b ∧ b<y ∧ y.Prime ∧ Odd y ∧
    Chain b H y u ∧ m.Coprime u ∧ n=2^a*(m*u)

private theorem chain_balance {m n a b H y u : ℕ} (mp : 0 < m) (mo : Odd m)
    (perf : IsUnitaryPerfect n) (ap : 0 < a) (path : Chain b H y u)
    (cop : m.Coprime u) (form : n=2^a*(m*u)) :
    (2^a+1)*(U m*b)*2^H=2^(a+1)*m*y ∧ n.factorization 2=a := by
  obtain ⟨up,ou,tel,_⟩ := chain_data path
  have om : Nat.Coprime 2 (m*u) := (mo.mul ou).coprime_two_left
  have val : U (2^a)=1+2^a := by
    simp [U,Nat.primeFactors_pow 2 ap.ne',Nat.prime_two.primeFactors,Nat.prime_two.factorization_pow]
  have eq := (perfect_iff perf.2).mp perf
  rw [form,U_mul (by positivity) (Nat.mul_pos mp up).ne' (om.pow_left _),val,
    U_mul mp.ne' up.ne' cop] at eq
  constructor
  · apply Nat.eq_of_mul_eq_mul_right up
    rw [pow_succ]
    calc
      (2^a+1)*(U m*b)*2^H*u = (1+2^a)*U m*(2^H*b*u) := by ring
      _ = (1+2^a)*U m*(U u*y) := by rw [tel]
      _ = ((1+2^a)*(U m*U u))*y := by ring
      _ = (2*(2^a*(m*u)))*y := by rw [eq]
      _ = _ := by ring
  · rw [form,Nat.factorization_mul (by positivity) (Nat.mul_pos mp up).ne',Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Nat.factorization_eq_zero_of_not_dvd (by
        have := Nat.odd_iff.mp (mo.mul ou); omega)]
    simp

theorem finite_single_chain (m : ℕ) (mp : 0 < m) (mo : Odd m) :
    {n | IsUnitaryPerfect n ∧ WithSingleChain m n}.Finite := by
  classical
  have au : 0 < U m := Finset.prod_pos fun _ _ => by positivity
  let B := fun b : ℕ => if h : 0 < b then
    Classical.choose (bounded_balance (U m*b) m (Nat.mul_pos au h) mp mo) else 0
  let K := m.divisors.sup B
  apply ((Set.finite_Iic (K+2)).biUnion (fun k _ => finite_card_primeFactors k)).subset
  intro n hn
  obtain ⟨perf,a,b,H,y,u,ap,bp,bo,bylt,prime,yo,chain,cop,form⟩ := hn
  obtain ⟨eq,av⟩ := chain_balance mp mo perf ap chain cop form
  have dy : b ∣ 2^(a+1)*(m*y) := by
    rw [←Nat.mul_assoc,←eq]
    exact (dvd_mul_left b (U m)).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have noTwo : b.Coprime (2^(a+1)) := bo.coprime_two_right.pow_right _
  have dm : b ∣ m*y := noTwo.dvd_of_dvd_mul_left dy
  have cy : b.Coprime y := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bp bylt)).symm
  have bm : b ∣ m := cy.dvd_of_dvd_mul_right dm
  have bounded := Classical.choose_spec (bounded_balance (U m*b) m (Nat.mul_pos au bp) mp mo)
  obtain ⟨_,_,_,V,vh,tr⟩ := chain_data chain
  have step := bounded a H V tr (vh ▸ yo) (vh ▸ eq)
  have bb : a ≤ B b := by simpa only [B,dif_pos bp] using step
  have bk : B b ≤ K := Finset.le_sup (f:=B) (Nat.mem_divisors.mpr ⟨bm,mp.ne'⟩)
  have card := card_primeFactors_le perf
  rw [Nat.factorization_def n Nat.prime_two] at av
  exact Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr (by omega)) ⟨perf,rfl⟩

#print axioms finite_single_chain
end Erdos1052.DyadicPrimePath
