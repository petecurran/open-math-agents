import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A recurring sequence of permutations on a finite set returns to the
identity permutation at arbitrarily late prefix returns. Apply this to the
affine prime-chain recurrence modulo its first prime. -/
namespace Erdos1052.PrimeRayRecurrence

def Recurrent {A : Type*} (w : ℕ → A) : Prop :=
  ∀ L T : ℕ, ∃ n, T≤n ∧ ∀ j<L, w (n+j)=w j

theorem Recurrent.map {A B : Type*} {w : ℕ → A} (recurs : Recurrent w) (f : A → B) :
    Recurrent (f ∘ w) := by
  intro L T
  obtain ⟨n,late,same⟩ := recurs L T
  exact ⟨n,late,fun j hj => congrArg f (same j hj)⟩

def run {G : Type*} [Monoid G] (w : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => w n * run w n

private theorem run_add {G : Type*} [Monoid G] (w : ℕ → G) (v u : ℕ)
    (copy : ∀ j<u, w (v+j)=w j) : run w (v+u)=run w u * run w v := by
  induction u with
  | zero => simp [run]
  | succ u ih =>
    rw [Nat.add_succ,run,run,copy u (by omega),ih (fun j hj => copy j (by omega)),mul_assoc]

def Returns {G : Type*} [Monoid G] (w : ℕ → G) (a : G) : Prop :=
  ∀ L T : ℕ, ∃ n, T≤n ∧ run w n=a ∧ ∀ j<L, w (n+j)=w j

private theorem exists_returns {G : Type*} [Monoid G] [Fintype G] {w : ℕ → G}
    (recurs : Recurrent w) : ∃ a, Returns w a := by
  classical
  by_contra! bad
  have miss (a : G) : ∃ L T : ℕ, ∀ n, T≤n → run w n=a →
      ¬ (∀ j<L, w (n+j)=w j) := by
    have fail := bad a
    unfold Returns at fail
    push Not at fail
    obtain ⟨L,T,m⟩ := fail
    exact ⟨L,T,fun n late eq all => by
      obtain ⟨j,hj,ne⟩ := m n late eq
      exact ne (all j hj)⟩
  choose L T m using miss
  obtain ⟨n,late,same⟩ := recurs (Finset.univ.sup L) (Finset.univ.sup T)
  let a := run w n
  have leL : L a ≤ Finset.univ.sup L := Finset.le_sup (Finset.mem_univ a)
  have leT : T a ≤ Finset.univ.sup T := Finset.le_sup (Finset.mem_univ a)
  exact m a n (leT.trans late) rfl (fun j hj => same j (hj.trans_le leL))

private theorem returns_mul {G : Type*} [Monoid G] {w : ℕ → G} {a b : G}
    (ra : Returns w a) (rb : Returns w b) : Returns w (a*b) := by
  intro L T
  obtain ⟨u,_,ua,us⟩ := ra L 0
  obtain ⟨v,late,vb,vs⟩ := rb (u+L) T
  refine ⟨v+u,by omega,?_,fun j hj => ?_⟩
  · rw [run_add w v u (fun j hj => vs j (by omega)),ua,vb]
  · rw [Nat.add_assoc,vs (u+j) (by omega),us j hj]

/-- Every recurrent word in a finite group has arbitrarily late prefix
returns whose entire product, in chronological composition order, is one. -/
theorem returns_one {G : Type*} [Group G] [Fintype G] (w : ℕ → G)
    (recurs : Recurrent w) : Returns w 1 := by
  obtain ⟨a,ha⟩ := exists_returns recurs
  have powReturn (n : ℕ) : Returns w (a^(n+1)) := by
    induction n with
    | zero => simpa using ha
    | succ n ih => simpa only [pow_succ a (n+1)] using returns_mul ih ha
  have pos := orderOf_pos a
  have ret := powReturn (orderOf a-1)
  rwa [show orderOf a-1+1=orderOf a by omega,pow_orderOf_eq_one] at ret

/-- The products attained at arbitrarily long and late prefix returns form
a subgroup. Beyond one finite prefix and time, every return lies in it. -/
theorem return_subgroup {G : Type*} [Group G] [Fintype G] (w : ℕ → G)
    (recurs : Recurrent w) :
    ∃ H : Subgroup G, (∀ a, a∈H ↔ Returns w a) ∧ ∃ L T : ℕ, ∀ n, T≤n →
      (∀ j<L, w (n+j)=w j) → run w n∈H := by
  classical
  let H : Subgroup G := {
    carrier := {a | Returns w a}
    one_mem' := returns_one w recurs
    mul_mem' := fun ha hb => returns_mul ha hb
    inv_mem' := by
      intro a ha
      have power (n : ℕ) : Returns w (a^n) := by
        induction n with
        | zero => simpa using returns_one w recurs
        | succ n ih => simpa only [pow_succ] using returns_mul ih ha
      have pos := orderOf_pos a
      have e : a^(orderOf a-1)=a⁻¹ := by
        apply mul_right_cancel (b := a)
        rw [←pow_succ,show orderOf a-1+1=orderOf a by omega,pow_orderOf_eq_one,inv_mul_cancel]
      exact e ▸ power (orderOf a-1) }
  refine ⟨H,fun _ => Iff.rfl,?_⟩
  have bound (a : G) : ∃ L T : ℕ, ∀ n, T≤n → run w n=a →
      (∀ j<L, w (n+j)=w j) → Returns w a := by
    by_cases yes : Returns w a
    · exact ⟨0,0,fun _ _ _ _ => yes⟩
    · unfold Returns at yes
      push Not at yes
      obtain ⟨L,T,miss⟩ := yes
      refine ⟨L,T,fun n late hit same => ?_⟩
      obtain ⟨j,hj,bad⟩ := miss n late hit
      exact False.elim (bad (same j hj))
  choose L T valid using bound
  refine ⟨Finset.univ.sup L,Finset.univ.sup T,fun n late same => ?_⟩
  let a := run w n
  exact valid a n ((Finset.le_sup (Finset.mem_univ a)).trans late) rfl
    (fun j hj => same j (hj.trans_le (Finset.le_sup (Finset.mem_univ a))))

theorem no_return_state {A : Type*} [Fintype A] [DecidableEq A]
    (w : ℕ → Equiv.Perm A) (x : ℕ → A) (step : ∀ i, x (i+1)=w i (x i))
    (T : ℕ) (escaped : ∀ i, T ≤ i → x i≠x 0) : ¬Recurrent w := by
  intro recurs
  obtain ⟨n,late,idn,_⟩ := returns_one w recurs 0 T
  have applied (i : ℕ) : x i=run w i (x 0) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [step i,ih]; rfl
  exact escaped n late (by rw [applied n,idn]; rfl)

private def affine {p : ℕ} [Fact p.Prime] (m : (ZMod p)ˣ) : Equiv.Perm (ZMod p) where
  toFun z := m.val*z-1
  invFun z := (↑(m⁻¹) : ZMod p)*(z+1)
  left_inv z := by change (↑(m⁻¹) : ZMod p) * ((m.val*z-1)+1)=z; rw [sub_add_cancel,←mul_assoc,show (↑(m⁻¹) : ZMod p)*m.val=1 from m.inv_val,one_mul]
  right_inv z := by change m.val*((↑(m⁻¹) : ZMod p)*(z+1))-1=z; rw [←mul_assoc,show m.val*(↑(m⁻¹) : ZMod p)=1 from m.val_inv,one_mul,add_sub_cancel_right]

/-- For every infinite strictly increasing odd prime path, even the
multiplier residues modulo its first prime have a nonrecurrent sequence. -/
theorem prime_ray (q h : ℕ → ℕ) (prime : ∀ i, (q i).Prime) (odd : 2<q 0)
    (inc : StrictMono q) (step : ∀ i, q (i+1)+1=2^(h i)*q i) :
    ¬Recurrent (fun i => (2 : ZMod (q 0))^(h i)) := by
  classical
  let p := q 0
  let _ : Fact p.Prime := ⟨prime 0⟩
  have nonzero : (2 : ZMod p)≠0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) odd
  let perm (m : ZMod p) : Equiv.Perm (ZMod p) :=
    if nz : m≠0 then affine (Units.mk0 m nz) else 1
  let w (i : ℕ) := perm ((2 : ZMod p)^(h i))
  let x (i : ℕ) : ZMod p := q i
  have update (i : ℕ) : x (i+1)=w i (x i) := by
    have cast := congrArg (fun z : ℕ => (z : ZMod p)) (step i)
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at cast
    simpa [x,w,perm,pow_ne_zero _ nonzero,affine] using (eq_sub_of_add_eq cast)
  have escaped (i : ℕ) (hi : 1 ≤ i) : x i≠x 0 := by
    have origin : x 0=0 := ZMod.natCast_self p
    rw [origin]
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff (q i) p).mp zero
    have eq := ((Nat.dvd_prime (prime i)).mp divides).resolve_left (prime 0).ne_one
    exact (Nat.ne_of_lt (inc (by omega : 0 < i))) eq
  exact fun recurs => no_return_state w x update 1 escaped (recurs.map perm)

#print axioms returns_one
#print axioms return_subgroup
#print axioms prime_ray
end Erdos1052.PrimeRayRecurrence
