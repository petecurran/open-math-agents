import DyadicPrimePath

/-! A fixed positive rational has a one-sided gap for finite paths in which
each odd dyadic step lands at a prime. -/
namespace Erdos1052.DyadicPrimePath

private theorem composite_any (A D : ℕ) (ap : 0 < A) (dp : 0 < D) :
    ∃ k : ℕ, 0 < k ∧ Odd (digitValue A D k) ∧ ¬ (digitValue A D k).Prime := by
  induction D using Nat.strong_induction_on with
  | h D ih =>
    by_cases odd : Odd D
    · exact odd_composite A D ap dp odd
    obtain ⟨d,dd⟩ := Nat.not_odd_iff_even.mp odd
    have form : D=d*2 := by omega
    obtain ⟨k,kp,ok,bad⟩ := ih d (by omega) (by omega)
    have dec : digitValue A D (k+1)=digitValue A d k := by
      unfold digitValue
      rw [form,pow_succ,←Nat.mul_assoc,Nat.mul_div_mul_right _ _ (by decide : 0 < 2)]
    exact ⟨k+1,by omega,dec ▸ ok,dec ▸ bad⟩

def Trace (H : ℕ) (V : ℕ → ℕ) : Prop :=
  ∀ i < H, V (i+1)=2*V i ∨ V (i+1)+1=2*V i ∧ (V (i+1)).Prime

private theorem window {V : ℕ → ℕ} {h k t : ℕ} (path : Trace h V) (inside : k+t ≤ h) :
    V (k+t) ≤ 2^t*V k ∧ 2^t*V k < V (k+t)+2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    have step := path (k+t) (by omega)
    rw [show k+(t+1)=k+t+1 by omega,pow_succ]
    rcases step with a|⟨a,_⟩ <;> constructor <;> nlinarith only [lo,hi,a]

/-- If the endpoint is strictly above A*2^h/D with bounded numerator error,
then the number of bit positions h is bounded independently of the path. -/
theorem bounded_trace (A D E : ℕ) (ap : 0 < A) (dp : 0 < D) :
    ∃ B, ∀ h V, Trace h V → A*2^h < D*V h → D*V h ≤ A*2^h+E → h ≤ B := by
  obtain ⟨k,kp,odd,composite⟩ := composite_any A D ap dp
  refine ⟨k+E,?_⟩
  intro h V path low high
  by_contra! beyond
  let t := h-k
  have sum : k+t=h := by dsimp [t]; omega
  have many : E < 2^t := by
    have grow : t < 2^t := Nat.lt_two_pow_self
    dsimp [t] at *; omega
  obtain ⟨upper,lower⟩ := window (k:=k) (t:=t) path sum.le
  rw [sum] at upper lower
  have split : A*2^h=(A*2^k)*2^t := by rw [←sum,pow_add]; ring
  rw [split] at low high
  have lift := Nat.mul_le_mul_left D upper
  have lo : A*2^k < D*V k := by
    by_contra! no
    have mul := Nat.mul_le_mul_right (2^t) no
    nlinarith only [low,lift,mul]
  have hi : D*V k ≤ A*2^k+D := by
    by_contra! no
    have up := Nat.mul_le_mul_right (2^t) (show A*2^k+D+1 ≤ D*V k by omega)
    have down := Nat.mul_lt_mul_of_pos_left lower dp
    nlinarith only [up,down,high,many]
  obtain ⟨l,u⟩ := cell (A:=A) (k:=k) dp
  have label : V k=digitValue A D k := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with z|z
    · have grow := Nat.mul_le_mul_left D (show V k+1 ≤ digitValue A D k by omega)
      rw [Nat.mul_add,Nat.mul_one] at grow; omega
    · have grow := Nat.mul_le_mul_left D (show digitValue A D k+1 ≤ V k by omega)
      rw [Nat.mul_add,Nat.mul_one] at grow; omega
  have hit := path (k-1) (by omega)
  rw [show k-1+1=k by omega,label] at hit
  rcases hit with even|prime
  · obtain ⟨z,hz⟩ := odd; omega
  · exact composite prime.2

/-- Telescoping a single chain of odd prime increments in the unitary
perfect equation bounds the binary exponent. -/
theorem bounded_balance (A m : ℕ) (ap : 0 < A) (mp : 0 < m) (mo : Odd m) :
    ∃ B, ∀ a H V, Trace H V → Odd (V H) →
      (2^a+1)*A*2^H=2^(a+1)*m*V H → a ≤ B := by
  obtain ⟨C,bound⟩ := bounded_trace A (2*m) (2*A) ap (by positivity)
  refine ⟨A*2^C,?_⟩
  intro a H V tr wo eq
  have dvd : 2^H ∣ 2^(a+1)*(m*V H) := by
    rw [←Nat.mul_assoc,←eq]; exact dvd_mul_left _ _
  have cancel : 2^H ∣ 2^(a+1) := ((mo.mul wo).coprime_two_left.pow_left H).dvd_of_dvd_mul_right dvd
  have hbound := Nat.le_of_dvd (by positivity : 0 < 2^(a+1)) cancel
  rw [pow_succ] at hbound eq
  have scaled : (2^a)*((2*m)*V H)=(2^a)*(A*2^H)+A*2^H := by linear_combination -eq
  have pos : 0 < A*2^H := by positivity
  have lo : A*2^H < (2*m)*V H := by
    by_contra! no
    have le := Nat.mul_le_mul_left (2^a) no
    omega
  have hi : (2*m)*V H ≤ A*2^H+2*A := by
    by_contra! no
    have lt := Nat.mul_lt_mul_of_pos_left no (by positivity : 0 < 2^a)
    have le := Nat.mul_le_mul_left A hbound
    nlinarith only [lt,le,scaled]
  have bh := bound H V tr lo hi
  have le := Nat.mul_le_mul_left (2^a) (show A*2^H+1 ≤ (2*m)*V H by omega)
  rw [Nat.mul_add,Nat.mul_one,scaled] at le
  have big : a < 2^a := Nat.lt_two_pow_self
  have finish := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide : 0 < 2) bh)
  omega

#print axioms bounded_trace
#print axioms bounded_balance
end Erdos1052.DyadicPrimePath
