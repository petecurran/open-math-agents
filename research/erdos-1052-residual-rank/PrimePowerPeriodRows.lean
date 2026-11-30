import PrimePowerPeriodHead
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-! The eleven small-prime rows used for the one-exception theorem. -/
namespace Erdos1052.PrimePowerPeriodHead
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 8192

abbrev Row := ℕ × ℕ × List ℕ

def rows : List Row := [
  (2, 2048, [3, 5, 17, 257, 641, 65537]),
  (3, 2187, [3, 3, 3, 3, 3, 3, 3, 3, 7, 19, 73, 163, 487, 1459, 2593, 17497, 39367, 71119, 80191, 87211, 97687]),
  (5, 3125, [3, 11, 31, 251, 601, 1801, 4051]),
  (7, 2401, [3, 43, 127, 14407]),
  (11, 1331, [3, 23, 89, 683, 727, 2663, 117371]),
  (13, 2197, [3, 2731, 4057, 8191, 35153]),
  (17, 289, [3, 43691, 72251, 79187, 131071]),
  (19, 361, [3]),
  (23, 529, [3, 47, 17987]),
  (29, 841, [3, 59, 233, 1103, 2089, 114377]),
  (31, 961, [3])]

def partialProduct (r : Row) : ℚ := r.2.2.toFinset.prod (fun q => 1 + 1/(q : ℚ))
def cap (b : ℕ) : ℚ := if b = 2 then 1712810/1000000 else if b = 3 then 1650573/1000000 else 32/21
def correction (d : ℕ) : ℚ := 15/4096 + 2*(d : ℚ)/(17*131072)
def rest (r : Row) : ℕ := (2^(2*r.2.1)-1)/r.2.2.prod

private theorem entries : ∀ r ∈ rows,
    2^(2*r.2.1)-1 = r.2.2.prod * rest r ∧
    partialProduct r < cap r.1 * (1-correction r.2.1) := by decide +kernel

private theorem row_primes (r : Row) (mem : r ∈ rows) : ∀ q ∈ r.2.2, Nat.Prime q := by
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [List.forall_mem_cons]

private theorem coprime : (rows.map rest).prod.Coprime (block 0 17) := by decide +kernel

theorem certified (r : Row) (mem : r ∈ rows) :
    (∀ q < 2^17, Nat.Prime q → q ∣ 2^(2*r.2.1)-1 → q ∈ r.2.2) ∧
    partialProduct r < cap r.1 * (1-correction r.2.1) := by
  obtain ⟨eq,ratio⟩ := entries r mem
  refine ⟨fun q small prime dvd => cover r.2.2 prime small eq ?_ (row_primes r mem) dvd,ratio⟩
  exact coprime.coprime_dvd_left (List.dvd_prod (List.mem_map.mpr ⟨r,mem,rfl⟩))

#print axioms certified
end Erdos1052.PrimePowerPeriodHead
