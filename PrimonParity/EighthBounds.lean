import PrimonParity.DirichletBound
import PrimonParity.IntervalBounds
import Mathlib.Data.Nat.Sqrt

/-!
# Exact eighth-grid evaluations

Three integer square roots suffice to enclose every Boltzmann factor
at the rational arguments used for the real quadratic field.
-/

namespace PrimonParity.RealQuadratic

open Fixed Real

def root8 (n : ℕ) := (den^8 / n).sqrt.sqrt.sqrt

theorem root8_bounds {n : ℕ} (hn : 0 < n) :
    (root8 n)^8 * n ≤ den^8 ∧ den^8 < (root8 n + 1)^8 * n := by
  rw [← Nat.le_div_iff_mul_le hn, ← Nat.div_lt_iff_lt_mul hn]
  have h := Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (le_refl (root8 n))))
  have l := Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self (root8 n))))
  rw [← pow_mul, ← pow_mul] at h l
  exact ⟨h,l⟩

theorem root8_valid {n : ℕ} (hn : 0 < n) :
    let r := (den:ℝ) * exp (-(1/8) * log n)
    (root8 n : ℝ) ≤ r ∧ r ≤ root8 n + 1 := by
  have p : (0:ℝ)< n := by exact_mod_cast hn
  have e : ((den:ℝ) * exp (-(1/8) * log n))^8 * n = (den:ℝ)^8 := by
    rw [mul_pow, ← exp_nat_mul, show (↑(8:ℕ):ℝ) * (-(1/8) * log n) = -log n by push_cast; ring,
      exp_neg, exp_log p]
    field_simp
  have h := root8_bounds hn
  dsimp only
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (8:ℕ) ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_right _ p
    rw [e]
    exact_mod_cast h.1
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (8:ℕ) ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_right _ p
    rw [e]
    exact_mod_cast h.2.le

def rounded (j k l r : ℕ) := den * l^j * r^k / den^(j+k)

def magnitude (n j k : ℕ) : Box :=
  ⟨rounded j k (logLo n) (root8 n), (rounded j k (logHi n) (root8 n + 1) : ℤ) + 1⟩

theorem magnitude_valid {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    Holds (magnitude n j k) (envelope j (k/8) n) := by
  have h := root8_valid hn
  have a := log_bounds hn
  have d := den_pos
  have dr := den_real
  have hn' := log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have E : (den:ℝ) * envelope j (k/8) n =
      den * (den * log n)^j * (den * exp (-(1/8)*log n))^k / (den:ℝ)^(j+k) := by
    rw [envelope, mul_pow, mul_pow, ← exp_nat_mul,
      show (k:ℝ) * (-(1/8) * log n) = -(k/8:ℝ) * log n by ring, pow_add]
    field_simp
  unfold Holds magnitude rounded
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, E]
  constructor
  · apply (div_bounds _ (pow_pos d (j+k))).1.trans
    simp only [Nat.cast_mul, Nat.cast_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) a.1 j) dr.le)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.1 k) (by positivity) (by positivity)) (by positivity)
  · apply le_trans _ (div_bounds _ (pow_pos d (j+k))).2
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a.2 j) dr.le)
      (pow_le_pow_left₀ (by positivity) h.2 k) (by positivity) (by positivity)) (by positivity)

def termBox (i j k : ℕ) : Box :=
  let c := chi (i+1)
  if c = 0 then Box.integer 0 else
  if c = (-1:ℤ)^j then magnitude (i+1) j k else (magnitude (i+1) j k).neg

theorem termBox_valid (i j k : ℕ) :
    Holds (termBox i j k) (symbol.summand j i (k/8)) := by
  have e : symbol.summand j i (k/8) =
      ((chi (i+1) * (-1)^j : ℤ) : ℝ) * envelope j (k/8) (↑(i+1:ℕ)) := by
    change (chi (i+1):ℝ) * Euler.atom j (i+1) (k/8) = _
    rw [Euler.atom, envelope]
    push_cast
    ring
  have h : (-1:ℤ)^j = 1 ∨ (-1:ℤ)^j = -1 := by
    rcases Nat.even_or_odd j with g|g
    · exact Or.inl g.neg_one_pow
    · exact Or.inr g.neg_one_pow
  have V : chi (i+1) = 0 ∨ chi (i+1) = 1 ∨ chi (i+1) = -1 := symbol.values _
  rw [e, termBox]
  have a := magnitude_valid (Nat.succ_pos i) j k
  rw [Nat.cast_succ] at a
  rcases V with v|v|v <;> rcases h with H|H <;>
    simp only [v, H] <;> norm_num <;> first | exact Holds.zero | exact a | exact a.neg

end PrimonParity.RealQuadratic
