import PrimonParity.EulerTransform

/-!
# Integer weights for the Euler approximation

`weight K n` counts the outcomes of K fair coin tosses with more than n
heads. Its recurrence avoids any floating-point binomial coefficients.
-/

noncomputable section
open Real Finset
namespace PrimonParity.Euler

/-- A cumulative Pascal triangle, with entries outside the triangle set to zero. -/
def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, i => weight k i + if i = 0 then 2^k else weight k (i-1)

theorem weight_le (K n : ℕ) : weight K n ≤ 2 ^ K := by
  induction K generalizing n with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, pow_succ, mul_two]
    exact Nat.add_le_add (ih n) (by split; exact le_rfl; exact ih _)

theorem weight_zero {K n : ℕ} (h : K ≤ n) : weight K n = 0 := by
  induction K generalizing n with
  | zero => rfl
  | succ k ih => rw [weight, ite_eq_right (by omega), ih (by omega), ih (by omega), zero_add]

private theorem approx_rec (d : ℝ) (j K : ℕ) (x s : ℝ) :
    approx d j (K+1) x s =
      (atom j x s + approx d j K x s - approx d j K (x+d) s) / 2 := by
  induction K with
  | zero => simp [approx, fd]
  | succ K ih =>
    have e (k : ℕ) (y : ℝ) : approx d j (k+1) y s =
        approx d j k y s + fd d j k y s / 2^(k+1) := sum_range_succ _ _
    rw [e (K+1), e K, e K (x+d), fd, pow_succ (2:ℝ) (K+1)]
    rw [e K] at ih
    linear_combination ih

private def raw (d : ℝ) (j K : ℕ) (x s : ℝ) :=
  ∑ i ∈ range K, (-1:ℝ)^i * weight K i * atom j (x + i*d) s

private theorem raw_rec (d : ℝ) (j K : ℕ) (x s : ℝ) :
    raw d j (K+1) x s = raw d j K x s + (2^K * atom j x s - raw d j K (x+d) s) := by
  unfold raw
  simp only [weight.eq_2, Nat.cast_add, mul_add, add_mul]
  rw [Finset.sum_add_distrib, sum_range_succ, weight_zero (le_refl K), Nat.cast_zero, mul_zero,
    zero_mul, add_zero, sum_range_succ']
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, Nat.cast_zero,
    zero_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat, one_mul]
  congr 1
  rw [sub_eq_neg_add, ← Finset.sum_neg_distrib]
  refine congrArg (· + _) <| sum_congr rfl fun i _ => ?_
  rw [pow_succ, Nat.cast_add, Nat.cast_one,
    show x + (i+1 : ℝ)*d = x+d + i*d by ring]
  ring

theorem approx_eq (d : ℝ) (j K : ℕ) (x s : ℝ) :
    approx d j K x s = ∑ i ∈ range K, (-1:ℝ)^i * (weight K i / 2^K) * atom j (x+i*d) s := by
  have e (k : ℕ) (y : ℝ) : approx d j k y s = raw d j k y s / 2^k := by
    induction k generalizing y with
    | zero => simp [approx, raw]
    | succ k ih =>
      rw [approx_rec, raw_rec, ih, ih, pow_succ]
      field_simp
      ring
  rw [e, raw, div_eq_mul_inv, Finset.sum_mul]
  exact sum_congr rfl fun i _ => by ring

end PrimonParity.Euler
