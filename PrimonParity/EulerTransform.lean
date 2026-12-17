import PrimonParity.Differences
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

/-!
# Euler acceleration, with a uniform geometric tail

For d = 1 the transform gives Dirichlet eta. For d = 2 it gives the
Dirichlet beta series. The differentiated truncations have a single common
error bound on the full closed ray starting at one.
-/

noncomputable section
open Real Filter Set Topology Finset
namespace PrimonParity.Euler

def row (d : ℝ) (j k : ℕ) (s : ℝ) := fd d j k 1 s / 2^(k+1)

def transform (d : ℝ) (j : ℕ) (s : ℝ) := ∑' k, row d j k s

def majorant (k : ℕ) := (1 + 5*(k:ℝ))^3 / 2^(k+1)

def approx (d : ℝ) (j K : ℕ) (x s : ℝ) :=
  ∑ k ∈ range K, fd d j k x s / 2^(k+1)

variable {s d : ℝ} {k j K : ℕ}

theorem majorant_nonneg (k : ℕ) : 0 ≤ majorant k := by unfold majorant; positivity

theorem next_le (hk : 10 ≤ k) : majorant (k+1) ≤ majorant k * (3/4) := by
  have h : 10 ≤ (k:ℝ) := by exact_mod_cast hk
  have p := pow_le_pow_left₀ (by positivity) (show (1:ℝ)+5*(k+1) ≤ (11/10)*(1+5*k) by linarith) 3
  unfold majorant
  rw [pow_succ (2:ℝ) (k+1)]
  push_cast
  rw [mul_pow] at p
  field_simp
  nlinarith [show 0 ≤ (1 + 5*(k:ℝ))^3 by positivity]

theorem majorant_le (h : 10 ≤ K) (n : ℕ) :
    majorant (n+K) ≤ majorant K * (3/4)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, pow_succ, ← mul_assoc]
    exact (next_le (by omega : 10 ≤ n+K)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem majorant_summable : Summable majorant := by
  rw [← summable_nat_add_iff 10]
  exact .of_nonneg_of_le (fun _ => majorant_nonneg _) (majorant_le le_rfl)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left _)

theorem row_bound (hd : d ∈ Icc (1:ℝ) 2) (hj : j ≤ 3) (hs : 1 ≤ s) (k : ℕ) :
    ‖row d j k s‖ ≤ majorant k := by
  rw [row, norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ)<2^(k+1)), majorant]
  exact div_le_div_of_nonneg_right (uniform_bound (zero_le_one.trans hd.1) hd.2 k hs hj)
    (by positivity)

theorem summable (hd : d ∈ Icc (1:ℝ) 2) (hj : j ≤ 3) (hs : 1 ≤ s) :
    Summable (fun k => row d j k s) :=
  .of_norm_bounded majorant_summable (row_bound hd hj hs)

theorem deriv_transform (hd : d ∈ Icc (1:ℝ) 2) (hj : j < 3) (hs : 1 < s) :
    HasDerivAt (transform d j) (transform d (j+1) s) s := by
  exact hasDerivAt_tsum_of_isPreconnected (g := row d j) (g' := row d (j+1)) majorant_summable
    isOpen_Ioi isPreconnected_Ioi (fun n t _ => (parameter d j n 1 t).div_const _)
    (fun n _ he => row_bound hd hj (le_of_lt he) n) (mem_Ioi.mpr hs)
    (summable hd hj.le hs.le) (mem_Ioi.mpr hs)

theorem truncation_error (hd : d ∈ Icc (1:ℝ) 2) (hj : j ≤ 3) (hs : 1 ≤ s) (hK : 10 ≤ K) :
    |transform d j s - approx d j K 1 s| ≤ 4 * majorant K := by
  have a := summable hd hj hs
  unfold transform approx
  rw [← a.sum_add_tsum_nat_add K]
  change |(∑ k ∈ range K, row d j k s) + _ - (∑ k ∈ range K, row d j k s)| ≤ _
  rw [add_sub_cancel_left, ← Real.norm_eq_abs]
  have t := ((summable_nat_add_iff K).mpr a).norm
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left (majorant K)
  refine (norm_tsum_le_tsum_norm t).trans ((t.tsum_le_tsum (fun n =>
    (row_bound hd hj hs (n+K)).trans (majorant_le hK n)) g).trans ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  exact le_of_eq (by ring)

private def alternating (d : ℝ) (k : ℕ) (s : ℝ) (n : ℕ) :=
  (-1:ℝ)^n * fd d 0 k (1 + n*d) s

private theorem alt_bound (hd : d ∈ Icc (1:ℝ) 2) (hs : 1 < s) (k n : ℕ) :
    ‖alternating d k s n‖ ≤ ((↑(n+1 : ℕ) : ℝ)^(-s)) := by
  have h₀ := zero_le_one.trans hd.1
  have a : (0:ℝ) < 1 + n*d := by positivity
  have b := zero_le_one.trans hs.le
  rw [alternating, norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (zero_nonneg h₀ _ a b)]
  refine (zero_le_atom h₀ _ a b).trans ?_
  rw [atom, pow_zero, one_mul, mul_comm (-s), ← rpow_def_of_pos a]
  exact rpow_le_rpow_of_nonpos (by positivity) (by push_cast; nlinarith [hd.1]) (by linarith)

private theorem alt_majorant (hs : 1 < s) :
    Summable (fun n : ℕ => ((↑(n+1 : ℕ) : ℝ)^(-s))) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (neg_lt_neg hs))

private theorem alt_sum (hd : d ∈ Icc (1:ℝ) 2) (hs : 1 < s) (k : ℕ) :
    Summable (alternating d k s) :=
  .of_norm_bounded (alt_majorant hs) (alt_bound hd hs k)

private theorem alt_step (hd : d ∈ Icc (1:ℝ) 2) (hs : 1 < s) (k : ℕ) :
    (∑' n, alternating d (k+1) s n) = 2 * (∑' n, alternating d k s n) - fd d 0 k 1 s := by
  have a := alt_sum hd hs k
  have e (n : ℕ) : alternating d (k+1) s n =
      alternating d k s n + alternating d k s (n+1) := by
    simp only [alternating, fd, pow_succ, Nat.cast_add, Nat.cast_one]
    rw [show 1 + (n+1:ℝ)*d = 1 + n*d + d by ring]
    ring
  simp_rw [e]
  rw [a.tsum_add ((summable_nat_add_iff 1).mpr a)]
  have g := a.tsum_eq_zero_add
  simp only [alternating, pow_zero, Nat.cast_zero, zero_mul, one_mul, add_zero] at g ⊢
  linarith

private theorem alt_remainder (hd : d ∈ Icc (1:ℝ) 2) (hs : 1 < s) (k : ℕ) :
    (∑' n, alternating d 0 s n) = (∑ i ∈ range k, row d 0 i s) +
      (∑' n, alternating d k s n) / 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, alt_step hd hs k, row, pow_succ]
    linear_combination ih

/-- Euler's transformation, identified with the ordinary absolutely convergent series. -/
theorem transform_series (hd : d ∈ Icc (1:ℝ) 2) (hs : 1 < s) :
    transform d 0 s = ∑' n : ℕ, (-1:ℝ)^n * (1 + n*d)^(-s) := by
  have h₀ := zero_le_one.trans hd.1
  have H := (summable hd (by decide : 0 ≤ 3) hs.le).hasSum.tendsto_sum_nat
  have he : Tendsto (fun k => (∑ i ∈ range k, row d 0 i s)) atTop
      (𝓝 (∑' n, alternating d 0 s n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have t : Tendsto (fun k : ℕ => (1/2:ℝ)^k * ∑' n : ℕ, (↑(n+1 : ℕ) : ℝ)^(-s))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_const (∑' n : ℕ, (↑(n+1 : ℕ) : ℝ)^(-s))
    apply squeeze_zero (fun _ => norm_nonneg _) _ t
    intro k
    rw [alt_remainder hd hs k, sub_add_cancel_left, norm_neg, norm_div, Real.norm_eq_abs (2^k),
      abs_of_pos (by positivity), div_pow, one_pow, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm (alt_sum hd hs k).norm).trans
      ((alt_sum hd hs k).norm.tsum_le_tsum (alt_bound hd hs k) (alt_majorant hs))) (by positivity)
  refine (tendsto_nhds_unique H he).trans (tsum_congr fun n => ?_)
  rw [alternating, fd, atom, pow_zero, one_mul, mul_comm (-s),
    ← rpow_def_of_pos (by positivity : (0:ℝ)<1+n*d)]

end PrimonParity.Euler
