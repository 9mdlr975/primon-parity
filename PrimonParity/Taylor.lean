import PrimonParity.Coefficients
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Uniform Taylor approximation for the three elementary series

The same finite exponential polynomial argument covers eta, the beta
series of the character modulo four, and the correction factor 2^(-s).
Only Taylor data at integral centres will be needed.
-/

noncomputable section
open Real Set Finset
namespace PrimonParity
open Euler

inductive Family where
  | eta
  | chi4
  | two

namespace Family

def count : Family → ℕ
  | .two => 1
  | _ => 192

def base : Family → ℕ → ℕ
  | .eta, i => 1+i
  | .chi4, i => 1+2*i
  | .two, _ => 2

def mult : Family → ℕ → ℕ
  | .two, _ => 2^192
  | _, i => weight 192 i

def value : Family → ℕ → ℝ → ℝ
  | .eta => transform 1
  | .chi4 => transform 2
  | .two => fun j => atom j 2

def coef (F : Family) (i : ℕ) : ℝ := (-1:ℝ)^i * (F.mult i / 2^192)

def poly (F : Family) (j : ℕ) (s : ℝ) :=
  ∑ i ∈ range F.count, F.coef i * atom j (F.base i) s

variable (F : Family) {i j n : ℕ} {s a : ℝ}

theorem base_range (hi : i < F.count) : 1 ≤ F.base i ∧ F.base i ≤ 384 := by
  cases F <;> simp only [count, base] at * <;> omega

theorem coef_le (i : ℕ) : |F.coef i| ≤ 1 := by
  have h : F.mult i ≤ 2^192 := by cases F; exacts [weight_le .., weight_le .., le_rfl]
  rw [coef, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
    div_le_one (by positivity)]
  exact_mod_cast h

theorem derivative (hj : j < 3) (hs : 1 < s) :
    HasDerivAt (F.value j) (F.value (j+1) s) s := by
  cases F with
  | eta => exact deriv_transform (by norm_num : (1:ℝ) ∈ Set.Icc 1 2) hj hs
  | chi4 => exact deriv_transform (by norm_num : (2:ℝ) ∈ Set.Icc 1 2) hj hs
  | two => exact atom_parameter ..

theorem error (hj : j ≤ 3) (hs : 1 ≤ s) :
    |F.value j s - F.poly j s| ≤ 4 * majorant 192 := by
  cases F with
  | eta =>
    have h := truncation_error (by norm_num : (1:ℝ) ∈ Set.Icc 1 2) hj hs (by decide : 10 ≤ 192)
    rw [approx_eq] at h
    simpa only [poly, count, coef, mult, base, value, Nat.cast_add, Nat.cast_one, mul_one] using h
  | chi4 =>
    have h := truncation_error (by norm_num : (2:ℝ) ∈ Set.Icc 1 2) hj hs (by decide : 10 ≤ 192)
    rw [approx_eq] at h
    simpa only [poly, count, coef, mult, base, value, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h
  | two =>
    have e : two.poly j s = atom j 2 s := by norm_num [poly, count, coef, mult, base]
    rw [e, value, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (majorant_nonneg _)

theorem poly_deriv (j : ℕ) (s : ℝ) : HasDerivAt (F.poly j) (F.poly (j+1) s) s :=
  HasDerivAt.fun_sum (A := fun i y => F.coef i * atom j (F.base i) y)
    (fun i _ => (atom_parameter j (F.base i) _).const_mul _)

theorem poly_iter (j n : ℕ) : iteratedDeriv n (F.poly j) = F.poly (j+n) := by
  induction n with
  | zero => rw [iteratedDeriv_zero, add_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Nat.add_succ]
    exact funext fun _ => (F.poly_deriv _ _).deriv

theorem poly_smooth (j : ℕ) (m : WithTop ℕ∞) : ContDiff ℝ m (F.poly j) := by
  unfold poly
  apply ContDiff.sum
  intro i _
  unfold atom
  fun_prop

theorem log_bound (hi : i < F.count) : log (F.base i) ≤ 6 := by
  have h : (1:ℝ) ≤ F.base i := by exact_mod_cast (F.base_range hi).1
  have h' : (F.base i : ℝ) ≤ 384 := by exact_mod_cast (F.base_range hi).2
  refine (log_le_iff_le_exp (by linarith)).mpr (h'.trans ?_)
  have d := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
  rw [← exp_nat_mul] at d
  norm_num at d
  exact le_trans (by norm_num) d

theorem poly_bound (j : ℕ) (hs : 0 ≤ s) : |F.poly j s| ≤ 192 * 6^j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range F.count, (6:ℝ)^j := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h : (1:ℝ) ≤ F.base i := by exact_mod_cast (F.base_range (mem_range.mp hi)).1
      have hl := Real.log_nonneg h
      rw [abs_mul, atom, abs_mul, abs_pow, abs_neg, abs_of_nonneg hl, abs_of_pos (exp_pos _)]
      refine (mul_le_of_le_one_left (by positivity) (F.coef_le i)).trans ?_
      refine (mul_le_of_le_one_right (by positivity) ?_).trans
        (pow_le_pow_left₀ hl (F.log_bound (mem_range.mp hi)) j)
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hl)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by cases F <;> norm_num [count]) (by positivity)

/-- Taylor polynomial in Horner-compatible coefficient order. -/
def series (F : Family) (j n : ℕ) (a s : ℝ) :=
  ∑ i ∈ range n, F.poly (j+i) a * (s-a)^i / i.factorial

def truncError (j n : ℕ) : ℝ := 192 * 6^(j+n) / (2^n * n.factorial)

theorem series_error (j : ℕ) (hn : 0 < n) (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : |s-a| ≤ 1/2) :
    |F.poly j s - F.series j n a s| ≤ truncError j n := by
  by_cases e : a = s
  · subst s
    rw [series, Finset.sum_eq_single_of_mem 0 (mem_range.mpr hn)]
    · simp only [add_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, sub_self,
        abs_zero]
      unfold truncError
      positivity
    · intro i _ hi
      simp [zero_pow hi]
  cases n with
  | zero => omega
  | succ n =>
    have t : F.series j (n+1) a s = taylorWithinEval (F.poly j) n (uIcc a s) a s := by
      rw [series, taylor_within_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc e)
        (F.poly_smooth j i).contDiffAt left_mem_uIcc, F.poly_iter, smul_eq_mul]
      ring
    obtain ⟨y,hy,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) e
      (F.poly_smooth j _).contDiffOn
    have hy' : 0 ≤ y := (le_min ha hs).trans (uIoo_subset_uIcc_self hy).1
    rw [t, h, F.poly_iter, abs_div, abs_mul, abs_pow, Nat.abs_cast, truncError]
    refine (div_le_div_of_nonneg_right (mul_le_mul (F.poly_bound _ hy')
      (pow_le_pow_left₀ (abs_nonneg _) hr _) (by positivity) (by positivity)) (by positivity)).trans ?_
    exact le_of_eq (by rw [div_pow, one_pow]; ring)

theorem uniform_error (hj : j ≤ 3) (hn : 0 < n) (ha : 0 ≤ a) (hs : 1 ≤ s) (hr : |s-a| ≤ 1/2) :
    |F.value j s - F.series j n a s| ≤ 4 * majorant 192 + truncError j n :=
  (abs_sub_le _ (F.poly j s) _).trans <| add_le_add (F.error hj hs)
    (F.series_error j hn ha (by linarith) hr)

end Family
end PrimonParity
