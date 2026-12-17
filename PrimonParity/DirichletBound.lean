import PrimonParity.Twist

/-!
# A uniform Dirichlet tail for the discriminant 3352 example

Summation by parts starts at an exact zero of the character sum. This
keeps the constant at 28, independently of the derivative order.
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity

theorem dirichlet_error {u w : ℕ → ℝ} {l C : ℝ} {N : ℕ}
    (hs : HasSum (fun i => u i * w i) l)
    (hz : ∑ i ∈ Finset.range N, u i = 0)
    (h : ∀ n, |∑ i ∈ Finset.range n, u i| ≤ C)
    (hw : ∀ n ≥ N, 0 ≤ w n) (hd : ∀ n ≥ N, w (n+1) ≤ w n) :
    |l - ∑ i ∈ Finset.range N, u i * w i| ≤ C * w N := by
  let p n := ∑ i ∈ Finset.range n, u i
  let q n := ∑ i ∈ Finset.range n, u i * w i
  have e (n) (hn : N ≤ n) : |q n - q N - p n * w n| ≤ C * (w N - w n) := by
    induction n, hn using Nat.le_induction with
    | base => simp [p, hz]
    | succ n hN ih =>
      have E : q (n+1) - q N - p (n+1) * w (n+1) =
          q n - q N - p n * w n + p (n+1)*(w n - w (n+1)) := by
        unfold p q
        rw [Finset.sum_range_succ, Finset.sum_range_succ u]
        ring
      rw [E]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hd n hN))]
      refine (add_le_add ih (mul_le_mul_of_nonneg_right (h (n+1))
        (sub_nonneg.mpr (hd n hN)))).trans ?_
      exact le_of_eq (by ring)
  apply le_of_tendsto (hs.tendsto_sum_nat.sub_const (q N)).abs
  filter_upwards [eventually_ge_atTop N] with n hn
  change |q n - q N| ≤ _
  rw [← sub_add_cancel (q n - q N) (p n * w n)]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (hw n hn)]
  refine (add_le_add (e n hn) (mul_le_mul_of_nonneg_right (h n) (hw n hn))).trans ?_
  exact le_of_eq (by ring)

namespace RealQuadratic

def envelope (j : ℕ) (s x : ℝ) := log x ^ j * exp (-s * log x)

private theorem log_three_le {x : ℝ} (hx : 27 ≤ x) : 3 ≤ log x := by
  rw [le_log_iff_exp_le (by linarith)]
  have e := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 3
  rw [← exp_nat_mul] at e
  norm_num at e
  exact e.trans hx

theorem envelope_anti {s : ℝ} {j : ℕ} (hs : 1 < s) (hj : j ≤ 3) :
    AntitoneOn (envelope j s) (Set.Ici 27) := by
  have D (x : ℝ) (hx : 27 ≤ x) :=
    ((Real.hasDerivAt_log (by linarith : x ≠ 0)).pow j).fun_mul
      (((Real.hasDerivAt_log (by linarith : x ≠ 0)).const_mul (-s)).exp)
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun x hx => (D x hx).continuousAt.continuousWithinAt)
    (fun x hx => (D x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have h : 27 ≤ x := interior_subset hx
  have hl := log_three_le h
  have he : (j:ℝ) ≤ s * log x :=
    (show (j:ℝ) ≤ 3 by exact_mod_cast hj).trans
      (hl.trans (le_mul_of_one_le_left (by linarith) hs.le))
  have d := (D x h).deriv
  simp only [Pi.pow_apply] at d
  unfold envelope
  rw [d]
  have hp : 0 < x := by linarith
  have h₀ : 0 < log x := by linarith
  have e : (j:ℝ) * log x^(j-1) ≤ s * log x^j := by
    cases j with
    | zero => simp; linarith
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ' (log x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right he (by positivity)
  linarith only [mul_le_mul_of_nonneg_right e
    (show 0 ≤ x⁻¹ * exp (-s * log x) by positivity)]

theorem moment_error {s : ℝ} {j : ℕ} (hs : 1 < s) (hj : j ≤ 3) :
    |symbol.Lmoment j s - ∑ i ∈ Finset.range 1676, symbol.summand j i s| ≤
      28 * envelope j s 1677 := by
  let u := fun i => (-1:ℝ)^j * chi (i+1)
  let w := fun i : ℕ => envelope j s (i+1)
  have e (i : ℕ) : u i * w i = symbol.summand j i s := by
    change (-1:ℝ)^j * chi (i+1) * envelope j s (i+1) = (chi (i+1):ℝ) * Euler.atom j (i+1) s
    rw [envelope, Euler.atom]
    ring
  have p (n : ℕ) : ∑ i ∈ Finset.range n, u i = (-1:ℝ)^j * subtotal 0 n := by
    simp only [subtotal, Nat.zero_add, Int.cast_sum, Finset.mul_sum, u]
  have E : HasSum (fun i => u i * w i) (symbol.Lmoment j s) :=
    (symbol.sum_moment j hs).hasSum.congr_fun e
  have z : ∑ i ∈ Finset.range 1676, u i = 0 := by rw [p, half_zero, Int.cast_zero, mul_zero]
  have H (n) : |∑ i ∈ Finset.range n, u i| ≤ 28 := by
    rw [p, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact_mod_cast subtotal_bound n
  have h (n : ℕ) (hn : 1676 ≤ n) : 27 ≤ (n:ℝ)+1 := by
    have : (1676:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have pos (n) (hn : 1676 ≤ n) : 0 ≤ w n :=
    mul_nonneg (pow_nonneg (le_trans (by norm_num) (log_three_le (h n hn))) _) (exp_pos _).le
  have le (n) (hn : 1676 ≤ n) : w (n+1) ≤ w n :=
    envelope_anti hs hj (h n hn) (h (n+1) (by omega)) (by push_cast; linarith)
  have g := dirichlet_error E z H pos le
  simp_rw [e] at g
  rw [show w 1676 = envelope j s 1677 by unfold w; norm_num] at g
  exact g

end RealQuadratic
end PrimonParity
