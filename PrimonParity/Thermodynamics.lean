import PrimonParity.Defs

/-!
# Cancellation, heat capacity and the first law
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity
open Statistics

variable {Z m : ℝ → ℝ} {x p q : ℝ}

theorem logRatio_near (h : Regular Z x) (a : Statistics) :
    logRatio (sectors Z a) =ᶠ[𝓝 x] contrast (orderParam Z) := by
  filter_upwards [((h.unprojected a).cont.eventually_ne (h.total_pos a).ne'),
    h.mass.cont.eventually (lt_mem_nhds h.mass_pos),
    h.mass.cont.eventually (gt_mem_nhds h.lt)] with y hy h₀ h₁
  change 0 < orderParam Z y at h₀
  change orderParam Z y < 1 at h₁
  have d : total Z a y / 2 ≠ 0 := div_ne_zero hy (by norm_num)
  simp only [logRatio, diff, logZ, sectors, contrast]
  rw [log_mul d (by linarith), log_mul d (by linarith)]
  ring

theorem logRatio_eq (h : Regular Z x) (a : Statistics) :
    logRatio (sectors Z a) x = 2 * artanh (orderParam Z x) := by
  rw [(logRatio_near h a).eq_of_nhds, contrast, Real.artanh_eq_half_log
    ⟨by linarith [h.mass_pos], h.lt.le⟩, Real.log_div (by linarith [h.mass_pos])
    (sub_pos.mpr h.lt).ne']
  ring

theorem logRatio_coth (h : Regular Z x) (a : Statistics) :
    logRatio (sectors Z a) x =
      log (cosh (potential Z x / 2) / sinh (potential Z x / 2)) := by
  rw [(logRatio_near h a).eq_of_nhds, contrast, ← Real.log_div (by linarith [h.mass_pos])
    (sub_pos.mpr h.lt).ne', ← exp_neg_potential h, Real.cosh_eq, Real.sinh_eq]
  congr 1
  have e := Real.exp_pos (-(potential Z x / 2))
  rw [show -potential Z x = -(potential Z x / 2) + -(potential Z x / 2) by ring, exp_add]
  rw [show exp (potential Z x / 2) = (exp (-(potential Z x / 2)))⁻¹ by
    rw [exp_neg, inv_inv]]
  simp only [div_div_div_cancel_right₀ (show (2:ℝ) ≠ 0 by norm_num)]
  symm
  rw [← mul_div_mul_left _ _ e.ne', mul_add, mul_sub, mul_inv_cancel₀ e.ne']

theorem deltaF_eq (h : Regular Z x) (a : Statistics) :
    deltaF (sectors Z a) x = -contrast (orderParam Z) x / x := by
  rw [← (logRatio_near h a).eq_of_nhds]
  simp only [deltaF, diff, freeEnergy, logRatio]
  ring

theorem deltaU_eq (h : Regular Z x) (a : Statistics) :
    deltaU (sectors Z a) x = -deriv (contrast (orderParam Z)) x := by
  rw [← (logRatio_near h a).deriv_eq]
  change _ = -deriv (fun t => logZ (sectors Z a).plus t - logZ (sectors Z a).minus t) x
  rw [((h.logPlus a).jet.first.fun_sub (h.logMinus a).jet.first).deriv]
  simp only [deltaU, diff, energy]
  ring

theorem deltaS_eq (h : Regular Z x) (a : Statistics) :
    deltaS (sectors Z a) x = contrast (orderParam Z) x + x * deltaU (sectors Z a) x := by
  rw [← (logRatio_near h a).eq_of_nhds]
  simp only [deltaS, deltaU, diff, entropy, logRatio]
  ring

theorem deltaC_eq (h : Regular Z x) (a : Statistics) :
    deltaC (sectors Z a) x = x ^ 2 * deriv (deriv (contrast (orderParam Z))) x := by
  rw [← (logRatio_near h a).deriv.deriv_eq]
  change _ = x ^ 2 * deriv (deriv (fun t => logZ (sectors Z a).plus t - logZ (sectors Z a).minus t)) x
  rw [((h.logPlus a).jet.sub (h.logMinus a).jet).second.deriv]
  simp only [deltaC, diff, capacity]
  ring

/-- Exact canonical difference invariance. -/
theorem parity_invariance (h : Regular Z x) :
    deltaF (sectors Z boson) x = deltaF (sectors Z fermion) x ∧
    deltaU (sectors Z boson) x = deltaU (sectors Z fermion) x ∧
    deltaS (sectors Z boson) x = deltaS (sectors Z fermion) x ∧
    deltaC (sectors Z boson) x = deltaC (sectors Z fermion) x := by
  simp only [deltaF_eq h, deltaS_eq h, deltaU_eq h, deltaC_eq h, and_self]

def curvature (m p q : ℝ) := 2 * (q * (1 - m ^ 2) + 2 * m * p ^ 2) / (1 - m ^ 2) ^ 2

theorem contrast_jet (h : HasD2 m x p q) (h₀ : 0 < m x) (h₁ : m x < 1) :
    HasD2 (contrast m) x (2 * p / (1 - m x ^ 2)) (curvature (m x) p q) := by
  have a : 1 + m x ≠ 0 := by linarith
  have b : 1 - m x ≠ 0 := by linarith
  have e : 1 - m x ^ 2 = (1 + m x) * (1 - m x) := by ring
  have d := (((HasD2.const x 1).add h).log a).sub (((HasD2.const x 1).sub h).log b)
  refine d.convert ?_ ?_
  · rw [e]
    field_simp
    ring
  · rw [curvature, e]
    field_simp
    ring

theorem deltaC_jet (h : Regular Z x) (a : Statistics) (d : HasD2 (orderParam Z) x p q) :
    deltaC (sectors Z a) x = x ^ 2 * curvature (orderParam Z x) p q := by
  rw [deltaC_eq h, (contrast_jet d h.mass_pos h.lt).second.deriv]

theorem energy_deriv {T : ℝ} (ht : T ≠ 0) (h : TwiceDiff (logZ Z) T⁻¹) :
    HasDerivAt (atTemp (energy Z)) (capacity Z T⁻¹) T := by
  have d := h.jet.second.neg.comp T (hasDerivAt_inv ht)
  simpa only [atTemp, energy, capacity, inv_pow, div_eq_mul_inv, neg_mul_neg, mul_comm, one_mul,
    neg_mul, mul_neg, neg_neg, neg_div, Pi.neg_def, Function.comp_def] using! d

theorem entropy_deriv {T : ℝ} (ht : T ≠ 0) (h : TwiceDiff (logZ Z) T⁻¹) :
    HasDerivAt (atTemp (entropy Z)) (capacity Z T⁻¹ / T) T := by
  have d := (h.jet.first.comp T (hasDerivAt_inv ht)).fun_add
    ((hasDerivAt_inv ht).fun_mul (energy_deriv ht h))
  change HasDerivAt (atTemp (entropy Z)) _ T at d
  convert d using 1
  simp only [atTemp, energy]
  ring

theorem first_law {T : ℝ} (ht : T ≠ 0) (h : Regular Z T⁻¹) (a : Statistics) :
    HasDerivAt (atTemp (deltaU (sectors Z a))) (deltaC (sectors Z a) T⁻¹) T ∧
    HasDerivAt (atTemp (deltaS (sectors Z a))) (deltaC (sectors Z a) T⁻¹ / T) T := by
  refine ⟨(energy_deriv ht (h.logPlus a)).fun_sub (energy_deriv ht (h.logMinus a)), ?_⟩
  rw [deltaC, diff, sub_div]
  exact (entropy_deriv ht (h.logPlus a)).fun_sub (entropy_deriv ht (h.logMinus a))

end PrimonParity
