import PrimonParity.Thermodynamics

/-!
# The universal sign criterion

Write `u = -log m`, so the logarithm of the even to odd ratio is
`log (coth (u/2))`. Its curvature changes sign with `coth(u) u'² - u''`.
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity

def coth (u : ℝ) := cosh u / sinh u

def test (u : ℝ → ℝ) (x : ℝ) :=
  coth (u x) * deriv u x ^ 2 - deriv (deriv u) x

variable {Z : ℝ → ℝ} {x p q : ℝ}

theorem mass_jet_of_potential (h : Regular Z x) (d : HasD2 (potential Z) x p q) :
    HasD2 (orderParam Z) x (orderParam Z x * -p) (orderParam Z x * (p ^ 2 - q)) := by
  have D := d.neg.exp
  rw [exp_neg_potential h, neg_sq, ← sub_eq_add_neg] at D
  apply D.congr
  filter_upwards [h.mass.cont.eventually (lt_mem_nhds h.mass_pos)] with y hy
  change 0 < orderParam Z y at hy
  rw [potential, neg_neg, exp_log hy]

theorem sinh_potential (h : Regular Z x) :
    sinh (potential Z x) = (1 - orderParam Z x ^ 2) / (2 * orderParam Z x) := by
  rw [sinh_eq, show exp (potential Z x) = (orderParam Z x)⁻¹ by
    rw [← exp_neg_potential h, exp_neg, inv_inv], exp_neg_potential h]
  have := h.mass_pos
  field_simp

theorem sinh_potential_pos (h : Regular Z x) : 0 < sinh (potential Z x) := by
  rw [sinh_potential h]
  exact div_pos (sub_pos.mpr (pow_lt_one₀ h.mass_pos.le h.lt (by decide)))
    (mul_pos (by norm_num) h.mass_pos)

theorem coth_potential (h : Regular Z x) :
    coth (potential Z x) = (1 + orderParam Z x ^ 2) / (1 - orderParam Z x ^ 2) := by
  have hm := h.mass_pos
  have d := sub_pos.mpr (pow_lt_one₀ hm.le h.lt (show (2:ℕ) ≠ 0 by decide))
  rw [coth, sinh_potential h, cosh_eq, show exp (potential Z x) = (orderParam Z x)⁻¹ by
    rw [← exp_neg_potential h, exp_neg, inv_inv], exp_neg_potential h]
  field_simp

/-- Exact formula including the positive scale factor. -/
theorem universal_criterion (h : Regular Z x) (a : Statistics) :
    deltaC (sectors Z a) x = x ^ 2 / sinh (potential Z x) * test (potential Z) x := by
  rw [deltaC_jet h a (mass_jet_of_potential h h.pot.jet), test, curvature,
    coth_potential h, sinh_potential h]
  have hm := h.mass_pos
  have d := sub_pos.mpr (pow_lt_one₀ hm.le h.lt (show (2:ℕ) ≠ 0 by decide))
  field_simp
  ring

theorem universal_sign (h : Regular Z x) (hx : 0 < x) (a : Statistics) :
    SignType.sign (deltaC (sectors Z a) x) = SignType.sign (test (potential Z) x) := by
  rw [universal_criterion h, sign_mul, sign_pos (div_pos (pow_pos hx 2) (sinh_potential_pos h)),
    one_mul]

theorem test_neg_iff (h : Regular Z x) (hx : 0 < x) (a : Statistics) :
    test (potential Z) x < 0 ↔ deltaC (sectors Z a) x < 0 := by
  rw [universal_criterion h]
  have d := div_pos (pow_pos hx 2) (sinh_potential_pos h)
  exact ⟨mul_neg_of_pos_of_neg d, fun hn => lt_of_not_ge fun he => hn.not_ge (mul_nonneg d.le he)⟩

end PrimonParity
