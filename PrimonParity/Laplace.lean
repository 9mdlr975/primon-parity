import PrimonParity.Calculus
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Positive discrete Laplace transforms

Weights and levels may have multiplicities and need not be integral. An
arbitrarily small shift into the half-line of convergence absorbs each
additional energy factor from differentiation.
-/

noncomputable section
open Filter Set Topology Real
namespace PrimonParity

/-- The shape assumptions used to differentiate a simple-pole asymptotic. -/
structure PoleShape (Z : ℝ → ℝ) (c : ℝ) : Prop where
  jet : ∀ {x}, c < x → HasD2 Z x (deriv Z x) (deriv (deriv Z) x)
  cont : ∀ {x}, c < x → ContinuousAt (deriv (deriv Z)) x
  first : MonotoneOn (deriv Z) (Ioi c)
  second : AntitoneOn (deriv (deriv Z)) (Ioi c)

/-- A discrete positive measure on nonnegative energies. -/
structure Spectrum (ι : Type*) (c : ℝ) where
  level : ι → ℝ
  weight : ι → ℝ
  level_nn : ∀ i, 0 ≤ level i
  weight_nn : ∀ i, 0 ≤ weight i
  convergence : ∀ {b}, c < b → Summable (fun i => weight i * exp (-b * level i))

namespace Spectrum

variable {ι : Type*} {c x y : ℝ} (S : Spectrum ι c)

def term (n : ℕ) (b : ℝ) (i : ι) :=
  S.weight i * S.level i ^ n * exp (-b * S.level i)

def moment (n : ℕ) (b : ℝ) := ∑' i, S.term n b i

theorem term_nn (n : ℕ) (b : ℝ) (i : ι) : 0 ≤ S.term n b i :=
  mul_nonneg (mul_nonneg (S.weight_nn i) (pow_nonneg (S.level_nn i) n)) (exp_pos _).le

theorem term_anti (n : ℕ) (i : ι) (h : x ≤ y) : S.term n y i ≤ S.term n x i :=
  mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (S.level_nn i)))
    (mul_nonneg (S.weight_nn i) (pow_nonneg (S.level_nn i) n))

theorem moment_nn (n : ℕ) (b : ℝ) : 0 ≤ S.moment n b := tsum_nonneg (S.term_nn n b)

theorem summable (n : ℕ) (hx : c < x) : Summable (S.term n x) := by
  induction n generalizing x with
  | zero =>
    unfold term
    simpa using S.convergence hx
  | succ n ih =>
    obtain ⟨y,hy,hyx⟩ := exists_between hx
    refine .of_nonneg_of_le (S.term_nn _ _) (fun i => ?_) ((ih hy).mul_left ((x-y)⁻¹))
    have hc : S.level i * exp (-x * S.level i) ≤ (x-y)⁻¹ * exp (-y * S.level i) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (by linarith : 0 < x-y)]
      calc
        _ = (x-y) * S.level i * exp (-x * S.level i) := by ring
        _ ≤ exp ((x-y) * S.level i) * exp (-x * S.level i) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((x-y) * S.level i)]) (exp_pos _).le
        _ = _ := by rw [← exp_add]; ring_nf
    unfold term
    rw [pow_succ]
    convert mul_le_mul_of_nonneg_left hc
      (mul_nonneg (S.weight_nn i) (pow_nonneg (S.level_nn i) n)) using 1 <;> ring

theorem anti (n : ℕ) : AntitoneOn (S.moment n) (Ioi c) := by
  intro a ha b hb hab
  exact (S.summable n hb).tsum_le_tsum (fun i => S.term_anti n i hab) (S.summable _ ha)

theorem term_deriv (n : ℕ) (i : ι) (b : ℝ) :
    HasDerivAt (fun y => S.term n y i) (-S.term (n+1) b i) b := by
  have d := (((hasDerivAt_id' b).fun_neg.mul_const (S.level i)).exp).const_mul
    (S.weight i * S.level i ^ n)
  unfold term
  convert d using 1
  rw [pow_succ]
  ring

theorem deriv_moment (n : ℕ) (hx : c < x) :
    HasDerivAt (S.moment n) (-S.moment (n+1) x) x := by
  obtain ⟨a,ha,hax⟩ := exists_between hx
  unfold moment
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun i b => S.term n b i)
    (g' := fun i b => -S.term (n+1) b i) (S.summable (n+1) ha) isOpen_Ioi
    isPreconnected_Ioi (fun i b _ => S.term_deriv n i b) ?_ (mem_Ioi.mpr hax)
    (S.summable n hx) (mem_Ioi.mpr hax)
  intro i b hb
  rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (S.term_nn _ _ _)]
  exact S.term_anti _ _ (le_of_lt hb)

theorem jet (n : ℕ) (hx : c < x) :
    HasD2 (S.moment n) x (-S.moment (n+1) x) (S.moment (n+2) x) := by
  apply HasD2.mk' (df := fun b => -S.moment (n+1) b)
  · exact (lt_mem_nhds hx).mono fun _ h => S.deriv_moment n h
  · simpa only [neg_neg] using (S.deriv_moment (n+1) hx).fun_neg

theorem shape : PoleShape (S.moment 0) c where
  jet hx := by
    rw [(S.jet 0 hx).first.deriv, (S.jet 0 hx).second.deriv]
    exact S.jet 0 hx
  cont hx := (S.deriv_moment 2 hx).continuousAt.congr
    ((lt_mem_nhds hx).mono fun _ h => (S.jet 0 h).second.deriv.symm)
  first := by
    intro a ha b hb hab
    rw [(S.jet 0 ha).first.deriv, (S.jet 0 hb).first.deriv]
    exact neg_le_neg (S.anti 1 ha hb hab)
  second := by
    intro a ha b hb hab
    rw [(S.jet 0 ha).second.deriv, (S.jet 0 hb).second.deriv]
    exact S.anti 2 ha hb hab

theorem exp_shape : PoleShape (fun y => exp (S.moment 0 y)) c where
  jet hx := by
    have d := (S.jet 0 hx).exp
    rw [d.first.deriv, d.second.deriv]
    exact d
  cont hx := by
    have d := (S.deriv_moment 0 hx).continuousAt.rexp.mul
      (((S.deriv_moment 1 hx).continuousAt.neg.pow 2).add (S.deriv_moment 2 hx).continuousAt)
    exact ContinuousAt.congr d ((lt_mem_nhds hx).mono fun _ h => (S.jet 0 h).exp.second.deriv.symm)
  first := by
    intro a ha b hb hab
    rw [(S.jet 0 ha).exp.first.deriv, (S.jet 0 hb).exp.first.deriv, mul_neg, mul_neg]
    exact neg_le_neg (mul_le_mul (exp_le_exp.mpr (S.anti 0 ha hb hab))
      (S.anti 1 ha hb hab) (S.moment_nn _ _) (exp_pos _).le)
  second := by
    intro a ha b hb hab
    rw [(S.jet 0 ha).exp.second.deriv, (S.jet 0 hb).exp.second.deriv, neg_sq, neg_sq]
    exact mul_le_mul (exp_le_exp.mpr (S.anti 0 ha hb hab))
      (add_le_add (pow_le_pow_left₀ (S.moment_nn _ _) (S.anti 1 ha hb hab) 2)
        (S.anti 2 ha hb hab)) (add_nonneg (sq_nonneg _) (S.moment_nn _ _)) (exp_pos _).le

end Spectrum
end PrimonParity
