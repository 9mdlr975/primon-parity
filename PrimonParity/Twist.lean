import PrimonParity.Models
import PrimonParity.CharacterSums

/-!
# Quadratic L-moments and their contribution to the sign numerator
-/

noncomputable section
open Real Set Filter Topology
namespace PrimonParity

def integerSpectrum : Spectrum ℕ 1 where
  level i := log (i+1 : ℝ)
  weight _ := 1
  level_nn i := log_nonneg (by simp)
  weight_nn _ := zero_le_one
  convergence := by
    intro s hs
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (neg_lt_neg hs))
    refine h.congr fun i => ?_
    rw [rpow_def_of_pos (by positivity), Nat.cast_add, Nat.cast_one, one_mul, mul_comm]

namespace QuadraticSymbol
variable (C : QuadraticSymbol)

def summand (j : ℕ) (i : ℕ) (b : ℝ) := (C.χ (i+1) : ℝ) * Euler.atom j (i+1) b

def Lmoment (j : ℕ) (b : ℝ) := ∑' i, C.summand j i b

theorem norm_le (j i : ℕ) (b : ℝ) : ‖C.summand j i b‖ ≤ integerSpectrum.term j b i := by
  have h : 0 ≤ log (i+1:ℝ) := log_nonneg (by simp)
  have a : |(C.χ (i+1):ℝ)| ≤ 1 := by
    rcases C.values (i+1) with e|e|e <;> simp [e]
  rw [summand, Euler.atom, norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg h, abs_of_pos (exp_pos _), Spectrum.term]
  simp only [integerSpectrum, one_mul]
  exact mul_le_of_le_one_left (by positivity) a

variable {b : ℝ}

theorem sum_moment (j : ℕ) (hb : 1 < b) : Summable (fun i => C.summand j i b) :=
  .of_norm_bounded (integerSpectrum.summable j hb) fun i => C.norm_le j i b

theorem Lmoment_deriv (j : ℕ) (hb : 1 < b) :
    HasDerivAt (C.Lmoment j) (C.Lmoment (j+1) b) b := by
  obtain ⟨a,ha,hab⟩ := exists_between hb
  exact hasDerivAt_tsum_of_isPreconnected (g := C.summand j) (g' := C.summand (j+1))
    (integerSpectrum.summable _ ha) isOpen_Ioi isPreconnected_Ioi
    (fun _ t _ => (Euler.atom_parameter _ _ t).const_mul _)
    (fun i t ht => (C.norm_le _ i t).trans (integerSpectrum.term_anti _ _ (le_of_lt ht)))
    (mem_Ioi.mpr hab) (C.sum_moment j hb) (mem_Ioi.mpr hab)

theorem L_eq (hb : 1 < b) : C.L b = C.Lmoment 0 b := by
  rw [L, (C.summable hb).tsum_eq_zero_add, Nat.cast_zero,
    zero_rpow (by linarith : -b ≠ 0), mul_zero, zero_add, Lmoment]
  refine tsum_congr fun n => ?_
  rw [summand, Euler.atom, pow_zero, one_mul, rpow_def_of_pos (by positivity),
    Nat.cast_add, Nat.cast_one, mul_comm _ (-b)]

def Ljet (x : ℝ) : Jet ℝ := ⟨C.Lmoment 0 x,C.Lmoment 1 x,C.Lmoment 2 x,C.Lmoment 3 x⟩

theorem tracks (hb : 1 < b) : Tracks C.Ljet b :=
  ⟨C.Lmoment_deriv 0 hb,C.Lmoment_deriv 1 hb,C.Lmoment_deriv 2 hb⟩

theorem L_pos (hb : 1 < b) : 0 < C.Lmoment 0 b := by
  have h := C.gas.positive hb
  rw [C.factor hb, C.L_eq hb] at h
  exact pos_of_mul_pos_right h (zeta_regular hb).pos.le

def A (x : ℝ) := (Model.rational.A x).times (C.Ljet (2*x)).dilate

def B (x : ℝ) := (Model.rational.B x).times ((C.Ljet x).times (C.Ljet x))

theorem chart : Chart C.gas.Z 1 C.A C.B where
  left x hx := (Model.rational.chart.left hx).times (C.tracks (show 1<2*x by linarith)).dilate
  right x hx := (Model.rational.chart.right hx).times ((C.tracks hx).times (C.tracks hx))
  repr := by
    intro x hx
    have h₂ : 1 < 2*x := by linarith
    have e : orderParam zeta x = _ := Model.rational.chart.repr hx
    simp only [A, B, Jet.times, Jet.dilate, Ljet, orderParam, C.factor hx, C.factor h₂, L_eq _ hx,
      L_eq _ h₂]
    rw [mul_pow, mul_div_mul_comm, ← orderParam, e, sq, mul_div_mul_comm]
  nonzero := by
    intro x hx
    exact mul_ne_zero (Model.rational.chart.nonzero hx)
      (mul_ne_zero (C.L_pos hx).ne' (C.L_pos hx).ne')
  regular := fun _ hx => C.gas.regular hx

end QuadraticSymbol
end PrimonParity
