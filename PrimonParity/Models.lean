import PrimonParity.Quadratic
import PrimonParity.Numerator
import PrimonParity.Taylor

/-!
# Regular charts for the rational and Gaussian spectra

On the open half-line, (1 − 2·2^(-s))ζ(s) equals the Euler transform of
the alternating harmonic sequence. The resulting sign numerator has no
pole at 1.
-/

noncomputable section
open Real Set Filter Topology
namespace PrimonParity

theorem zeta_series_shift {s : ℝ} (hs : 1 < s) :
    zeta s = ∑' n : ℕ, (1+(n:ℝ))^(-s) := by
  have h := Real.summable_nat_rpow.mpr (neg_lt_neg hs)
  rw [zeta_series hs]
  simp_rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg _)]
  rw [h.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -s ≠ 0), zero_add]
  simp_rw [Nat.cast_add, Nat.cast_one, add_comm (1:ℝ)]

private theorem eta_rearrange {f : ℕ → ℝ} (h : Summable f) :
    (∑' n, (-1:ℝ)^n * f n) = (∑' n, f n) - 2 * ∑' n, f (2*n+1) := by
  have hg : Summable (fun n => (-1:ℝ)^n * f n) := by
    refine .of_norm_bounded h.norm ?_
    intro i
    simp
  rw [even_odd hg, even_odd h]
  simp only [pow_add, pow_mul, neg_sq, one_pow, one_mul, pow_one, neg_one_mul, tsum_neg]
  ring

theorem eta_formula {s : ℝ} (hs : 1 < s) :
    Family.eta.value 0 s = (1 - 2 * Family.two.value 0 s) * zeta s := by
  have h : Summable (fun n : ℕ => (1+(n:ℝ))^(-s)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (neg_lt_neg hs))
  have a : Family.two.value 0 s = (2:ℝ)^(-s) := by
    change Euler.atom 0 2 s = _
    rw [Euler.atom, pow_zero, one_mul, mul_comm (-s), ← Real.rpow_def_of_pos (by norm_num)]
  rw [Family.value, Euler.transform_series (by norm_num : (1:ℝ) ∈ Icc 1 2) hs]
  simp only [mul_one]
  rw [eta_rearrange h, ← zeta_series_shift hs, a, sub_mul, one_mul, mul_assoc]
  congr 2
  rw [zeta_series_shift hs, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  push_cast
  congr 1
  ring

theorem correction_pos {s : ℝ} (hs : 1 < s) : 0 < 1 - 2 * Family.two.value 0 s := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (neg_lt_neg hs)
  rw [Real.rpow_neg_one] at h
  change 0 < 1 - 2 * Euler.atom 0 2 s
  rw [Euler.atom, pow_zero, one_mul, mul_comm (-s),
    ← Real.rpow_def_of_pos (by norm_num)]
  linarith

inductive Model where
  | rational
  | gaussian

namespace Model
variable (M : Model) {x : ℝ}

def Z : Model → ℝ → ℝ
  | .rational => zeta
  | .gaussian => gaussianZeta

theorem regular (hx : 1 < x) : Regular M.Z x := by
  cases M with
  | rational => exact zeta_regular hx
  | gaussian => exact gaussian_regular hx

def data (F : Family) (x : ℝ) : Jet ℝ :=
  ⟨F.value 0 x, F.value 1 x, F.value 2 x, F.value 3 x⟩

theorem data_tracks (F : Family) (hx : 1 < x) : Tracks (data F) x :=
  ⟨F.derivative (by decide : 0 < 3) hx, F.derivative (by decide : 1 < 3) hx,
    F.derivative (by decide : 2 < 3) hx⟩

def factor {α : Type} [Mul α] [Add α] (M : Model) (d : Family → Jet α) : Jet α :=
  match M with
  | .rational => d .eta
  | .gaussian => (d .eta).times (d .chi4)

def R (M : Model) (x : ℝ) := M.factor (fun F => data F x)

def D (x : ℝ) : Jet ℝ := (⟨1,0,0,0⟩ : Jet ℝ).sub (data .two x).twice

theorem R_tracks (hx : 1 < x) : Tracks M.R x := by
  cases M with
  | rational => exact data_tracks .eta hx
  | gaussian => exact (data_tracks .eta hx).times (data_tracks .chi4 hx)

theorem D_tracks (hx : 1 < x) : Tracks D x :=
  (Tracks.constant 1 x).sub (data_tracks .two hx).twice

theorem D_value (x : ℝ) : (D x).v = 1 - 2 * Family.two.value 0 x := by
  simp only [D, data, Jet.sub, Jet.twice, Jet.double, two_mul]

theorem R_value (hx : 1 < x) : (M.R x).v = (D x).v * M.Z x := by
  rw [D_value]
  cases M with
  | rational => exact eta_formula hx
  | gaussian =>
    change Family.eta.value 0 x * Family.chi4.value 0 x = _ * gaussianZeta x
    rw [eta_formula hx, gaussian_formula hx, mul_assoc]
    rfl

def A (x : ℝ) := ((D x).times (D x)).times (M.R (2*x)).dilate

def B (x : ℝ) := ((M.R x).times (M.R x)).times (D (2*x)).dilate

theorem chart : Chart M.Z 1 M.A M.B where
  left x hx := ((D_tracks hx).times (D_tracks hx)).times
    (M.R_tracks (show 1 < 2*x by linarith)).dilate
  right x hx := ((M.R_tracks hx).times (M.R_tracks hx)).times
    (D_tracks (show 1 < 2*x by linarith)).dilate
  repr := by
    intro x hx
    have h₂ : 1 < 2*x := by linarith
    simp only [A, B, Jet.times, Jet.dilate, M.R_value hx, M.R_value h₂, D_value, orderParam]
    have e := correction_pos hx
    have d := correction_pos h₂
    have f := (M.regular hx).pos
    field_simp
  nonzero := by
    intro x hx
    simp only [B, Jet.times, Jet.dilate, M.R_value hx, D_value]
    have e := correction_pos hx
    have d := correction_pos (show 1 < 2*x by linarith)
    have f := (M.regular hx).pos
    positivity
  regular := fun _ h => M.regular h

def score (x : ℝ) := Jet.num (M.A x) (M.B x)

def gradient (x : ℝ) := Jet.slope (M.A x) (M.B x)

theorem score_deriv (hx : 1 < x) : HasDerivAt M.score (M.gradient x) x :=
  (M.chart.left hx).num_deriv (M.chart.right hx)

theorem sign (hx : 1 < x) (a : Statistics) :
    SignType.sign (deltaC (sectors M.Z a) x) = SignType.sign (M.score x) :=
  M.chart.sign hx (zero_lt_one.trans hx) a

end Model
end PrimonParity
