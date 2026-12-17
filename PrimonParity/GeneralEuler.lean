import PrimonParity.Criterion
import PrimonParity.Laplace
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Euler products with real prime norms

Distinct indices can have the same norm. We impose no assumptions about the
spacing or counting function of the primes. Convergence can equivalently be
supplied as a positive Euler product (`PrimeSystem.ofProduct`).
-/

noncomputable section
open Filter Set Real Topology
namespace PrimonParity

theorem PoleShape.congr {Z W : ℝ → ℝ} {c : ℝ} (h : PoleShape Z c)
    (e : ∀ ⦃x⦄, c < x → W x = Z x) : PoleShape W c := by
  have d {x} (hx : c < x) : W =ᶠ[𝓝 x] Z := (lt_mem_nhds hx).mono fun _ hy => e hy
  refine ⟨fun {_} hx => ?_, fun {_} hx => ?_, ?_, ?_⟩
  · rw [(d hx).deriv_eq, (d hx).deriv.deriv_eq]
    exact (h.jet hx).congr (d hx)
  · exact (h.cont hx).congr (d hx).deriv.deriv.symm
  · intro a ha b hb hab
    rw [(d ha).deriv_eq, (d hb).deriv_eq]
    exact h.first ha hb hab
  · intro a ha b hb hab
    rw [(d ha).deriv.deriv_eq, (d hb).deriv.deriv_eq]
    exact h.second ha hb hab

structure PrimeSystem (ι : Type*) (c : ℝ) where
  norm : ι → ℝ
  gt_one : ∀ i, 1 < norm i
  nonneg : 0 ≤ c
  summable : ∀ {b}, c < b → Summable (fun i => norm i ^ (-b))

namespace PrimeSystem

variable {ι : Type*} {c b : ℝ}

/-- Finite, positive convergence of the bosonic product suffices. -/
def ofProduct (N : ι → ℝ) (hn : ∀ i, 1 < N i) (hc : 0 ≤ c)
    (hp : ∀ {x}, c < x → ∃ z : ℝ, 0 < z ∧ HasProd (fun i => (1 - N i ^ (-x))⁻¹) z) :
    PrimeSystem ι c where
  norm := N
  gt_one := hn
  nonneg := hc
  summable := by
    intro x hx
    have H i : 0 < 1 - N i ^ (-x) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (hn i) (neg_neg_of_pos (hc.trans_lt hx)))
    obtain ⟨z,hz,h⟩ := hp hx
    have s : HasSum (fun i => log ((1 - N i ^ (-x))⁻¹)) (log z) := by
      apply ((continuousAt_log hz.ne').tendsto.comp h).congr
      exact fun _ => log_prod fun i _ => (inv_pos.mpr (H i)).ne'
    refine .of_nonneg_of_le (fun i => Real.rpow_nonneg (by linarith [hn i]) _) ?_ s.summable
    intro i
    rw [log_inv]
    linarith [log_le_sub_one_of_pos (H i)]

variable (P : PrimeSystem ι c)

def q (b : ℝ) (i : ι) := P.norm i ^ (-b)

def Z (b : ℝ) := ∏' i, (1 - P.q b i)⁻¹

include P in
theorem beta_pos (hb : c < b) : 0 < b := P.nonneg.trans_lt hb

theorem q_pos (b : ℝ) (i : ι) : 0 < P.q b i :=
  Real.rpow_pos_of_pos (by linarith [P.gt_one i]) _

theorem q_lt (hb : c < b) (i : ι) : P.q b i < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (P.gt_one i) (neg_neg_of_pos (P.beta_pos hb))

theorem q_exp (b : ℝ) (i : ι) : P.q b i = exp (-b * log (P.norm i)) := by
  rw [q, rpow_def_of_pos (by linarith [P.gt_one i]), mul_comm]

theorem q_double (b : ℝ) (i : ι) : P.q (2*b) i = P.q b i ^ 2 := by
  rw [q_exp, q_exp, sq, ← exp_add]
  congr 1
  ring

theorem sum_neg_log (hb : c < b) : Summable (fun i => -log (1 - P.q b i)) := by
  simpa only [Pi.neg_apply, ← sub_eq_add_neg, q] using
    (Real.summable_log_one_add_of_summable (P.summable hb).neg).neg

theorem sum_gap (hb : c < b) :
    Summable (fun i => log (1 + P.q b i) - log (1 - P.q b i)) := by
  simpa only [sub_eq_add_neg, q] using
    (Real.summable_log_one_add_of_summable (P.summable hb)).add (P.sum_neg_log hb)

theorem boson_product (hb : c < b) : HasProd (fun i => (1 - P.q b i)⁻¹) (P.Z b) := by
  apply Multipliable.hasProd
  exact Real.multipliable_of_summable_log (fun i => inv_pos.mpr (sub_pos.mpr (P.q_lt hb i)))
    (by simpa only [log_inv] using P.sum_neg_log hb)

theorem exp_logZ (hb : c < b) :
    exp (∑' i, -log (1 - P.q b i)) = P.Z b := by
  have d : Summable (fun i => log (1 - P.q b i)⁻¹) := by
    simpa only [log_inv] using P.sum_neg_log hb
  simpa only [log_inv, Z] using Real.rexp_tsum_eq_tprod
    (fun i => inv_pos.mpr (sub_pos.mpr (P.q_lt hb i))) d

theorem positive (hb : c < b) : 0 < P.Z b := by
  rw [← P.exp_logZ hb]
  exact exp_pos _

theorem logZ_eq (hb : c < b) : log (P.Z b) = ∑' i, -log (1 - P.q b i) := by
  rw [← P.exp_logZ hb, log_exp]

include P in
theorem double_gt (hb : c < b) : c < 2 * b := by linarith [P.beta_pos hb]

theorem fermion_product (hb : c < b) : HasProd (fun i => 1 + P.q b i) (fermionZ P.Z b) := by
  have d := (Real.multipliable_one_add_of_summable (P.summable hb)).hasProd
  have E : P.Z b = (∏' i, (1 + P.q b i)) * P.Z (2*b) := by
    refine (P.boson_product hb).unique ((d.mul (P.boson_product (P.double_gt hb))).congr_fun ?_)
    intro i
    change (1 - P.q b i)⁻¹ = (1 + P.q b i) * (1 - P.q (2*b) i)⁻¹
    rw [P.q_double, show 1 - P.q b i ^ 2 = (1 + P.q b i) * (1 - P.q b i) by ring]
    have ht := P.q_pos b i
    have := sub_pos.mpr (P.q_lt hb i)
    field_simp
  rw [fermionZ, E, mul_div_cancel_right₀ _ (P.positive (P.double_gt hb)).ne']
  exact d

theorem gap_sum (hb : c < b) :
    HasSum (fun i => log (1 + P.q b i) - log (1 - P.q b i)) (potential P.Z b) := by
  have hf : HasSum (fun i => log (1 + P.q b i)) (log (fermionZ P.Z b)) := by
    have hp := div_pos (P.positive hb) (P.positive (P.double_gt hb))
    apply ((continuousAt_log hp.ne').tendsto.comp (P.fermion_product hb)).congr
    exact fun _ => log_prod fun i _ => (by linarith [P.q_pos b i])
  have he := (P.sum_neg_log hb).hasSum
  rw [← P.logZ_eq hb] at he
  have e : potential P.Z b = log (fermionZ P.Z b) + log (P.Z b) := by
    rw [potential_eq_log, fermionZ, ← log_mul (div_pos (P.positive hb)
      (P.positive (P.double_gt hb))).ne' (P.positive hb).ne']
    congr 1
    ring
  rw [e]
  exact (hf.add he).congr_fun (fun _ => sub_eq_add_neg ..)

theorem artanh_sum (hb : c < b) :
    potential P.Z b = 2 * ∑' i, artanh (P.norm i ^ (-b)) := by
  rw [← (P.gap_sum hb).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  have ha := P.q_pos b i
  have hd := P.q_lt hb i
  change _ = 2 * artanh (P.q b i)
  rw [Real.artanh_eq_half_log ⟨by linarith, hd.le⟩, log_div (by linarith) (by linarith)]
  ring

theorem mass_lt [Nonempty ι] (hb : c < b) : orderParam P.Z b < 1 := by
  have e (i : ι) : 0 < log (1 + P.q b i) - log (1 - P.q b i) :=
    sub_pos.mpr (log_lt_log (sub_pos.mpr (P.q_lt hb i)) (by linarith [P.q_pos b i]))
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hl := (P.sum_gap hb).tsum_pos (fun k => (e k).le) i (e i)
  rw [(P.gap_sum hb).tsum_eq, potential] at hl
  have hp : 0 < orderParam P.Z b :=
    div_pos (P.positive (P.double_gt hb)) (pow_pos (P.positive hb) _)
  exact (Real.log_neg_iff hp).mp (neg_pos.mp hl)

theorem all_row (hb : c < b) (i : ι) :
    HasSum (fun k : ℕ => 1 / (k + 1 : ℝ) * exp (-b * ((k+1) * log (P.norm i))))
      (-log (1 - P.q b i)) := by
  refine (hasSum_pow_div_log_of_abs_lt_one
    (show |P.q b i| < 1 by rw [abs_of_pos (P.q_pos _ _)]; exact P.q_lt hb i)).congr_fun ?_
  intro k
  rw [P.q_exp, ← exp_nat_mul]
  push_cast
  rw [show -b * ((k + 1 : ℝ) * log (P.norm i)) = (k+1 : ℝ) * (-b * log (P.norm i)) by ring]
  ring

theorem odd_row (hb : c < b) (i : ι) :
    HasSum (fun k : ℕ => 2 / (2 * k + 1 : ℝ) * exp (-b * ((2*k+1) * log (P.norm i))))
      (log (1 + P.q b i) - log (1 - P.q b i)) := by
  refine (hasSum_log_sub_log_of_abs_lt_one
    (show |P.q b i| < 1 by rw [abs_of_pos (P.q_pos _ _)]; exact P.q_lt hb i)).congr_fun ?_
  intro k
  rw [P.q_exp, ← exp_nat_mul]
  push_cast
  rw [show -b * ((2*k + 1 : ℝ) * log (P.norm i)) =
    (2*k+1 : ℝ) * (-b * log (P.norm i)) by ring]
  ring

/-- The log partition is a Laplace transform on prime powers. -/
def allPowers : Spectrum (ι × ℕ) c where
  level j := (j.2+1 : ℝ) * log (P.norm j.1)
  weight j := 1 / (j.2+1 : ℝ)
  level_nn j := mul_nonneg (by positivity) (log_pos (P.gt_one _)).le
  weight_nn _ := by positivity
  convergence := by
    intro x hx
    rw [summable_prod_of_nonneg (fun j => mul_nonneg (by positivity) (exp_pos _).le)]
    refine ⟨fun i => (P.all_row hx i).summable, (P.sum_neg_log hx).congr ?_⟩
    exact fun i => (P.all_row hx i).tsum_eq.symm

/-- The potential sees exactly the odd prime powers. -/
def oddPowers : Spectrum (ι × ℕ) c where
  level j := (2*j.2+1 : ℝ) * log (P.norm j.1)
  weight j := 2 / (2*j.2+1 : ℝ)
  level_nn j := mul_nonneg (by positivity) (log_pos (P.gt_one _)).le
  weight_nn _ := by positivity
  convergence := by
    intro x hx
    rw [summable_prod_of_nonneg (fun j => mul_nonneg (by positivity) (exp_pos _).le)]
    refine ⟨fun i => (P.odd_row hx i).summable, (P.sum_gap hx).congr ?_⟩
    exact fun i => (P.odd_row hx i).tsum_eq.symm

theorem Z_eq (hb : c < b) : P.Z b = exp (P.allPowers.moment 0 b) := by
  rw [← P.exp_logZ hb, Spectrum.moment, (P.allPowers.summable 0 hb).tsum_prod]
  congr 1
  refine tsum_congr fun i => ?_
  simp only [Spectrum.term, pow_zero, mul_one]
  exact (P.all_row hb i).tsum_eq.symm

theorem potential_eq (hb : c < b) : potential P.Z b = P.oddPowers.moment 0 b := by
  rw [← (P.gap_sum hb).tsum_eq, Spectrum.moment, (P.oddPowers.summable 0 hb).tsum_prod]
  refine tsum_congr fun i => ?_
  simp only [Spectrum.term, pow_zero, mul_one]
  exact (P.odd_row hb i).tsum_eq.symm

theorem potential_jet (hb : c < b) :
    HasD2 (potential P.Z) b (-P.oddPowers.moment 1 b) (P.oddPowers.moment 2 b) :=
  (P.oddPowers.jet 0 hb).congr ((lt_mem_nhds hb).mono fun _ h => P.potential_eq h)

theorem shape : PoleShape P.Z c := P.allPowers.exp_shape.congr fun _ h => P.Z_eq h

theorem regular [Nonempty ι] (hb : c < b) : Regular P.Z b :=
  ⟨P.positive hb, P.positive (P.double_gt hb), P.mass_lt hb, ⟨_, _, P.shape.jet hb⟩,
    ⟨_, _, P.shape.jet (P.double_gt hb)⟩⟩

open Statistics

theorem factorization (hb : c < b) :
    (sectors P.Z boson).plus b = P.Z (2*b) * (sectors P.Z fermion).plus b ∧
    (sectors P.Z boson).minus b = P.Z (2*b) * (sectors P.Z fermion).minus b :=
  sector_factorization (P.positive (P.double_gt hb)).ne'

theorem invariance [Nonempty ι] (hb : c < b) :
    deltaF (sectors P.Z boson) b = deltaF (sectors P.Z fermion) b ∧
    deltaU (sectors P.Z boson) b = deltaU (sectors P.Z fermion) b ∧
    deltaS (sectors P.Z boson) b = deltaS (sectors P.Z fermion) b ∧
    deltaC (sectors P.Z boson) b = deltaC (sectors P.Z fermion) b :=
  parity_invariance (P.regular hb)

theorem sign [Nonempty ι] (hb : c < b) (a : Statistics) :
    SignType.sign (deltaC (sectors P.Z a) b) = SignType.sign (test (potential P.Z) b) :=
  universal_sign (P.regular hb) (P.beta_pos hb) a

end PrimeSystem
end PrimonParity
