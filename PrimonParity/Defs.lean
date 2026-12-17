import PrimonParity.Calculus

/-!
# Canonical parity thermodynamics

All observables take **inverse** temperature as argument, with the Boltzmann
constant set to one. Differences are even minus odd throughout. Use `atTemp`
for the corresponding observable as a function of temperature.
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity

inductive Statistics where
  | boson
  | fermion

open Statistics

def twice (Z : ℝ → ℝ) (b : ℝ) := Z (2 * b)

/-- The unprojected fermion partition function. -/
def fermionZ (Z : ℝ → ℝ) (b : ℝ) := Z b / Z (2 * b)

def total (Z : ℝ → ℝ) : Statistics → ℝ → ℝ
  | boson => Z
  | fermion => fermionZ Z

/-- The mean parity, shared by the two gases. -/
def orderParam (Z : ℝ → ℝ) (b : ℝ) := Z (2 * b) / (Z b) ^ 2

/-- The negative log of the mean parity. -/
def potential (Z : ℝ → ℝ) (b : ℝ) := -log (orderParam Z b)

/-- The even and odd projected partition functions. -/
structure Sectors where
  plus : ℝ → ℝ
  minus : ℝ → ℝ

def sectors (Z : ℝ → ℝ) (a : Statistics) : Sectors where
  plus b := total Z a b / 2 * (1 + orderParam Z b)
  minus b := total Z a b / 2 * (1 - orderParam Z b)

def logZ (Z : ℝ → ℝ) (b : ℝ) := log (Z b)

def freeEnergy (Z : ℝ → ℝ) (b : ℝ) := -logZ Z b / b

def energy (Z : ℝ → ℝ) (b : ℝ) := -deriv (logZ Z) b

def entropy (Z : ℝ → ℝ) (b : ℝ) := logZ Z b + b * energy Z b

def capacity (Z : ℝ → ℝ) (b : ℝ) := b ^ 2 * deriv (deriv (logZ Z)) b

def atTemp (f : ℝ → ℝ) (T : ℝ) := f T⁻¹

def diff (O : (ℝ → ℝ) → ℝ → ℝ) (P : Sectors) (b : ℝ) := O P.plus b - O P.minus b

def logRatio := diff logZ
def deltaF := diff freeEnergy
def deltaU := diff energy
def deltaS := diff entropy
def deltaC := diff capacity

/-- Useful for treating the pole and the low-temperature limit separately. -/
def contrast (m : ℝ → ℝ) (b : ℝ) := log (1 + m b) - log (1 - m b)

/-- A local regularity condition, used independently of any convergence theorem. -/
def TwiceDiff (f : ℝ → ℝ) (x : ℝ) := ∃ p q, HasD2 f x p q

namespace TwiceDiff

variable {x : ℝ} {f g : ℝ → ℝ}

theorem jet (h : TwiceDiff f x) : HasD2 f x (deriv f x) (deriv (deriv f) x) := by
  obtain ⟨p,q,d⟩ := h
  rw [d.first.deriv, d.second.deriv]
  exact d

theorem cont (h : TwiceDiff f x) : ContinuousAt f x := h.jet.first.continuousAt

theorem mul (h : TwiceDiff f x) (k : TwiceDiff g x) :
    TwiceDiff (fun b => f b * g b) x := ⟨_, _, h.jet.mul k.jet⟩

theorem div (h : TwiceDiff f x) (k : TwiceDiff g x) (e : g x ≠ 0) :
    TwiceDiff (fun b => f b / g b) x := by
  simp only [div_eq_mul_inv]
  exact ⟨_, _, h.jet.mul (k.jet.inv e)⟩

theorem log (h : TwiceDiff f x) (e : f x ≠ 0) :
    TwiceDiff (logZ f) x := ⟨_, _, h.jet.log e⟩

theorem twice (h : TwiceDiff f (2 * x)) : TwiceDiff (twice f) x :=
  ⟨_, _, h.jet.dilate⟩

end TwiceDiff

/-- Analytic hypotheses at a single inverse temperature. -/
structure Regular (Z : ℝ → ℝ) (x : ℝ) : Prop where
  pos : 0 < Z x
  pos₂ : 0 < Z (2 * x)
  lt : orderParam Z x < 1
  smooth : TwiceDiff Z x
  smooth₂ : TwiceDiff Z (2 * x)

variable {Z : ℝ → ℝ} {x : ℝ}

namespace Regular

theorem mass_pos (h : Regular Z x) : 0 < orderParam Z x :=
  div_pos h.pos₂ (pow_pos h.pos 2)

theorem mass (h : Regular Z x) : TwiceDiff (orderParam Z) x :=
  h.smooth₂.twice.div ⟨_, _, h.smooth.jet.square⟩ (pow_ne_zero 2 h.pos.ne')

theorem pot_pos (h : Regular Z x) : 0 < potential Z x :=
  neg_pos.mpr (Real.log_neg h.mass_pos h.lt)

theorem pot (h : Regular Z x) : TwiceDiff (potential Z) x :=
  ⟨_, _, (h.mass.jet.log h.mass_pos.ne').neg⟩

theorem total_pos (h : Regular Z x) (a : Statistics) : 0 < total Z a x := by
  cases a
  · exact h.pos
  · exact div_pos h.pos h.pos₂

theorem unprojected (h : Regular Z x) (a : Statistics) : TwiceDiff (total Z a) x := by
  cases a
  · exact h.smooth
  · exact h.smooth.div h.smooth₂.twice h.pos₂.ne'

theorem plus_pos (h : Regular Z x) (a : Statistics) : 0 < (sectors Z a).plus x :=
  mul_pos (half_pos (h.total_pos a)) (by linarith [h.mass_pos])

theorem minus_pos (h : Regular Z x) (a : Statistics) : 0 < (sectors Z a).minus x :=
  mul_pos (half_pos (h.total_pos a)) (sub_pos.mpr h.lt)

theorem plus (h : Regular Z x) (a : Statistics) : TwiceDiff (sectors Z a).plus x := by
  have d := (h.unprojected a).div (g := fun _ => 2) ⟨_, _, HasD2.const _ _⟩ (by norm_num)
  exact d.mul ⟨_, _, (HasD2.const x 1).add h.mass.jet⟩

theorem minus (h : Regular Z x) (a : Statistics) : TwiceDiff (sectors Z a).minus x := by
  have d := (h.unprojected a).div (g := fun _ => 2) ⟨_, _, HasD2.const _ _⟩ (by norm_num)
  exact d.mul ⟨_, _, (HasD2.const x 1).sub h.mass.jet⟩

theorem logPlus (h : Regular Z x) (a : Statistics) : TwiceDiff (logZ (sectors Z a).plus) x :=
  (h.plus a).log (h.plus_pos a).ne'

theorem logMinus (h : Regular Z x) (a : Statistics) : TwiceDiff (logZ (sectors Z a).minus) x :=
  (h.minus a).log (h.minus_pos a).ne'

end Regular

theorem boson_formula (hx : Z x ≠ 0) :
    (sectors Z boson).plus x = (Z x + Z (2 * x) / Z x) / 2 ∧
    (sectors Z boson).minus x = (Z x - Z (2 * x) / Z x) / 2 := by
  simp only [sectors, total, orderParam]
  constructor <;> field_simp

theorem fermion_formula (hx : Z x ≠ 0) (h₂ : Z (2*x) ≠ 0) :
    (sectors Z fermion).plus x = (Z x / Z (2 * x) + 1 / Z x) / 2 ∧
    (sectors Z fermion).minus x = (Z x / Z (2 * x) - 1 / Z x) / 2 := by
  simp only [sectors, total, fermionZ, orderParam]
  constructor <;> field_simp

/-- The common partition factor cancels from both projected ratios. -/
theorem sector_factorization (h₂ : Z (2 * x) ≠ 0) :
    (sectors Z boson).plus x = Z (2 * x) * (sectors Z fermion).plus x ∧
    (sectors Z boson).minus x = Z (2 * x) * (sectors Z fermion).minus x := by
  simp only [sectors, total, fermionZ]
  constructor <;> field_simp

theorem potential_eq_log (Z : ℝ → ℝ) (x : ℝ) :
    potential Z x = log (Z x ^ 2 / Z (2 * x)) := by
  rw [potential, orderParam, ← Real.log_inv, inv_div]

theorem exp_neg_potential (h : Regular Z x) : exp (-potential Z x) = orderParam Z x := by
  rw [potential, neg_neg, Real.exp_log h.mass_pos]

end PrimonParity
