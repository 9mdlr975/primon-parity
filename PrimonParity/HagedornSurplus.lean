import PrimonParity.Pole
import PrimonParity.GeneralEuler

/-!
# Universal Hagedorn surplus

Only the leading simple-pole equivalent is supplied as input. In particular,
the residue need not be obtained from a meromorphic continuation. Passing to
the reciprocal squared cancels the terms that could otherwise require
control of a subleading coefficient.
-/

noncomputable section
open Filter Set Real Topology
namespace PrimonParity

/-- A one-sided limit for a function and its first two derivatives. -/
structure Boundary (f : ℝ → ℝ) (c a p q : ℝ) : Prop where
  smooth : ∀ᶠ x in 𝓝[>] c, TwiceDiff f x
  value : Tendsto f (𝓝[>] c) (𝓝 a)
  first : Tendsto (deriv f) (𝓝[>] c) (𝓝 p)
  second : Tendsto (deriv (deriv f)) (𝓝[>] c) (𝓝 q)

namespace Boundary
variable {f g : ℝ → ℝ} {c a b p q r s : ℝ}

theorem mul (F : Boundary f c a p q) (G : Boundary g c b r s) :
    Boundary (fun x => f x * g x) c (a*b) (p*b + a*r) (q*b + 2*p*r + a*s) := by
  have H := F.smooth.and G.smooth
  refine ⟨H.mono fun _ h => h.1.mul h.2, F.value.mul G.value, ?_, ?_⟩
  · apply ((F.first.mul G.value).add (F.value.mul G.first)).congr'
    exact H.mono fun _ h => (h.1.jet.mul h.2.jet).first.deriv.symm
  · apply (((F.second.mul G.value).add ((F.first.const_mul 2).mul G.first)).add
      (F.value.mul G.second)).congr'
    exact H.mono fun _ h => (h.1.jet.mul h.2.jet).second.deriv.symm

theorem scale (F : Boundary f c a p q) (k : ℝ) :
    Boundary (fun x => k * f x) c (k*a) (k*p) (k*q) := by
  refine ⟨F.smooth.mono fun _ h => ⟨_, _, h.jet.scale k⟩, F.value.const_mul k, ?_, ?_⟩
  · exact (F.first.const_mul k).congr' (F.smooth.mono fun _ h => (h.jet.scale k).first.deriv.symm)
  · exact (F.second.const_mul k).congr' (F.smooth.mono fun _ h => (h.jet.scale k).second.deriv.symm)

theorem one_add (F : Boundary f c a p q) :
    Boundary (fun x => 1 + f x) c (1+a) p q := by
  have H : ∀ᶠ x in 𝓝[>] c, HasD2 (fun y => 1 + f y) x (deriv f x) (deriv (deriv f) x) := by
    filter_upwards [F.smooth] with x hx
    simpa using (HasD2.const x 1).add hx.jet
  exact ⟨H.mono fun _ h => ⟨_, _, h⟩, F.value.const_add 1,
    F.first.congr' (H.mono fun _ h => h.first.deriv.symm),
    F.second.congr' (H.mono fun _ h => h.second.deriv.symm)⟩

end Boundary

/-- Sufficient hypotheses satisfied both by Euler products and by the
ideal-counting partition of any number field. -/
structure Critical (Z : ℝ → ℝ) (c K : ℝ) : Prop where
  cpos : 0 < c
  residue : 0 < K
  positive : ∀ ⦃x⦄, c < x → 0 < Z x
  shape : PoleShape Z c
  pole : SimplePole Z c K

namespace Critical

variable {Z : ℝ → ℝ} {c K : ℝ} (H : Critical Z c K)
include H

theorem doubled : Boundary (twice Z) c (Z (2*c)) (deriv Z (2*c) * 2)
    (deriv (deriv Z) (2*c) * 2^2) := by
  have hc : c < 2*c := by linarith [H.cpos]
  have D := H.shape.jet hc
  have t : Tendsto (fun x => 2*x) (𝓝[>] c) (𝓝 (2*c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)
  have h : ∀ᶠ x in 𝓝[>] c, HasD2 (twice Z) x (deriv Z (2*x)*2)
      (deriv (deriv Z) (2*x) * 2^2) :=
    (t.eventually (lt_mem_nhds hc)).mono fun _ h => (H.shape.jet h).dilate
  exact ⟨h.mono fun _ d => ⟨_, _, d⟩, D.first.continuousAt.tendsto.comp t,
    ((D.second.continuousAt.tendsto.comp t).mul_const 2).congr'
      (h.mono fun _ d => d.first.deriv.symm),
    (((H.shape.cont hc).tendsto.comp t).mul_const (2^2)).congr'
      (h.mono fun _ d => d.second.deriv.symm)⟩

theorem inverse_limit : Tendsto (fun x => (Z x)⁻¹) (𝓝[>] c) (𝓝 0) := by
  have t : Tendsto (fun x => x-c) (𝓝[>] c) (𝓝 0) := by
    have base : Tendsto (fun x => x) (𝓝[>] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using base.sub_const c
  have h := t.div H.pole H.residue.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := sub_pos.mpr (show c < x from hx)
  have hp := H.positive hx
  simp only [Pi.div_apply]
  field_simp

theorem inverse_first :
    Tendsto (fun x => -deriv Z x / (Z x)^2) (𝓝[>] c) (𝓝 (1/K)) := by
  have h := (H.shape.first_limit H.pole).neg.div (H.pole.pow 2) (pow_ne_zero 2 H.residue.ne')
  rw [neg_neg, show K / K^2 = 1/K by have := H.residue; field_simp] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := sub_pos.mpr (show c < x from hx)
  have hp := H.positive hx
  simp only [Pi.div_apply]
  field_simp

theorem inverse_times_second :
    Tendsto (fun x => (Z x)⁻¹ * ((2 * deriv Z x ^ 2 - Z x * deriv (deriv Z) x) / Z x ^ 3))
      (𝓝[>] c) (𝓝 0) := by
  have h := ((((H.shape.first_limit H.pole).pow 2).const_mul 2).sub
    (H.pole.mul (H.shape.second_limit H.pole))).div (H.pole.pow 4) (pow_ne_zero 4 H.residue.ne')
  rw [show 2 * (-K)^2 - K*(2*K) = 0 by ring, zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := sub_pos.mpr (show c < x from hx)
  have hp := H.positive hx
  simp only [Pi.div_apply]
  field_simp

theorem inverse_square : Boundary (fun x => ((Z x)⁻¹)^2) c 0 0 (2 / K^2) := by
  have d : ∀ᶠ x in 𝓝[>] c, HasD2 (fun y => ((Z y)⁻¹)^2) x
      (2 * (Z x)⁻¹ * (-deriv Z x / Z x^2))
      (2 * (-deriv Z x / Z x^2)^2 + 2 * (Z x)⁻¹ *
        ((2 * deriv Z x ^ 2 - Z x * deriv (deriv Z) x) / Z x ^ 3)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ((H.shape.jet hx).inv (H.positive hx).ne').square
  refine ⟨d.mono fun _ h => ⟨_, _, h⟩, by simpa using H.inverse_limit.pow 2, ?_, ?_⟩
  · have h := (H.inverse_limit.const_mul 2).mul H.inverse_first
    rw [mul_zero, zero_mul] at h
    exact h.congr' (d.mono fun _ h => h.first.deriv.symm)
  · have h := ((H.inverse_first.pow 2).const_mul 2).add (H.inverse_times_second.const_mul 2)
    rw [mul_zero, add_zero, div_pow, one_pow, ← mul_div_assoc, mul_one] at h
    apply h.congr'
    filter_upwards [d] with x dx
    rw [dx.second.deriv, mul_assoc 2 (Z x)⁻¹]

theorem mass_boundary : Boundary (orderParam Z) c 0 0 (2 * Z (2*c) / K^2) := by
  have h := H.doubled.mul H.inverse_square
  simp only [mul_zero, add_zero, zero_add, twice, inv_pow, ← div_eq_mul_inv] at h
  rw [show Z (2*c) * (2 / K^2) = 2 * Z (2*c) / K^2 by ring] at h
  exact h

theorem eventual_regular : ∀ᶠ x in 𝓝[>] c, Regular Z x := by
  filter_upwards [self_mem_nhdsWithin, H.mass_boundary.value.eventually (gt_mem_nhds zero_lt_one)]
    with x hx hm
  have h₂ : c < 2*x := by change c < x at hx; linarith [H.cpos]
  exact ⟨H.positive hx, H.positive h₂, hm, ⟨_, _, H.shape.jet hx⟩, ⟨_, _, H.shape.jet h₂⟩⟩

theorem surplus (a : Statistics) :
    Tendsto (deltaC (sectors Z a)) (𝓝[>] c) (𝓝 (4 * c^2 * Z (2*c) / K^2)) := by
  have m := H.mass_boundary
  have t : Tendsto (fun x => x ^ 2) (𝓝[>] c) (𝓝 (c^2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.pow _)
  have w := (m.value.pow 2).const_sub 1
  have h := t.mul ((((m.second.mul w).add
    ((m.value.const_mul 2).mul (m.first.pow 2))).const_mul 2).div (w.pow 2) (by norm_num))
  rw [show c^2 * (2 * (2 * Z (2*c) / K^2 * (1 - (0:ℝ)^2) + 2*0*0^2) /
    (1 - 0^2)^2) = 4 * c^2 * Z (2*c) / K^2 by ring] at h
  exact h.congr' (H.eventual_regular.mono fun _ r => (deltaC_jet r a r.mass.jet).symm)

end Critical

/-- Universal surplus law for a nonempty Beurling prime spectrum. -/
theorem PrimeSystem.hagedorn_surplus {ι : Type*} {c K : ℝ} (P : PrimeSystem ι c)
    (hc : 0 < c) (hK : 0 < K) (hp : SimplePole P.Z c K) (a : Statistics) :
    Tendsto (deltaC (sectors P.Z a)) (𝓝[>] c) (𝓝 (4 * c^2 * P.Z (2*c) / K^2)) :=
  (Critical.mk hc hK (fun _ => P.positive) P.shape hp).surplus a

end PrimonParity
