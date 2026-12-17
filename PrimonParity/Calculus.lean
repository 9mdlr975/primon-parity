import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# A local second-derivative calculus

The first derivative is required on a neighbourhood. This avoids any appeal to
the value assigned by `deriv` at a point of nondifferentiability.
-/

noncomputable section
open Filter Topology
namespace PrimonParity

/-- A specified first and second derivative at a real point. -/
structure HasD2 (f : ℝ → ℝ) (x p q : ℝ) : Prop where
  near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y
  first : HasDerivAt f p x
  second : HasDerivAt (deriv f) q x

namespace HasD2

variable {f g : ℝ → ℝ} {x p q r s : ℝ}

theorem mk' {df : ℝ → ℝ} (d : ∀ᶠ y in 𝓝 x, HasDerivAt f (df y) y)
    (d' : HasDerivAt df q x) : HasD2 f x (df x) q :=
  ⟨d.mono fun _ h => h.differentiableAt, d.self_of_nhds,
    d'.congr_of_eventuallyEq (d.mono fun _ h => h.deriv)⟩

theorem congr (h : HasD2 f x p q) (e : g =ᶠ[𝓝 x] f) : HasD2 g x p q :=
  ⟨(h.near.and (eventually_eventually_nhds.mpr e)).mono fun _ h =>
      h.1.congr_of_eventuallyEq h.2,
   h.first.congr_of_eventuallyEq e, h.second.congr_of_eventuallyEq e.deriv⟩

theorem convert (h : HasD2 f x p q) (hp : p = r) (hq : q = s) : HasD2 f x r s :=
  hp ▸ hq ▸ h

theorem const (x a : ℝ) : HasD2 (fun _ => a) x 0 0 :=
  mk' (df := fun _ => 0) (Eventually.of_forall fun y => hasDerivAt_const y a)
    (hasDerivAt_const x 0)

theorem ident (x : ℝ) : HasD2 (fun y => y) x 1 0 :=
  mk' (df := fun _ => 1) (Eventually.of_forall fun y => hasDerivAt_id' y) (hasDerivAt_const x 1)

theorem add (h : HasD2 f x p q) (k : HasD2 g x r s) :
    HasD2 (fun y => f y + g y) x (p + r) (q + s) := by
  refine ⟨(h.near.and k.near).mono fun _ d => d.1.add d.2, h.first.fun_add k.first, ?_⟩
  apply (h.second.fun_add k.second).congr_of_eventuallyEq
  exact (h.near.and k.near).mono fun _ d => (d.1.hasDerivAt.fun_add d.2.hasDerivAt).deriv

theorem sub (h : HasD2 f x p q) (k : HasD2 g x r s) :
    HasD2 (fun y => f y - g y) x (p - r) (q - s) := by
  refine ⟨(h.near.and k.near).mono fun _ d => d.1.sub d.2, h.first.fun_sub k.first, ?_⟩
  apply (h.second.fun_sub k.second).congr_of_eventuallyEq
  exact (h.near.and k.near).mono fun _ d => (d.1.hasDerivAt.fun_sub d.2.hasDerivAt).deriv

theorem mul (h : HasD2 f x p q) (k : HasD2 g x r s) :
    HasD2 (fun y => f y * g y) x (p * g x + f x * r) (q * g x + 2 * p * r + f x * s) := by
  refine ⟨(h.near.and k.near).mono fun _ d => d.1.mul d.2, h.first.fun_mul k.first, ?_⟩
  have d := (h.second.fun_mul k.first).fun_add (h.first.fun_mul k.second)
  rw [h.first.deriv, k.first.deriv,
    show q * g x + p * r + (p * r + f x * s) = q * g x + 2 * p * r + f x * s by ring] at d
  apply d.congr_of_eventuallyEq
  exact (h.near.and k.near).mono fun _ e => (e.1.hasDerivAt.fun_mul e.2.hasDerivAt).deriv

theorem scale (h : HasD2 f x p q) (a : ℝ) :
    HasD2 (fun y => a * f y) x (a * p) (a * q) := by
  simpa using (const x a).mul h

theorem neg (h : HasD2 f x p q) : HasD2 (fun y => -f y) x (-p) (-q) := by
  simpa using h.scale (-1)

theorem square (h : HasD2 f x p q) :
    HasD2 (fun y => f y ^ 2) x (2 * f x * p) (2 * p ^ 2 + 2 * f x * q) := by
  simp only [sq]
  exact (h.mul h).convert (by ring) (by ring)

theorem inv (h : HasD2 f x p q) (hx : f x ≠ 0) :
    HasD2 (fun y => (f y)⁻¹) x (-p / f x ^ 2) ((2 * p ^ 2 - f x * q) / f x ^ 3) := by
  have H := h.near.and (h.first.continuousAt.eventually_ne hx)
  refine ⟨H.mono fun _ d => d.1.inv d.2, h.first.inv hx, ?_⟩
  have d := h.second.neg.div (h.first.pow 2) (pow_ne_zero 2 hx)
  simp only [Pi.pow_apply, Pi.neg_apply] at d
  rw [h.first.deriv, show (-q * f x ^ 2 - -p * (↑(2 : ℕ) * f x ^ (2 - 1 : ℕ) * p)) /
      (f x ^ 2) ^ 2 = (2 * p ^ 2 - f x * q) / f x ^ 3 by
        norm_num
        field_simp
        ring] at d
  exact d.congr_of_eventuallyEq (H.mono fun _ e => (e.1.hasDerivAt.inv e.2).deriv)

theorem log (h : HasD2 f x p q) (hx : f x ≠ 0) :
    HasD2 (fun y => Real.log (f y)) x (p / f x) ((q * f x - p ^ 2) / f x ^ 2) := by
  have H := h.near.and (h.first.continuousAt.eventually_ne hx)
  refine ⟨H.mono fun _ d => d.1.log d.2, h.first.log hx, ?_⟩
  have d := h.second.div h.first hx
  rw [h.first.deriv, ← sq] at d
  exact d.congr_of_eventuallyEq (H.mono fun _ e => (e.1.hasDerivAt.log e.2).deriv)

theorem exp (h : HasD2 f x p q) :
    HasD2 (fun y => Real.exp (f y)) x (Real.exp (f x) * p) (Real.exp (f x) * (p^2 + q)) := by
  refine ⟨h.near.mono fun _ d => d.exp, h.first.exp, ?_⟩
  have d := h.first.exp.fun_mul h.second
  rw [h.first.deriv, show Real.exp (f x) * p * p + Real.exp (f x) * q =
    Real.exp (f x) * (p^2 + q) by ring] at d
  exact d.congr_of_eventuallyEq (h.near.mono fun _ e => e.hasDerivAt.exp.deriv)

theorem dilate {a : ℝ} (h : HasD2 f (a * x) p q) :
    HasD2 (fun y => f (a * y)) x (p * a) (q * a ^ 2) := by
  have D (y : ℝ) : HasDerivAt (fun z => a * z) a y := by
    simpa using (hasDerivAt_id' y).const_mul a
  have H := (D x).continuousAt.eventually h.near
  refine ⟨H.mono fun y e => (e.hasDerivAt.comp y (D y)).differentiableAt,
    h.first.comp x (D x), ?_⟩
  rw [sq, ← mul_assoc]
  exact ((h.second.comp x (D x)).mul_const a).congr_of_eventuallyEq
    (H.mono fun y e => (e.hasDerivAt.comp y (D y)).deriv)

end HasD2
end PrimonParity
