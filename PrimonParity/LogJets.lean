import PrimonParity.Centered
import PrimonParity.ColdTail

/-!
# Logarithmic jets and the full rational spectrum

These identities recover the first three odd-power moments from the
regularized functions A and B. A separate eta identity controls the full
prime-power transform up to the pole.
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity

namespace Jet

def logarithm (u : Jet ℝ) : Jet ℝ :=
  let p := u.d / u.v
  let q := u.e / u.v
  ⟨log u.v, p, q - p^2, u.f / u.v - 3*q*p + 2*p^3⟩

def centered (u : Jet ℝ) (t : ℝ) := -u.f - 2*t*u.e - t^2*u.d

def combo (u : Jet ℝ) (s : ℝ) := u.d + 2*s*u.e + s^2*u.f

end Jet

namespace Tracks
variable {x : ℝ} {A B : ℝ → Jet ℝ}

theorem logarithm (h : Tracks A x) (hx : (A x).v ≠ 0) :
    Tracks (fun t => (A t).logarithm) x := by
  have p := h.second.div h.first hx
  refine ⟨h.first.log hx, ?_, ?_⟩
  · convert! p using 1
    simp only [Jet.logarithm]
    field_simp
  · convert! (h.third.div h.first hx).fun_sub (p.pow 2) using 1
    simp only [Jet.logarithm, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.div_apply]
    field_simp
    ring

theorem equal {c : ℝ} (a : ∀ t, c < t → Tracks A t) (b : ∀ t, c < t → Tracks B t)
    (e : ∀ t, c < t → (A t).v = (B t).v) (hx : c < x) : A x = B x := by
  have d (t) (ht : c < t) : (A t).d = (B t).d :=
    (a t ht).first.unique ((b t ht).first.congr_of_eventuallyEq ((lt_mem_nhds ht).mono e))
  have f (t) (ht : c < t) : (A t).e = (B t).e :=
    (a t ht).second.unique ((b t ht).second.congr_of_eventuallyEq ((lt_mem_nhds ht).mono d))
  have g := (a x hx).third.unique ((b x hx).third.congr_of_eventuallyEq ((lt_mem_nhds hx).mono f))
  exact Jet.mk.injEq .. |>.mpr ⟨e x hx, d x hx, f x hx, g⟩

end Tracks

namespace Spectrum

variable {ι : Type*} {c x : ℝ} (P : Spectrum ι c)

def jet3 (t : ℝ) : Jet ℝ := ⟨P.moment 0 t, -P.moment 1 t, P.moment 2 t, -P.moment 3 t⟩

theorem tracks (hx : c < x) : Tracks P.jet3 x := by
  refine ⟨P.deriv_moment 0 hx, ?_, P.deriv_moment 2 hx⟩
  simpa only [neg_neg] using! (P.deriv_moment 1 hx).fun_neg

theorem center_eq (t : ℝ) : P.centered x t = (P.jet3 x).centered t := by
  simp [centered, Jet.centered, jet3]

end Spectrum

namespace Prefix
variable {b : ℝ}

theorem A_pos (hb : 1 < b) : (0:ℝ) < (Model.rational.A b).v := by
  have e := Model.rational.chart.repr hb
  have h := (Model.rational.regular hb).mass_pos
  rw [e, div_eq_mul_inv] at h
  exact pos_of_mul_pos_left h (inv_nonneg.mpr (Model.rational.B_pos hb).le)

theorem all_jet (hb : 1 < b) :
    rationalPrimes.allPowers.jet3 b =
      (Model.data .eta b).logarithm.sub (Model.D b).logarithm := by
  have hp {t : ℝ} (h : 1 < t) : 0 < (Model.data .eta t).v := by
    change 0 < Family.eta.value 0 t
    rw [eta_formula h]
    exact mul_pos (correction_pos h) (zeta_regular h).pos
  refine Tracks.equal (B := fun t => (Model.data .eta t).logarithm.sub (Model.D t).logarithm)
    (fun _ h => rationalPrimes.allPowers.tracks h)
    (fun t h => ((Model.data_tracks _ h).logarithm (hp h).ne').sub
      ((Model.D_tracks h).logarithm (by rw [Model.D_value]; exact (correction_pos h).ne'))) ?_ hb
  intro t ht
  change rationalPrimes.allPowers.moment 0 t = log (Family.eta.value 0 t) - log (Model.D t).v
  rw [eta_formula ht, Model.D_value, log_mul (correction_pos ht).ne' (zeta_regular ht).pos.ne',
    add_sub_cancel_left]
  exact (log_exp _).symm.trans (congrArg log (rationalPrimes.Z_eq ht).symm)

theorem odd_jet (hb : 1 < b) :
    rationalPrimes.oddPowers.jet3 b =
      (Model.rational.B b).logarithm.sub (Model.rational.A b).logarithm := by
  refine Tracks.equal (B := fun t =>
    (Model.rational.B t).logarithm.sub (Model.rational.A t).logarithm)
    (fun _ h => rationalPrimes.oddPowers.tracks h)
    (fun t h => ((Model.rational.chart.right h).logarithm (Model.rational.chart.nonzero h)).sub
      ((Model.rational.chart.left h).logarithm (A_pos h).ne')) ?_ hb
  intro t ht
  change rationalPrimes.oddPowers.moment 0 t =
    log (Model.rational.B t).v - log (Model.rational.A t).v
  rw [← rationalPrimes.potential_eq ht]
  change -log (orderParam Model.rational.Z t) = _
  rw [Model.rational.chart.repr ht, log_div (A_pos ht).ne' (Model.rational.chart.nonzero ht),
    neg_sub]

end Prefix
end PrimonParity
