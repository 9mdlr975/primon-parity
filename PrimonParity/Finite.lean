import PrimonParity.GeneralEuler

/-!
# Finite spectra and a sign test without hyperbolic functions
-/

noncomputable section
open Real Filter Topology Set
namespace PrimonParity

def indicator (m v w : ℝ) := (1 + m^2) * v^2 - (1 - m^2) * w

theorem sign_indicator {Z : ℝ → ℝ} {x v w : ℝ} (h : Regular Z x) (hx : 0 < x)
    (d : HasD2 (potential Z) x (-v) w) (a : Statistics) :
    SignType.sign (deltaC (sectors Z a) x) = SignType.sign (indicator (orderParam Z x) v w) := by
  have pos := sub_pos.mpr (pow_lt_one₀ h.mass_pos.le h.lt (show (2:ℕ) ≠ 0 by decide))
  have e : indicator (orderParam Z x) v w = (1 - orderParam Z x ^ 2) * test (potential Z) x := by
    rw [test, d.first.deriv, d.second.deriv, coth_potential h, indicator, neg_sq]
    field_simp
  rw [e, sign_mul, sign_pos pos, one_mul, universal_sign h hx]

/-- The contributions to minus the first derivative and to the second derivative of
the potential, in terms of the energy and its Boltzmann factor. -/
def speed (e t : ℝ) := 2 * e * t / (1 - t^2)

def accel (e t : ℝ) := 2 * e^2 * t * (1 + t^2) / (1 - t^2)^2

def bias (t : ℝ) := (1-t)/(1+t)

theorem boltzmann_jet (e x : ℝ) :
    HasD2 (fun b => exp (-b*e)) x (-e * exp (-x*e)) (e^2 * exp (-x*e)) := by
  have d := ((HasD2.ident x).scale (-e)).exp
  have e' : (fun y => exp (-e*y)) = (fun y => exp (-y*e)) := by
    ext y
    congr 1
    ring
  rw [e', show -e * x = -x * e by ring] at d
  exact d.convert (by ring) (by ring)

theorem single_jet {e x : ℝ} (h : exp (-x*e) < 1) :
    HasD2 (fun b => log (1 + exp (-b*e)) - log (1 - exp (-b*e))) x
      (-speed e (exp (-x*e))) (accel e (exp (-x*e))) := by
  have A : 1 + exp (-x*e) ≠ 0 := by positivity
  have B : 1 - exp (-x*e) ≠ 0 := (sub_pos.mpr h).ne'
  have d := boltzmann_jet e x
  have D := (((HasD2.const x 1).add d).log A).sub (((HasD2.const x 1).sub d).log B)
  have m : 1 - exp (-x*e)^2 = (1 + exp (-x*e)) * (1 - exp (-x*e)) := by ring
  refine D.convert ?_ ?_ <;> generalize exp (-x*e) = y at A B m ⊢
  · rw [speed, m]
    field_simp [A,B]
    ring
  · rw [accel, m]
    field_simp [A,B]
    ring

theorem HasD2.sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {x : ℝ} {p q : ι → ℝ}
    (h : ∀ i, HasD2 (f i) x (p i) (q i)) :
    HasD2 (fun b => ∑ i, f i b) x (∑ i, p i) (∑ i, q i) := by
  have d : ∀ᶠ y in 𝓝 x, HasDerivAt (fun b => ∑ i, f i b) (∑ i, deriv (f i) y) y :=
    (eventually_all.mpr fun i => (h i).near).mono fun _ e =>
      HasDerivAt.fun_sum (fun i _ => (e i).hasDerivAt)
  refine ⟨d.mono fun _ a => a.differentiableAt, HasDerivAt.fun_sum (fun i _ => (h i).first), ?_⟩
  exact (HasDerivAt.fun_sum (A := fun i => deriv (f i)) (fun i _ => (h i).second)).congr_of_eventuallyEq
    (d.mono fun _ a => a.deriv)

namespace PrimeSystem
variable {ι : Type*} {c b : ℝ} (P : PrimeSystem ι c)

theorem continuous_deltaC [Nonempty ι] (a : Statistics) :
    ContinuousOn (deltaC (sectors P.Z a)) (Ioi c) := by
  intro x hx
  have h := P.regular hx
  have m := h.mass.cont
  have t := h.pot.cont
  have f := (P.oddPowers.deriv_moment 1 hx).continuousAt
  have g := (P.oddPowers.deriv_moment 2 hx).continuousAt
  have den := sub_pos.mpr (pow_lt_one₀ h.mass_pos.le h.lt (show (2:ℕ) ≠ 0 by decide))
  have cs : ContinuousAt (fun y => sinh (potential P.Z y)) x := by
    simp only [sinh_eq]
    exact (t.rexp.sub t.neg.rexp).div_const _
  have k := ((continuousAt_id.pow 2).div cs (sinh_potential_pos h).ne').mul
    ((((continuousAt_const (y := (1:ℝ))).add (m.pow 2)).div (continuousAt_const.sub (m.pow 2)) den.ne').mul
      (f.neg.pow 2) |>.sub g)
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.congr k
  filter_upwards [lt_mem_nhds (show c < x from hx)] with y hy
  rw [universal_criterion (P.regular hy), test, coth_potential (P.regular hy),
    (P.potential_jet hy).first.deriv, (P.potential_jet hy).second.deriv]
  rfl

variable [Fintype ι]

theorem mass_product (hb : c < b) : orderParam P.Z b = ∏ i, bias (P.q b i) := by
  rw [orderParam, Z, Z, tprod_fintype, tprod_fintype, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have ha := P.q_pos b i
  have hd := sub_pos.mpr (P.q_lt hb i)
  rw [bias, P.q_double, show 1 - P.q b i ^ 2 = (1 - P.q b i)*(1 + P.q b i) by ring]
  field_simp

theorem finite_jet (hb : c < b) :
    HasD2 (potential P.Z) b (-(∑ i, speed (log (P.norm i)) (P.q b i)))
      (∑ i, accel (log (P.norm i)) (P.q b i)) := by
  simp_rw [P.q_exp]
  rw [← Finset.sum_neg_distrib]
  have e (i : ι) : exp (-b * log (P.norm i)) < 1 := (P.q_exp b i) ▸ P.q_lt hb i
  apply (HasD2.sum (fun i => single_jet (e i))).congr
  filter_upwards [lt_mem_nhds hb] with x hx
  rw [← (P.gap_sum hx).tsum_eq, tsum_fintype]
  simp_rw [P.q_exp]

theorem finite_sign [Nonempty ι] (hb : c < b) (a : Statistics) :
    SignType.sign (deltaC (sectors P.Z a) b) = SignType.sign
      (indicator (∏ i, bias (P.q b i))
        (∑ i, speed (log (P.norm i)) (P.q b i))
        (∑ i, accel (log (P.norm i)) (P.q b i))) := by
  rw [← P.mass_product hb]
  exact sign_indicator (P.regular hb) (P.beta_pos hb) (P.finite_jet hb) a

end PrimeSystem

/-- A finite list of energies, viewed as a prime-norm system. -/
def finiteGas {ι : Type*} [Finite ι] (e : ι → ℝ) (h : ∀ i, 0 < e i) : PrimeSystem ι 0 where
  norm i := exp (e i)
  gt_one i := Real.one_lt_exp_iff.mpr (h i)
  nonneg := le_rfl
  summable _ := by
    let _ := Fintype.ofFinite ι
    exact (hasSum_fintype _).summable

end PrimonParity
