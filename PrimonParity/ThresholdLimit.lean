import PrimonParity.LocalMoments

/-!
# The limit of the initial-segment reversal temperatures

At any fixed inverse temperature above one, the first three odd-power
moments, and hence the sign numerator, converge. The global sign pattern
on both sides of the rational crossing then traps the finite thresholds.
-/

noncomputable section
open Filter Topology Set Real
namespace PrimonParity.Prefix

/-- The inverse threshold for the first k primes, extended by zero for k < 2. -/
def β (k : ℕ) := if hk : 2 ≤ k then (score_crossing hk).choose else 0

def temperature (k : ℕ) := (β k)⁻¹

/-- The inverse threshold of the rational gas. -/
def fullβ := Model.rational.reversal.choose

def fullTemperature := fullβ⁻¹

theorem beta_spec {k : ℕ} (hk : 2 ≤ k) :
    β k ∈ Ioo (1:ℝ) 4 ∧ ReversalAt (score k) 0 (β k) := by
  rw [β,dite_eq_left hk]
  exact (score_crossing hk).choose_spec

theorem full_spec : fullβ ∈ Ioo Model.rational.lower Model.rational.upper ∧
    ∀ a, ReversalAt (deltaC (sectors zeta a)) 1 fullβ :=
  Model.rational.reversal.choose_spec

theorem full_critical : CriticalTemperature zeta fullTemperature :=
  CriticalTemperature.of_reversal full_spec.2

theorem critical {k : ℕ} (hk : 2 ≤ k) :
    CriticalTemperature (truncation k).Z (temperature k) := by
  obtain ⟨b,⟨e,h⟩,_⟩ := truncation_reversal hk
  have p := beta_spec hk
  have d : β k = b := by
    rw [← (h .boson).unique p.2.above, ← sign_eq_zero_iff, sign (by omega) p.2.above,
      p.2.zero,sign_zero]
  rw [temperature,d]
  exact CriticalTemperature.of_reversal
    (fun a => ⟨e.1,(h a).zero,fun _ l => (h a).hot (zero_lt_one.trans l),(h a).cold⟩)

def limiting (b : ℝ) := indicator (orderParam zeta b) (rationalPrimes.oddPowers.moment 1 b)
  (rationalPrimes.oddPowers.moment 2 b)

theorem score_limit {b : ℝ} (h : 1 < b) :
    Tendsto (fun k => score k b) atTop (𝓝 (limiting b)) := by
  have hb := zero_lt_one.trans h
  have m : Tendsto (fun k => mass k b) atTop (𝓝 (orderParam zeta b)) := by
    have e := (moment_limit 0 h).neg.rexp
    rw [← rationalPrimes.potential_eq h,exp_neg_potential (rationalPrimes.regular h)] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [← (truncation k).potential_eq hb,exp_neg_potential (reg hk hb)]
    rfl
  have u : Tendsto (fun k => V k b) atTop (𝓝 (rationalPrimes.oddPowers.moment 1 b)) :=
    (moment_limit 1 h).congr fun _ => (V_eq _ hb).symm
  have v : Tendsto (fun k => W k b) atTop (𝓝 (rationalPrimes.oddPowers.moment 2 b)) :=
    (moment_limit 2 h).congr fun _ => (W_eq _ hb).symm
  exact (((m.pow 2).const_add 1).mul (u.pow 2)).sub (((m.pow 2).const_sub 1).mul v)

theorem beta_limit : Tendsto β atTop (𝓝 fullβ) := by
  have H := full_spec.2 .boson
  have s {b : ℝ} (h : 1 < b) : SignType.sign (deltaC (sectors zeta .boson) b) =
      SignType.sign (limiting b) :=
    sign_indicator (zeta_regular h) (zero_lt_one.trans h) (rationalPrimes.potential_jet h) _
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hb,hu⟩ := exists_between (max_lt ha H.above)
    have t := (max_lt_iff.mp hb).2
    have p := H.hot t hu
    rw [← sign_eq_one_iff,s t,sign_eq_one_iff] at p
    filter_upwards [(score_limit t).eventually (lt_mem_nhds p),eventually_ge_atTop 2] with k e hk
    have K := (beta_spec hk).2
    refine (max_lt_iff.mp hb).1.trans (lt_of_not_ge ?_)
    intro d
    rcases d.eq_or_lt with rfl|l
    · exact e.ne' K.zero
    · exact e.not_ge (K.cold l).le
  · intro b hb
    have t := H.above.trans hb
    have p := H.cold hb
    rw [← sign_eq_neg_one_iff,s t,sign_eq_neg_one_iff] at p
    filter_upwards [(score_limit t).eventually (gt_mem_nhds p),eventually_ge_atTop 2] with k e hk
    have K := (beta_spec hk).2
    apply lt_of_not_ge
    intro d
    rcases d.eq_or_lt with rfl|l
    · exact e.ne K.zero
    · exact e.not_ge (K.hot (zero_lt_one.trans t) l).le

theorem temperature_limit : Tendsto temperature atTop (𝓝 fullTemperature) :=
  beta_limit.inv₀ (zero_lt_one.trans (full_spec.2 .boson).above).ne'

end PrimonParity.Prefix
