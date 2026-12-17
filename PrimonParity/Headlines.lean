import PrimonParity.BoundarySelections
import PrimonParity.FiniteExistence
import PrimonParity.IdealSpectrum
import PrimonParity.MonotoneThresholds
import PrimonParity.Progressions

/-!
# Parity thermodynamics of Euler gases

The structural projection uses the boson and fermion factorization
of Bakas and Bowick (1991) and Chair (2013), together with the number
parity projection of Jankó, Smith and Ambegaokar (1994). The main
results concern the derivatives, zeros and limits after projection.

* `rational_critical_point` locates the unique zero and both strict maxima.
* `rational_boundary` gives the divergent capacities and the finite excess.
* `PrimeSystem.regular_surplus` gives the general regular-variation law.
* `truncation_reversal` and `Prefix.strict_convergence` classify all prefixes.
* `gaussian_field_reversal` and `real_field_multi_reversal` use actual ideals.
* `quadratic_progression` gives unbounded re-entrance in degree two.
* `recurrent_selections` gives infinite oscillation for ordinary prime subsets.

All temperatures use kB = 1. A statistics parameter is universally
quantified, so capacities and maxima in both gases concern the same point.
-/

noncomputable section
open Set Real Topology Filter
namespace PrimonParity

/-- Preliminary identities at every physical inverse temperature. -/
theorem rational_structure {b : ℝ} (hb : 1 < b) :
    orderParam zeta b ∈ Ioo (0:ℝ) 1 ∧
    potential zeta b = 2 * ∑' p : Nat.Primes, artanh ((p.val:ℝ)^(-b)) ∧
    (∀ a, logRatio (sectors zeta a) b = 2 * artanh (orderParam zeta b)) ∧
    deltaF (sectors zeta .boson) b = deltaF (sectors zeta .fermion) b ∧
    deltaU (sectors zeta .boson) b = deltaU (sectors zeta .fermion) b ∧
    deltaS (sectors zeta .boson) b = deltaS (sectors zeta .fermion) b ∧
    deltaC (sectors zeta .boson) b = deltaC (sectors zeta .fermion) b :=
  ⟨⟨(zeta_regular hb).mass_pos,(zeta_regular hb).lt⟩,
    zeta_potential hb,logRatio_eq (zeta_regular hb),parity_invariance (zeta_regular hb)⟩

/-- Both directions of the global sign pattern, the rational enclosures,
uniqueness against every physical temperature, and the two strict maxima. -/
theorem rational_critical_point :
    ∃! t, CriticalTemperature zeta t ∧
      t ∈ Ioo (599165608248411041090238632391632379599054 / 10^42) (599165608248411041090238632391632379599055 / 10^42) ∧
      t⁻¹ ∈ Ioo (16689876492133457708276253116187275583706702 / 10^43) (16689876492133457708276253116187275583706703 / 10^43) ∧
      ∀ a, (∀ T ∈ Ioo (0:ℝ) 1, atTemp (deltaC (sectors zeta a)) T = 0 ↔ T = t) ∧
        StrictPeak (excess energy (sectors zeta a)) t ∧
        StrictPeak (excess entropy (sectors zeta a)) t := by
  obtain ⟨t,⟨d,l,r⟩,h⟩ := rational_reversal
  exact ⟨t,⟨d,l,r,fun a => ⟨fun _ ht => d.unique a ht,
    d.maxima (fun _ e => zeta_regular e) a⟩⟩, fun x hx => h x ⟨hx.1,hx.2.1,hx.2.2.1⟩⟩

private theorem unbounded_of_leading {f : ℝ → ℝ}
    (h : Tendsto (fun t => (1-t)^2 * f t) (𝓝[<] 1) (𝓝 1)) :
    Tendsto f (𝓝[<] 1) atTop := by
  have d : Tendsto (fun t => (1-t)^2) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have e : Tendsto (fun t => t) (𝓝[<] (1:ℝ)) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (e.const_sub 1).pow 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_pos (sub_pos.mpr (show t < 1 from ht)) 2
  apply (d.inv_tendsto_nhdsGT_zero.atTop_mul_pos zero_lt_one h).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e := (pow_pos (sub_pos.mpr (show t < 1 from ht)) 2).ne'
  exact inv_mul_cancel_left₀ e _

/-- Both capacities diverge with leading coefficient one. Their difference
converges to the Basel constant. -/
theorem rational_boundary (a : Statistics) :
    let E := atTemp (capacity (sectors zeta a).plus)
    let O := atTemp (capacity (sectors zeta a).minus)
    Tendsto E (𝓝[<] 1) atTop ∧ Tendsto O (𝓝[<] 1) atTop ∧
    Tendsto (fun t => (1-t)^2 * E t) (𝓝[<] 1) (𝓝 1) ∧
    Tendsto (fun t => (1-t)^2 * O t) (𝓝[<] 1) (𝓝 1) ∧
    Tendsto (fun t => E t - O t) (𝓝[<] 1) (𝓝 (4*zeta 2)) ∧
    4*zeta 2 = 2*π^2/3 := by
  obtain ⟨h,g⟩ := zeta_divergence a
  exact ⟨unbounded_of_leading h,unbounded_of_leading g,h,g,(zeta_surplus_beta a).comp temp_tendsto,
    by rw [zeta_two]; ring⟩

/-- Common residue law for all ideal spectra, with no assumption on zeros. -/
theorem ideal_surplus (K : Type*) [Field K] [NumberField K] (a : Statistics) :
    Tendsto (deltaC (sectors (dedekind K) a)) (𝓝[>] 1)
      (𝓝 (4*(NumberField.dedekindZeta K 2).re / NumberField.dedekindZeta_residue K ^ 2)) := by
  have e := dedekind_complex K (by norm_num : (1:ℝ)<2)
  rw [Complex.ofReal_ofNat] at e
  rw [← e,Complex.ofReal_re]
  exact number_field_surplus K a

/-- A reduced progression of prime parameters, giving pairwise
non-isomorphic real quadratic fields with arbitrarily many crossings. -/
theorem quadratic_progression (n : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ r m : ℕ, 0 < m ∧ r.Coprime m ∧ {p | Nat.Prime p ∧ p ≡ r [MOD m]}.Infinite ∧
      ∀ p : ℕ, p.Prime → p ≡ r [MOD m] → ∃ P : RealFamily.Parameter,
        P.p = p ∧ Module.finrank ℚ P.K = 2 ∧ NumberField.IsTotallyReal P.K ∧
        NumberField.discr P.K = 8*(p:ℤ) ∧
        ∀ σ, AtLeastReversals (deltaC (sectors (dedekind P.K) σ)) n a :=
  RealFamily.progression n ha

open Selection in
/-- Infinite sign changes and roots at a genuine convergence boundary,
with slower growth than a simple pole. -/
theorem recurrent_selections :
    Dense {s : Mask | twoSided s ∧ (∀ x, Summable ((gas s).q x) ↔ 1 < x) ∧
      Tendsto (gas s).Z (𝓝[>] 1) atTop ∧ Tendsto (fun x => (x-1)*(gas s).Z x) (𝓝[>] 1) (𝓝 0) ∧
      ∀ σ, ReentersAtOne (deltaC (sectors (gas s).Z σ)) ∧
        ∀ a : ℝ, 1 < a → {x ∈ Ioo 1 a | deltaC (sectors (gas s).Z σ) x = 0}.Infinite} := by
  apply typical_dense.mono
  intro s hs
  obtain ⟨d,z,r,e⟩ := typical_boundary hs
  have t := (frequent_mem hs.1).1
  obtain ⟨i,hi⟩ := t.1.nonempty
  let _ : Nonempty (Indices s) := ⟨⟨i,hi⟩⟩
  exact ⟨t,d,z,r,fun σ => ⟨e σ,fun _ ha =>
    (e σ).infinite_zeros ((gas s).continuous_deltaC σ) ha⟩⟩

end PrimonParity
