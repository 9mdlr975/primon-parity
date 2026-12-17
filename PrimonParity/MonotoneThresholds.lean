import PrimonParity.ThresholdGrid

/-!
# Strict convergence from below

Each additional rational prime moves the reversal strictly toward the
limiting temperature. The statement is restricted to k ≥ 2, the exact
range in which a reversal exists.
-/

noncomputable section
open Set Filter Topology
namespace PrimonParity.Prefix

theorem step_strict {k : ℕ} (hk : 2 ≤ k) : β (k+1) < β k := by
  by_cases h : k < 10
  · exact Cache.small_step k hk h
  by_cases h' : k < 21
  · exact Cache.middle_step₁ k (by omega) h'
  by_cases h'' : k < 128
  · exact Cache.middle_step₂ k (by omega) h''
  exact step_large (by omega)

theorem beta_anti : StrictAntiOn β (Ici 2) := by
  intro k hk l hl₀ hkl
  clear hl₀
  have g : 2 ≤ k := hk
  induction l, hkl using Nat.le_induction with
  | base => exact step_strict g
  | succ l hl ih => exact (step_strict (by omega)).trans ih

theorem temperature_mono : StrictMonoOn temperature (Ici 2) := by
  intro k hk l hl hkl
  exact (inv_lt_inv₀ (beta_spec hk).2.above (beta_spec hl).2.above).mpr (beta_anti hk hl hkl)

theorem below_limit {k : ℕ} (hk : 2 ≤ k) : temperature k < fullTemperature := by
  have h : 2 ≤ k+1 := by omega
  apply lt_of_lt_of_le (temperature_mono hk h (Nat.lt_succ_self k))
  apply ge_of_tendsto temperature_limit
  filter_upwards [eventually_ge_atTop (k+1)] with m hm
  exact temperature_mono.monotoneOn h (h.trans hm) hm

/-- Strict monotone convergence of the finite reversal sequence, with the
critical temperature of the full gas as its exact limit. -/
theorem strict_convergence :
    (∀ k ≥ 2, CriticalTemperature (truncation k).Z (temperature k) ∧
      temperature k < fullTemperature) ∧
    StrictMonoOn temperature (Ici 2) ∧
    Tendsto temperature atTop (𝓝 fullTemperature) ∧ CriticalTemperature zeta fullTemperature :=
  ⟨fun _ h => ⟨critical h,below_limit h⟩,temperature_mono,temperature_limit,full_critical⟩

end PrimonParity.Prefix
