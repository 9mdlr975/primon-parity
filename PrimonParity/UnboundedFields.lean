import PrimonParity.FieldWindows

/-!
# Unbounded re-entrance in totally real quadratic fields

A limiting splitting pattern is only a device for choosing finitely many
strict sign tests. We pass each finite list to genuine fields ℚ(√(2p))
by prescribing longer and longer initial segments. The prime parameter
can be taken arbitrarily large.
-/

noncomputable section
open Set Filter Topology NumberField
namespace PrimonParity.RealFamily
open Selection

theorem Parameter.positive (P : Parameter) : 0 < P.rad.d := by
  have h := P.isPrime.pos
  change 0 < 2 * (P.p:ℤ)
  positivity

theorem approximate (s : Mask) :
    ∃ P : ℕ → Parameter, (∀ k, k < (P k).p) ∧
      Tendsto (fun k => profile (P k)) atTop (𝓝 (pattern s)) := by
  choose P u e using fun k => prescribe s k k
  refine ⟨P,u,tendsto_pi_nhds.mpr fun i => ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk using (e k i hk).symm

theorem realize {s : Mask} (h : ReentersAtOne (scoreOf (pattern s)))
    {P : ℕ → Parameter} (hp : Tendsto (fun k => profile (P k)) atTop (𝓝 (pattern s)))
    (n : ℕ) {a : ℝ} (ha : 1 < a) : ∀ᶠ k in atTop,
    ∀ σ, AtLeastReversals (deltaC (sectors (dedekind (P k).K) σ)) n a := by
  obtain ⟨l,r,g,d⟩ := h.intervals ha
  have e : ∀ᶠ k in atTop, ∀ i : Fin n,
      0 < scoreOf (profile (P k)) (l i) ∧ scoreOf (profile (P k)) (r i) < 0 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨p,q,_,u,v⟩ := g i
    exact ((((score_cont p).tendsto _).comp hp).eventually (lt_mem_nhds u)).and
      ((((score_cont (p.trans q)).tendsto _).comp hp).eventually (gt_mem_nhds v))
  filter_upwards [e] with k hk σ
  refine ⟨fun i => l i,fun i => r i,fun i => ?_,fun i j => d i j⟩
  obtain ⟨p,q,u,_⟩ := g i
  have a₁ : 0 < deltaC (sectors (dedekind (P k).K) σ) (l i) := by
    rw [← sign_eq_one_iff, actual_sign _ _ p, sign_eq_one_iff]
    exact (hk i).1
  have a₂ : deltaC (sectors (dedekind (P k).K) σ) (r i) < 0 := by
    rw [← sign_eq_neg_one_iff, actual_sign _ _ (p.trans q), sign_eq_neg_one_iff]
    exact (hk i).2
  exact ⟨p,q,u,a₁,a₂,intermediate_value_Ioo' q.le
    ((actual_cont (P k) σ).mono fun _ hx => p.trans_le hx.1) ⟨a₂,a₁⟩⟩

/-- A single sequence of prime parameters works for every finite number of
crossings and every fixed right neighbourhood of 1. -/
theorem recurrent_sequence :
    ∃ P : ℕ → Parameter, (∀ k, k < (P k).p) ∧
      ∀ (n : ℕ) (a : ℝ), 1 < a → ∀ᶠ k in atTop,
        ∀ σ, AtLeastReversals (deltaC (sectors (dedekind (P k).K) σ)) n a := by
  obtain ⟨s,h⟩ := recurrent_pattern
  obtain ⟨P,t,g⟩ := approximate s
  exact ⟨P,t,fun n _ ha => realize h g n ha⟩

end PrimonParity.RealFamily

namespace PrimonParity

/-- No uniform upper bound is possible even for totally real fields of
degree two and even for changes confined to 1 < β < a. -/
theorem unbounded_quadratic_reversals (n N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ P : RealFamily.Parameter, N < P.p ∧ Module.finrank ℚ P.K = 2 ∧ IsTotallyReal P.K ∧
      ∀ σ, AtLeastReversals (deltaC (sectors (dedekind P.K) σ)) n a := by
  obtain ⟨P,h,g⟩ := RealFamily.recurrent_sequence
  obtain ⟨k,hk,ok⟩ := ((eventually_ge_atTop N).and (g n a ha)).exists
  exact ⟨P k,hk.trans_lt (h k),(P k).rad.degree,(P k).rad.totallyReal (P k).positive,ok⟩

end PrimonParity
