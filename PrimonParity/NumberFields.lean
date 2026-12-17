import PrimonParity.Divergence
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Number fields

The positive spectrum consists of integral ideals grouped by absolute norm.
Mathlib's class number formula supplies the residue. We need no functional
equation and no hypothesis on zeros.
-/

noncomputable section
open Filter Topology NumberField Ideal Asymptotics nonZeroDivisors
namespace PrimonParity

variable (K : Type*) [Field K] [NumberField K]

def idealCount (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

private theorem ideal_count_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, idealCount K k =
      (Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ) := by
  unfold idealCount
  rw [← Nat.cast_sum]
  congr 1
  -- Regroup ideals as in Mathlib's proof of the class number formula.
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem ideal_count_limit :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, idealCount K k) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  apply ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr
  intro n
  simp only [Function.comp_apply, Nat.cast_le, ideal_count_sum]

private theorem ideal_summable {b : ℝ} (hb : 1 < b) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) b := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
    (fun _ => Nat.cast_nonneg _) zero_le_one hb
  exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (a := dedekindZeta_residue K) (by simpa using ideal_count_limit K)

private theorem ideal_term (b : ℝ) (n : ℕ) :
    ((idealCount K (n+1) * Real.exp (-b * Real.log (n+1 : ℝ)) : ℝ) : ℂ) =
    LSeries.term (fun m => (idealCount K m : ℂ)) b (n+1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
    mul_comm (-b), ← Real.rpow_def_of_pos (by positivity), Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.cpow_neg,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_succ,
    div_eq_mul_inv]

def idealSpectrum : Spectrum ℕ 1 where
  level n := Real.log (n+1 : ℝ)
  weight n := idealCount K (n+1)
  level_nn n := Real.log_nonneg (by simp)
  weight_nn _ := Nat.cast_nonneg _
  convergence := by
    intro b hb
    rw [← Complex.summable_ofReal]
    simp_rw [ideal_term]
    exact (summable_nat_add_iff 1).mpr (ideal_summable K hb)

def dedekind (b : ℝ) := (idealSpectrum K).moment 0 b

theorem dedekind_complex {b : ℝ} (hb : 1 < b) :
    (dedekind K b : ℂ) = dedekindZeta K b := by
  have hs : Summable (LSeries.term (fun n => (idealCount K n : ℂ)) b) := ideal_summable K hb
  change _ = ∑' n, LSeries.term (fun m => (idealCount K m : ℂ)) b n
  rw [hs.tsum_eq_zero_add, LSeries.term_zero, zero_add, dedekind, Spectrum.moment, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  simp only [Spectrum.term, pow_zero, mul_one]
  exact ideal_term K b n

theorem dedekind_pos {b : ℝ} (hb : 1 < b) : 0 < dedekind K b := by
  apply ((idealSpectrum K).summable 0 hb).tsum_pos ((idealSpectrum K).term_nn _ _) 0
  simp [Spectrum.term, idealSpectrum, idealCount, absNorm_eq_one_iff]

theorem dedekind_critical : Critical (dedekind K) 1 (dedekindZeta_residue K) := by
  refine ⟨zero_lt_one, dedekindZeta_residue_pos K, fun _ => dedekind_pos K, (idealSpectrum K).shape, ?_⟩
  apply tendsto_ofReal_iff.mp
  apply (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [Complex.ofReal_mul, dedekind_complex K hb, Complex.ofReal_sub, Complex.ofReal_one]

/-- The class-number residue enters quadratically in the parity surplus. -/
theorem number_field_surplus (a : Statistics) :
    Tendsto (deltaC (sectors (dedekind K) a)) (𝓝[>] 1)
      (𝓝 (4 * dedekind K 2 / dedekindZeta_residue K ^ 2)) := by
  simpa using (dedekind_critical K).surplus a

theorem number_field_divergence (a : Statistics) :
    Tendsto (fun b => (b - 1)^2 * capacity (sectors (dedekind K) a).plus b) (𝓝[>] 1) (𝓝 1) ∧
    Tendsto (fun b => (b - 1)^2 * capacity (sectors (dedekind K) a).minus b) (𝓝[>] 1) (𝓝 1) := by
  simpa using (dedekind_critical K).divergence a

end PrimonParity
