import PrimonParity.GeneralEuler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A two-level certificate for the entire cold tail

Writing u,v,w for the first three Laplace moments of the odd prime powers,
the determinant u w − v² is a nonnegative pair sum. A single pair of
levels can dominate the entire hyperbolic correction beyond a cutoff.
-/

noncomputable section
open Real
namespace PrimonParity

namespace Spectrum

variable {ι : Type*} {c a b L : ℝ} (S : Spectrum ι c)

private def shifted (b E : ℝ) :=
  S.moment 2 b - 2 * E * S.moment 1 b + E^2 * S.moment 0 b

private theorem shifted_sum (hb : c < b) (E : ℝ) :
    HasSum (fun i => S.term 0 b i * (S.level i - E)^2) (S.shifted b E) := by
  refine (((S.summable 2 hb).hasSum.sub ((S.summable 1 hb).hasSum.mul_left (2*E))).add
    ((S.summable 0 hb).hasSum.mul_left (E^2))).congr_fun fun i => ?_
  unfold term
  ring

private theorem pair_sum (hb : c < b) :
    HasSum (fun i => S.term 0 b i * S.shifted b (S.level i))
      (2 * (S.moment 0 b * S.moment 2 b - S.moment 1 b ^ 2)) := by
  rw [show 2 * (S.moment 0 b * S.moment 2 b - S.moment 1 b ^ 2) =
    S.moment 2 b * S.moment 0 b - 2*S.moment 1 b*S.moment 1 b +
    S.moment 0 b * S.moment 2 b by ring]
  refine ((((S.summable 0 hb).hasSum.mul_left (S.moment 2 b)).sub
    ((S.summable 1 hb).hasSum.mul_left (2*S.moment 1 b))).add
    ((S.summable 2 hb).hasSum.mul_left (S.moment 0 b))).congr_fun fun i => ?_
  unfold shifted term
  ring

theorem pair_lower (hb : c < b) {i j : ι} (hne : i ≠ j) :
    S.term 0 b i * S.term 0 b j * (S.level j - S.level i)^2 ≤
    S.moment 0 b * S.moment 2 b - S.moment 1 b ^ 2 := by
  classical
  have e (i j : ι) : S.term 0 b j * (S.level j - S.level i)^2 ≤ S.shifted b (S.level i) := by
    have h := S.shifted_sum hb (S.level i)
    exact (h.summable.le_tsum j fun k _ => mul_nonneg (S.term_nn _ _ k) (sq_nonneg _)).trans_eq
      h.tsum_eq
  have h := S.pair_sum hb
  have s := (h.summable.sum_le_tsum {i,j} (fun k _ =>
    mul_nonneg (S.term_nn _ _ k) ((mul_nonneg (S.term_nn _ _ i) (sq_nonneg _)).trans
      (e k i)))).trans_eq h.tsum_eq
  rw [Finset.sum_pair hne] at s
  linarith only [s, mul_le_mul_of_nonneg_left (e i j) (S.term_nn 0 b i),
    mul_le_mul_of_nonneg_left (e j i) (S.term_nn 0 b j)]

theorem moment_decay (ha : c < a) (hab : a ≤ b) (hl : ∀ i, L ≤ S.level i) (n : ℕ) :
    S.moment n b ≤ exp (-(b-a)*L) * S.moment n a := by
  unfold moment
  rw [← tsum_mul_left]
  refine (S.summable _ (ha.trans_le hab)).tsum_le_tsum ?_ ((S.summable n ha).mul_left _)
  intro i
  unfold term
  rw [mul_left_comm (exp _), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (S.weight_nn i) (pow_nonneg (S.level_nn i) _))
  exact exp_le_exp.mpr (by nlinarith [hl i])

theorem determinant_tail (ha : c < a) (hab : a ≤ b) (hl : ∀ i, L ≤ S.level i)
    {i j : ι} (hne : i ≠ j) (gap : S.level i + S.level j ≤ 4*L)
    (bound : (S.moment 0 a * S.moment 1 a)^2 <
      S.term 0 a i * S.term 0 a j * (S.level j - S.level i)^2) :
    (S.moment 0 b * S.moment 1 b)^2 <
    S.moment 0 b * S.moment 2 b - S.moment 1 b ^ 2 := by
  have m := mul_le_mul (S.moment_decay ha hab hl 0) (S.moment_decay ha hab hl 1)
    (S.moment_nn _ _) (mul_nonneg (exp_pos _).le (S.moment_nn _ _))
  have g : (exp (-(b-a)*L))^4 ≤ exp (-(b-a)*(S.level i + S.level j)) := by
    rw [← exp_nat_mul, Real.exp_le_exp]
    push_cast
    nlinarith
  have e (p : ι) : exp (-(b-a)*S.level p) * S.term 0 a p = S.term 0 b p := by
    unfold term
    rw [mul_left_comm, ← exp_add, show -(b-a)*S.level p + -a*S.level p = -b*S.level p by ring]
  refine lt_of_lt_of_le ?_ (S.pair_lower (ha.trans_le hab) hne)
  calc
    _ ≤ (exp (-(b-a)*L) * S.moment 0 a * (exp (-(b-a)*L) * S.moment 1 a))^2 :=
      pow_le_pow_left₀ (mul_nonneg (S.moment_nn _ _) (S.moment_nn _ _)) m _
    _ = exp (-(b-a)*L)^4 * (S.moment 0 a * S.moment 1 a)^2 := by ring
    _ < exp (-(b-a)*(S.level i + S.level j)) *
        (S.term 0 a i * S.term 0 a j * (S.level j - S.level i)^2) :=
      (mul_le_mul_of_nonneg_right g (sq_nonneg _)).trans_lt (mul_lt_mul_of_pos_left bound (exp_pos _))
    _ = _ := by
      rw [mul_add, exp_add, ← e i, ← e j]
      ring

end Spectrum

theorem coth_bound {u : ℝ} (hu : 0 < u) : u * coth u ≤ 1 + u^2 / 2 := by
  have p := sinh_pos_iff.mpr hu
  have v : u^2 ≤ sinh u ^ 2 := pow_le_pow_left₀ hu.le (self_le_sinh_iff.mpr hu.le) _
  have d : (u * coth u)^2 ≤ 1 + u^2 := by
    rw [coth, mul_pow, div_pow, cosh_sq]
    field_simp
    linarith
  nlinarith [sq_nonneg (u^2)]

/-- Sufficient cold-tail criterion, expressed in terms of any pair of
odd prime powers in a convergent Euler product. -/
theorem PrimeSystem.cold_tail {ι : Type*} [Nonempty ι] {c a b L : ℝ} (P : PrimeSystem ι c)
    (ha : c < a) (hab : a ≤ b) (hl : ∀ i, L ≤ P.oddPowers.level i)
    {i j : ι × ℕ} (hne : i ≠ j) (gap : P.oddPowers.level i + P.oddPowers.level j ≤ 4*L)
    (bound : (P.oddPowers.moment 0 a * P.oddPowers.moment 1 a)^2 <
      P.oddPowers.term 0 a i * P.oddPowers.term 0 a j *
        (P.oddPowers.level j - P.oddPowers.level i)^2)
    (s : Statistics) : deltaC (sectors P.Z s) b < 0 := by
  have hb := ha.trans_le hab
  have h := P.regular hb
  apply (test_neg_iff h (P.beta_pos hb) s).mp
  have e := P.potential_jet hb
  rw [test, e.first.deriv, e.second.deriv, neg_sq, sub_neg]
  have d := P.oddPowers.determinant_tail ha hab hl hne gap bound
  rw [← P.potential_eq hb] at d
  apply lt_of_mul_lt_mul_left _ h.pot_pos.le
  rw [← mul_assoc]
  have w := mul_le_mul_of_nonneg_right (coth_bound h.pot_pos) (sq_nonneg (P.oddPowers.moment 1 b))
  nlinarith only [w, d, sq_nonneg (potential P.Z b * P.oddPowers.moment 1 b)]

end PrimonParity
