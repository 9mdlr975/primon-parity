import PrimonParity.Finite

/-!
# Re-entrance for twelve generalized primes

The norms are 2, 4, and ten copies of 256. At inverse temperature
`-log t / log 2`, every Boltzmann factor is an integer power of `t`.
After removing a factor of `(log 2)^2`, four rational sign checks suffice.
-/

noncomputable section
open Real Set
namespace PrimonParity

/-- Three disjoint crossing intervals, each with opposite signs at its ends. -/
def ThreeReversals (f : ℝ → ℝ) : Prop :=
  ∃ a b c d : ℝ, 1 < a ∧ a < b ∧ b < c ∧ c < d ∧
    0 < f a ∧ f b < 0 ∧ 0 < f c ∧ f d < 0 ∧
    (∃ x ∈ Ioo a b, f x = 0) ∧ (∃ y ∈ Ioo b c, f y = 0) ∧ (∃ z ∈ Ioo c d, f z = 0)

theorem three_of_signs {f : ℝ → ℝ} {a b c d : ℝ} (ha : 1 < a)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : ContinuousOn f (Icc a d)) (pa : 0 < f a) (nb : f b < 0) (pc : 0 < f c) (nd : f d < 0) :
    ThreeReversals f := by
  refine ⟨a,b,c,d,ha,hab,hbc,hcd,pa,nb,pc,nd,?_,?_,?_⟩
  · exact intermediate_value_Ioo' hab.le (h.mono (Icc_subset_Icc le_rfl (hbc.trans hcd).le)) ⟨nb,pa⟩
  · exact intermediate_value_Ioo hbc.le (h.mono (Icc_subset_Icc hab.le hcd.le)) ⟨nb,pc⟩
  · exact intermediate_value_Ioo' hcd.le (h.mono (Icc_subset_Icc (hab.trans hbc).le le_rfl)) ⟨nd,pc⟩

namespace Reentrant

abbrev Index := Unit ⊕ Unit ⊕ Fin 10

def degree : Index → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => 8

def gas : PrimeSystem Index 0 where
  norm i := (2 : ℝ) ^ degree i
  gt_one := by
    rintro (_ | (_ | _)) <;> norm_num [degree]
  nonneg := le_rfl
  summable _ := (hasSum_fintype _).summable

def beta (t : ℝ) := -log t / log 2

theorem decreasing : StrictAntiOn beta (Ioi 0) := by
  intro x hx y _ hxy
  exact div_lt_div_of_pos_right (neg_lt_neg (log_lt_log hx hxy)) (log_pos (by norm_num))

theorem beta_gt {t : ℝ} (h : 0 < t) (h' : t < 1/2) : 1 < beta t := by
  have hh : beta (1/2) = 1 := by
    rw [beta, log_div one_ne_zero (by norm_num), log_one, zero_sub, neg_neg,
      div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [← hh]
  exact decreasing h (by norm_num : (0:ℝ)<1/2) h'

theorem q_beta {t : ℝ} (h : 0 < t) (i : Index) : gas.q (beta t) i = t ^ degree i := by
  rw [gas.q_exp, beta]
  change exp (-(-log t / log 2) * log ((2:ℝ) ^ degree i)) = _
  rw [log_pow, show -(-log t / log 2) * (degree i * log 2) = ↑(degree i) * log t by
    have := log_pos (by norm_num : (1:ℝ) < 2)
    field_simp, exp_nat_mul, exp_log h]

def checkValue (t : ℝ) :=
  indicator (bias t * (bias (t^2) * bias (t^8)^10))
    (speed 1 t + (speed 2 (t^2) + 10 * speed 8 (t^8)))
    (accel 1 t + (accel 2 (t^2) + 10 * accel 8 (t^8)))

theorem exact_check {t : ℝ} (h : 0 < t) (h' : t < 1/2) (a : Statistics) :
    SignType.sign (deltaC (sectors gas.Z a) (beta t)) = SignType.sign (checkValue t) := by
  rw [gas.finite_sign (zero_lt_one.trans (beta_gt h h'))]
  have l (i : Index) : log (gas.norm i) = degree i * log 2 := log_pow 2 _
  have s (i : Index) : speed (log (gas.norm i)) (gas.q (beta t) i) =
      log 2 * speed (degree i) (t ^ degree i) := by rw [l, q_beta h, speed, speed]; ring
  have k (i : Index) : accel (log (gas.norm i)) (gas.q (beta t) i) =
      log 2 ^ 2 * accel (degree i) (t ^ degree i) := by rw [l, q_beta h, accel, accel]; ring
  simp_rw [s, k, q_beta h, ← Finset.mul_sum]
  have g (m v w : ℝ) : indicator m (log 2 * v) (log 2 ^ 2 * w) = log 2 ^ 2 * indicator m v w := by
    unfold indicator
    ring
  rw [g, sign_mul, sign_pos (pow_pos (log_pos (by norm_num : (1:ℝ) < 2)) 2), one_mul]
  simp [Index, Fintype.prod_sum_type, Fintype.sum_sum_type, degree, checkValue]

theorem sign₁ : 0 < checkValue (12/25) := by
  norm_num [checkValue, indicator, speed, accel, bias]

theorem sign₂ : checkValue (9/20) < 0 := by
  norm_num [checkValue, indicator, speed, accel, bias]

theorem sign₃ : 0 < checkValue (1/3) := by
  norm_num [checkValue, indicator, speed, accel, bias]

theorem sign₄ : checkValue (1/4) < 0 := by
  norm_num [checkValue, indicator, speed, accel, bias]

end Reentrant

open Reentrant in
/-- Uniqueness fails even for a finite spectrum of integral norms. All three
changes occur at temperatures strictly below one. -/
theorem multi_reversal (a : Statistics) : ThreeReversals (deltaC (sectors gas.Z a)) := by
  have ha : 1 < beta (12/25) := beta_gt (by norm_num) (by norm_num)
  refine three_of_signs (b := beta (9/20)) (c := beta (1/3)) (d := beta (1/4)) ha
    (decreasing (by norm_num) (by norm_num) (by norm_num))
    (decreasing (by norm_num) (by norm_num) (by norm_num))
    (decreasing (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ?_
  · exact (gas.continuous_deltaC a).mono fun _ h => (zero_lt_one.trans ha).trans_le h.1
  · rw [← sign_eq_one_iff, exact_check (by norm_num) (by norm_num), sign_eq_one_iff]
    exact sign₁
  · rw [← sign_eq_neg_one_iff, exact_check (by norm_num) (by norm_num), sign_eq_neg_one_iff]
    exact sign₂
  · rw [← sign_eq_one_iff, exact_check (by norm_num) (by norm_num), sign_eq_one_iff]
    exact sign₃
  · rw [← sign_eq_neg_one_iff, exact_check (by norm_num) (by norm_num), sign_eq_neg_one_iff]
    exact sign₄

end PrimonParity
