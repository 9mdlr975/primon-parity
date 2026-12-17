import PrimonParity.Finite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# The sharp first finite truncation

For two distinct positive energies E < F, the curvature has the sign of
E − Fm. Thus the unique crossing occurs at the *mean parity* E/F.
-/

noncomputable section
open Real Set Filter Topology
namespace PrimonParity

/-- A global crossing in inverse temperature, with the positive side first. -/
structure ReversalAt (g : ℝ → ℝ) (c b : ℝ) : Prop where
  above : c < b
  zero : g b = 0
  hot : ∀ ⦃x⦄, c < x → x < b → 0 < g x
  cold : ∀ ⦃x⦄, b < x → g x < 0

theorem ReversalAt.unique {g : ℝ → ℝ} {c b x : ℝ} (h : ReversalAt g c b) (hx : c < x) :
    g x = 0 ↔ x = b := by
  rcases lt_trichotomy x b with e|e|e
  · exact iff_of_false (h.hot hx e).ne' e.ne
  · exact iff_of_true (e ▸ h.zero) e
  · exact iff_of_false (h.cold e).ne e.ne'

theorem ReversalAt.of_sign {g f : ℝ → ℝ} {c b : ℝ} (hb : c < b) (hf : f b = 0)
    (h : StrictAntiOn f (Ioi c)) (e : ∀ x, c < x → SignType.sign (g x) = SignType.sign (f x)) :
    ReversalAt g c b := by
  constructor
  · exact hb
  · rw [← sign_eq_zero_iff, e b hb, hf, sign_zero]
  · intro x hx hxb
    rw [← sign_eq_one_iff, e x hx, sign_eq_one_iff, ← hf]
    exact h hx hb hxb
  · intro x hbx
    rw [← sign_eq_neg_one_iff, e x (hb.trans hbx), sign_eq_neg_one_iff, ← hf]
    exact h hb (hb.trans hbx) hbx

theorem bias_mem {x : ℝ} (hx : 0 < x) (hx' : x < 1) : bias x ∈ Ioo 0 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith : 0 < 1+x)).mpr (by linarith)⟩

private theorem speed_eq_bias (e : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    speed e x = e * (1 - bias x ^ 2) / (2 * bias x) := by
  have hb : 0 < 1-x := by linarith
  unfold speed bias
  rw [show 1-x^2 = (1+x)*(1-x) by ring]
  field_simp
  ring

private theorem accel_eq_bias (e : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    accel e x = e^2 * (1 - bias x ^ 4) / (4 * bias x^2) := by
  have hb : 0 < 1-x := by linarith
  unfold accel bias
  rw [show 1-x^2 = (1+x)*(1-x) by ring]
  field_simp
  ring

private theorem pair_factor (e f : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    indicator (x*y) (e * (1-x^2)/(2*x) + f * (1-y^2)/(2*y))
        (e^2 * (1-x^4)/(4*x^2) + f^2 * (1-y^4)/(4*y^2)) =
      ((1-x^2)*(1-y^2)*(f - e*(x*y))/(2*x*y)) * (e - f*(x*y)) := by
  unfold indicator
  field_simp
  ring

theorem single_indicator (e : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    indicator (bias x) (speed e x) (accel e x) = 0 := by
  rw [speed_eq_bias e hx hx', accel_eq_bias e hx hx', indicator]
  have := (bias_mem hx hx').1
  field_simp
  ring

theorem PrimeSystem.mass_strict {ι : Type*} [Nonempty ι] {c : ℝ} (P : PrimeSystem ι c) :
    StrictMonoOn (orderParam P.Z) (Ioi c) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi c)
    (fun _ hx => (P.regular hx).mass.cont.continuousWithinAt)
  intro x hx
  have h := P.regular (interior_subset hx)
  have e := P.potential_jet (interior_subset hx)
  rw [(mass_jet_of_potential h e).first.deriv, neg_neg]
  apply mul_pos h.mass_pos
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine (P.oddPowers.summable 1 (interior_subset hx)).tsum_pos
    (P.oddPowers.term_nn _ _) (i,0) ?_
  simp only [Spectrum.term, oddPowers, Nat.cast_zero, mul_zero, zero_add, one_mul, pow_one]
  exact mul_pos (mul_pos (by norm_num) (log_pos (P.gt_one i))) (exp_pos _)

theorem PrimeSystem.single (P : PrimeSystem (Fin 1) 0) {b : ℝ} (hb : 0 < b) (a : Statistics) :
    deltaC (sectors P.Z a) b = 0 := by
  rw [← sign_eq_zero_iff, P.finite_sign hb]
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, single_indicator _ (P.q_pos b 0) (P.q_lt hb 0),
    sign_zero]

namespace Pair
variable (P : PrimeSystem (Fin 2) 0)

def balance (b : ℝ) := log (P.norm 0) - log (P.norm 1) * orderParam P.Z b

theorem sign (hp : P.norm 0 < P.norm 1) {b : ℝ} (hb : 0 < b) (a : Statistics) :
    SignType.sign (deltaC (sectors P.Z a) b) = SignType.sign (balance P b) := by
  have e := log_pos (P.gt_one 0)
  have lt := log_lt_log (zero_lt_one.trans (P.gt_one 0)) hp
  have u := bias_mem (P.q_pos b 0) (P.q_lt hb 0)
  have v := bias_mem (P.q_pos b 1) (P.q_lt hb 1)
  have m := P.mass_lt hb
  rw [P.mass_product hb, Fin.prod_univ_two] at m
  have L := sub_pos.mpr ((mul_lt_of_lt_one_right e m).trans lt)
  have A := sub_pos.mpr (pow_lt_one₀ u.1.le u.2 (show (2:ℕ) ≠ 0 by decide))
  have B := sub_pos.mpr (pow_lt_one₀ v.1.le v.2 (show (2:ℕ) ≠ 0 by decide))
  rw [P.finite_sign hb, balance, P.mass_product hb]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two]
  rw [speed_eq_bias _ (P.q_pos b 0) (P.q_lt hb 0), speed_eq_bias _ (P.q_pos b 1) (P.q_lt hb 1),
    accel_eq_bias _ (P.q_pos b 0) (P.q_lt hb 0), accel_eq_bias _ (P.q_pos b 1) (P.q_lt hb 1),
    pair_factor _ _ u.1 v.1, sign_mul, sign_pos (div_pos (mul_pos (mul_pos A B) L)
      (mul_pos (mul_pos (by norm_num) u.1) v.1)), one_mul]

theorem reversal (hp : P.norm 0 < P.norm 1) {b : ℝ} (hb : 0 < b)
    (h : balance P b = 0) (a : Statistics) : ReversalAt (deltaC (sectors P.Z a)) 0 b := by
  refine ReversalAt.of_sign hb h ?_ (fun _ hx => sign P hp hx a)
  intro x hx y hy hxy
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (P.mass_strict hx hy hxy)
    (log_pos (P.gt_one 1))) _

end Pair

/-- First k ordinary rational primes, beginning with 2. -/
def truncation (k : ℕ) : PrimeSystem (Fin k) 0 where
  norm i := Nat.nth Nat.Prime i.val
  gt_one i := by exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val).one_lt
  nonneg := le_rfl
  summable _ := (hasSum_fintype _).summable

theorem one_prime {b : ℝ} (hb : 0 < b) (a : Statistics) :
    deltaC (sectors (truncation 1).Z a) b = 0 := (truncation 1).single hb a

theorem first_two_norms : (truncation 2).norm 0 = 2 ∧ (truncation 2).norm 1 = 3 := by
  norm_num [truncation]

private theorem pair_endpoints :
    0 < Pair.balance (truncation 2) 1 ∧ Pair.balance (truncation 2) 3 < 0 := by
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have h₃ := log_lt_log (show (0:ℝ)<3 by norm_num) (show (3:ℝ)<2^2 by norm_num)
  have h₄ := log_lt_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3<3^2 by norm_num)
  rw [log_pow] at h₃
  rw [log_pow, log_pow] at h₄
  rw [Pair.balance, Pair.balance, (truncation 2).mass_product (by norm_num : (0:ℝ)<1),
    (truncation 2).mass_product (by norm_num : (0:ℝ)<3)]
  norm_num [Fin.prod_univ_two, PrimeSystem.q, first_two_norms.1, first_two_norms.2, bias,
    Real.rpow_neg, show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast] at *
  constructor <;> linarith

/-- The first nontrivial truncation has one and only one reversal, below unit temperature. -/
theorem two_primes : ∃ b ∈ Ioo (1:ℝ) 3, ∀ a,
    ReversalAt (deltaC (sectors (truncation 2).Z a)) 0 b := by
  have h : ContinuousOn (Pair.balance (truncation 2)) (Icc 1 3) := by
    intro b hb
    have e := ((truncation 2).regular (zero_lt_one.trans_le hb.1)).mass.cont
    exact (continuousAt_const.sub (continuousAt_const.mul e)).continuousWithinAt
  obtain ⟨b,hb,h₀⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ) ≤ 3) h
    ⟨pair_endpoints.2, pair_endpoints.1⟩
  exact ⟨b,hb,Pair.reversal _ (by rw [first_two_norms.1, first_two_norms.2]; norm_num)
    (zero_lt_one.trans hb.1) h₀⟩

end PrimonParity
