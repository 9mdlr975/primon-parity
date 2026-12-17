import PrimonParity.FiniteMoments
import Mathlib.Data.Nat.Choose.Factorization

/-!
# A uniform lower bound for the accumulated speed

The elementary factorial argument gives Eₖ ≤ Sₖ, where S starts at one
and its increments are log p/(p−1). At positive distance δ from the pole,
integrating the exponential on these successive intervals gives a lower
bound that remains effective when k and 1/δ grow together.
-/

noncomputable section
open Real Finset
namespace PrimonParity.Prefix

def step (i : ℕ) := E i / (prime i - 1 : ℝ)
def S (k : ℕ) := 1 + ∑ i ∈ range k, step i

theorem step_pos (i) : 0 < step i := div_pos (E_pos i) (by linarith [p_ge i])

theorem S_succ (k) : S (k+1) = S k + step k := by rw [S,S,sum_range_succ,add_assoc]

private theorem factorial_lower (n : ℕ) :
    n * (log (n+1 : ℝ) - 1) ≤ log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < (n:ℝ)+1 := by positivity
    have g := log_le_sub_one_of_pos (div_pos (show 0 < (n:ℝ)+1+1 by linarith) h)
    rw [log_div (by linarith) h.ne', le_sub_iff_add_le, le_div_iff₀ h] at g
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul h.ne' (by exact_mod_cast Nat.factorial_ne_zero n)]
    linarith

private theorem factorial_prod {k n : ℕ} (h : prime k = n+1) :
    n.factorial = ∏ i ∈ range k, prime i ^ n.factorial.factorization (prime i) := by
  have e : n.factorial.factorization.support ⊆ (range k).image prime := by
    intro p hp
    have H : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hn : p ≤ n := le_of_not_gt fun l =>
      (Finsupp.mem_support_iff.mp hp) (Nat.factorization_factorial_eq_zero_of_lt l)
    have eq : prime (Nat.count Nat.Prime p) = p := Nat.nth_count H
    exact mem_image.mpr ⟨_, mem_range.mpr (ordered.lt_iff_lt.mp (by rw [eq,h]; omega)), eq⟩
  have d := Finsupp.prod_of_support_subset _ e (fun p m => p^m) (by simp)
  rw [Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n),
    Finset.prod_image ordered.injective.injOn] at d
  exact d

private theorem factor_bound (i n : ℕ) :
    (n.factorial.factorization (prime i) : ℝ) * log (prime i) ≤ n * step i := by
  have t := (Nat.factorization_factorial_le_div_pred (prime_spec i) n)
  have l : (n.factorial.factorization (prime i) : ℝ) * (prime i - 1 : ℝ) ≤ n := by
    have p := (prime_spec i).one_lt
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub p.le]
    exact_mod_cast (Nat.mul_le_mul_right _ t).trans (Nat.div_mul_le_self n (prime i-1))
  rw [step, ← mul_div_assoc, le_div_iff₀ (by linarith [p_ge i] : 0 < (prime i:ℝ)-1)]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right l (E_pos i).le

theorem next_log_le (k : ℕ) : E k ≤ S k := by
  obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (prime_spec k).ne_zero
  have hn := (prime_spec k).two_le
  rw [e] at hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have ha := factorial_lower n
  rw [factorial_prod e, Nat.cast_prod, log_prod (by
    intro i _
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (prime_spec i).ne_zero))] at ha
  simp_rw [Nat.cast_pow, log_pow] at ha
  have g := ha.trans (Finset.sum_le_sum fun i _ => factor_bound i n)
  rw [← Finset.mul_sum] at g
  rw [E, e, Nat.cast_succ, S]
  linarith only [le_of_mul_le_mul_left g hp]

theorem rate_one_le (i : ℕ) : rate i 1 ≤ E i + 2 / (prime i + 1 : ℝ) := by
  have p := p_ge i
  have a : (0:ℝ)<prime i := by linarith
  have d : 0 < (prime i:ℝ)^2 - 1 := by nlinarith
  rw [rate_eq _ zero_lt_one, q_eq, rpow_neg_one]
  have h : E i ≤ (prime i:ℝ)-1 := log_le_sub_one_of_pos a
  generalize (prime i:ℝ) = y at p a d h ⊢
  have e : E i * (1 + y⁻¹^2) / (1-y⁻¹^2) = E i + 2 * E i / (y^2-1) := by
    rw [inv_pow, inv_eq_one_div]
    have h₀ : 0 < 1-1/y^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
    field_simp
    ring
  rw [e]
  have h₀ : 0 < y+1 := by linarith
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ d h₀]
  nlinarith [mul_le_mul_of_nonneg_right h h₀.le]

private theorem v_floor {i : ℕ} (hp : 40 ≤ prime i) {d : ℝ} (hd : 0 ≤ d) :
    1.95 * step i * exp (-d * S i) ≤ v i (1+d) := by
  have p : (40:ℝ) ≤ prime i := by exact_mod_cast hp
  have e := E_pos i
  have q' := q_pos i (1+d)
  have q₁ := q_lt i (by linarith : 0 < 1+d)
  have u : q i (1+d) = (prime i:ℝ)⁻¹ * exp (-d*E i) := by
    rw [q, show -(1+d)*E i = -E i + -d*E i by ring, exp_add, exp_neg, E,
      exp_log (by linarith)]
  calc
    _ ≤ (2*E i*(prime i:ℝ)⁻¹) * exp (-d * E i) := by
      refine mul_le_mul ?_ (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (next_log_le i) (neg_nonpos.mpr hd))) (exp_pos _).le
        (by positivity)
      rw [step]
      have : 0 < (prime i:ℝ)-1 := by linarith
      field_simp
      nlinarith
    _ = 2*E i*q i (1+d) := by rw [u,mul_assoc]
    _ ≤ _ := by
      rw [v_eq _ (by linarith : 0 < 1+d),speed]
      exact le_div_self (by positivity) (sub_pos.mpr (pow_lt_one₀ q'.le q₁ (by decide)))
        (sub_le_self _ (sq_nonneg _))

theorem prefix_floor {m k : ℕ} (hk : m ≤ k) (hp : 40 ≤ prime m) :
    V m 1 + 1.95 * (S k - S m) ≤ V k 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have u := v_floor (hp.trans (ordered.monotone h)) (le_refl (0:ℝ))
    simp only [add_zero, neg_zero, zero_mul, exp_zero, mul_one] at u
    have H : V (k+1) 1 = V k 1 + v k 1 := sum_range_succ _ _
    rw [S_succ, H]
    linarith

theorem damped_floor {m k : ℕ} (hk : m ≤ k) (hp : 40 ≤ prime m) {d : ℝ} (hd : 0 < d) :
    d * V m (1+d) + 1.95 * (exp (-d*S m) - exp (-d*S k)) ≤ d * V k (1+d) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have u := mul_le_mul_of_nonneg_left (v_floor (hp.trans (ordered.monotone h)) hd.le) hd.le
    have y := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d * step k)) (exp_pos (-d*S k)).le
    rw [← exp_add, ← mul_add, add_comm (step k), ← S_succ] at y
    have H : V (k+1) (1+d) = V k (1+d) + v k (1+d) := sum_range_succ _ _
    rw [H]
    linarith only [ih,u,y]

end PrimonParity.Prefix
